/-
  Matching modulo axioms and rewriting.

  Matching is written in continuation-passing style: `matchP p s σ k`
  calls `k` on each solution in turn until `k` returns a result, so
  conditions can reject solutions and searches can ask for all of them.
  Solutions come in the order in which the C++ implementation finds them.
  `fast` is a pure shortcut for patterns that have at most one solution.

  Reduction is innermost.  Right sides are instantiated and reduced in one
  pass (`go`), which keeps the number of rewrites equal to that of the C++
  implementation, where subterms of right sides are shared.
-/
import Maude.Pattern
import Maude.Numeric

namespace Maude

structure Counters where
  eq : IO.Ref Nat
  rl : IO.Ref Nat
  mb : IO.Ref Nat

/-- What kind of rewrite happened. -/
inductive Event where
  | eq (q : Stmt) | rl (q : Stmt) | mb (q : Stmt) | builtinEq | builtinRl

/-- Everything the engine needs for one module. -/
structure Eng where
  g : Sig
  /-- statements by the head operator of the subject; `owise` ones last -/
  eqs : Array (Array Stmt) := #[]
  rls : Array (Array Stmt) := #[]
  /-- rules with `nonexec`, which only strategies can use -/
  rlsX : Array (Array Stmt) := #[]
  mbs : Array (Array Stmt) := #[]
  cnt : Counters
  memo : IO.Ref (Std.HashMap Term Term)
  /-- next rule to try for each operator (`rewrite` is fair between rules) -/
  nextRule : IO.Ref (Array Nat)
  /-- next value of each `COUNTER` operator -/
  counter : IO.Ref (Std.HashMap OpId Nat)
  /-- terms known to have no rewrite by a rule at the top -/
  unrew : IO.Ref (Std.HashSet Term)
  /-- called at every rewrite, with the term, the substitution and the
      result: used for tracing and `print` attributes -/
  hook : Option (Event → Term → Subst → Term → IO Unit) := none

/-- Set by `Maude/ModelCheck.lean`. -/
initialize modelCheckHook : IO.Ref (Eng → Term → IO (Except Term Term)) ←
  IO.mkRef fun _ t => pure (.error t)

/-- What an extension match left over. -/
inductive Ext where
  | whole
  | au (lo hi : Nat)
  | acu (rest : Array Term)
  | iter (n : Nat)
  deriving Inhabited

inductive Fast where
  | fail
  /-- cannot decide without search -/
  | unk
  | ok (σ : Subst)
  deriving Inhabited

/-- A string as one identifier, with backquotes where needed. -/
def prefixName? (s : String) : Option String := Id.run do
  let mut r := ""
  let mut needBQ := false
  let mut lastSpecial := false
  let mut str := false
  let mut bs := false
  for c in s.toList do
    let n := c.toNat
    if n < 128 && (n < 32 || n == 127) then return none
    if n ≥ 128 then r := r.push c
    else if str then
      r := r.push c
      if c == '\\' then bs := !bs
      else
        if c == '"' && !bs then str := false
        bs := false
    else if c == ' ' || c == '`' then needBQ := !lastSpecial && r != ""
    else
      lastSpecial := "()[]{},_".contains c
      if (lastSpecial || needBQ) && c != '_' then r := r.push '`'
      r := r.push c
      if c == '"' then str := true
      needBQ := false
  return if str then none else some r

/-- The random number generator MT19937, as used by the C++ version. -/
structure Mt where
  mt : Array UInt32
  pos : Nat
  /-- index of the number produced last -/
  idx : Nat
  val : UInt32
  deriving Inhabited

namespace Mt
def seeded : Mt := Id.run do
  let mut mt : Array UInt32 := #[0]
  for i in [1:624] do
    let p := mt[i-1]!
    mt := mt.push ((1812433253 : UInt32) * (p ^^^ (p >>> 30)) + UInt32.ofNat i)
  return { mt, pos := 624, idx := 0, val := 0 }

def next (s : Mt) : Mt := Id.run do
  let mut mt := s.mt
  let mut pos := s.pos
  if pos ≥ 624 then
    for i in [0:624] do
      let y := (mt[i]! &&& 0x80000000) ||| (mt[(i+1) % 624]! &&& 0x7fffffff)
      mt := mt.set! i (mt[(i+397) % 624]! ^^^ (y >>> 1) ^^^ (if y &&& 1 == 1 then 0x9908b0df else 0))
    pos := 0
  let mut y := mt[pos]!
  y := y ^^^ (y >>> 11)
  y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  y := y ^^^ ((y <<< 15) &&& 0xefc60000)
  y := y ^^^ (y >>> 18)
  return { mt, pos := pos + 1, idx := s.idx + 1, val := y }
end Mt

initialize randomState : IO.Ref Mt ← IO.mkRef Mt.seeded.next

/-- `random(n)`: the `n`-th number of the sequence. -/
def randomAt (n : Nat) : BaseIO Nat := do
  let mut s ← randomState.get
  if n + 1 < s.idx then s := Mt.seeded.next
  while s.idx < n + 1 do s := s.next
  randomState.set s
  return s.val.toNat

/-- Values of what is shared while a statement is applied: repeated subterms
    of the right side, and variables bound to terms not yet reduced. -/
structure Shared where
  parts : IO.Ref (Std.HashMap Nat Term)
  vars : IO.Ref (Std.HashMap Nat Term)

abbrev VarVals := IO.Ref (Std.HashMap Nat Term)

/-- States of the reduction loop. -/
inductive State where
  /-- instantiate and reduce a right side -/
  | ev (r : Rhs) (σ : Subst) (m : Shared)
  /-- reduce a term -/
  | red (t : Term)
  /-- reduce a term whose arguments are reduced -/
  | top (t : Term)
  /-- reduce a term following the rest of a user-declared strategy -/
  | strat (t : Term) (s : List Nat)

namespace Eng

@[inline] def count (r : IO.Ref Nat) : IO Unit := r.modify (· + 1)

def total (e : Eng) : IO Nat :=
  return (← e.cnt.eq.get) + (← e.cnt.rl.get) + (← e.cnt.mb.get)

/-- Arguments of `t` seen as an application of the associative `o`. -/
@[inline] def elemsOf (info : OpInfo) (o : OpId) (t : Term) : Array Term :=
  match t with
  | .app o' as _ _ _ => if o' == o then as else if Sig.isId info t then #[] else #[t]
  | _ => if info.idTerm.isSome && Sig.isId info t then #[] else #[t]

/-- Is the subject usable for a pattern headed by the associative `o`? -/
@[inline] def assocSubject? (info : OpInfo) (o : OpId) (t : Term) : Option (Array Term) :=
  match t with
  | .app o' as _ _ _ => if o' == o then some as
      else if info.idTerm.isSome then some (elemsOf info o t) else none
  | _ => if info.idTerm.isSome then some (elemsOf info o t) else none

/-- Remove `n` copies of `t` from a sorted multiset. -/
def removeOne (as : Array Term) (t : Term) : Option (Array Term) :=
  match as.findIdx? (· == t) with
  | some i => some (as.eraseIdx! i)
  | none => none

def removeAll (as : Array Term) (ts : Array Term) : Option (Array Term) :=
  ts.foldlM removeOne as

mutual
/-- Deterministic matching, without extension. -/
partial def fast (g : Sig) (p : Pat) (s : Term) (σ : Subst) : Fast :=
  match p with
  | .var i srt =>
    let b := σ[i]!
    if isUnbound b then if g.leq s.sort srt then .ok (σ.set! i s) else .fail
    else if b == s then .ok σ else .fail
  | .ground t => if t == s then .ok σ else .fail
  | .free o ps => match s with
    | .app o' as _ _ _ => if o' == o then fastArgs g ps as 0 σ else .fail
    | _ => .fail
  | .iter o n q => match s with
    | .iter o' m a _ _ _ =>
      if o' != o || m < n then .fail
      else if m == n then fast g q a σ
      else match q with
        | .var .. => fast g q (g.mkIter o (m - n) a s.isNF) σ
        | .ground _ | .free .. => .fail
        | _ => .unk
    | _ => .fail
  | .au o es =>
    let info := g.op o
    match assocSubject? info o s with
    | none => .fail
    | some ss => fastAu g o info s.isNF es ss 0 es.size 0 ss.size σ
  | .acu o gs al vs _ =>
    if !al.isEmpty then .unk else
    let info := g.op o
    match assocSubject? info o s with
    | none => .fail
    | some ss =>
      match removeAll ss gs with
      | none => .fail
      | some ss => fastAcu g o info s.isNF vs 0 none ss σ
  | .cui .. => .unk

partial def fastArgs (g : Sig) (ps : Array Pat) (as : Array Term) (i : Nat) (σ : Subst) : Fast :=
  if i < ps.size then
    match fast g ps[i]! as[i]! σ with
    | .ok σ => fastArgs g ps as (i+1) σ
    | r => r
  else .ok σ

/-- Match from both ends; succeeds without search if at most one variable
    of open length remains. -/
partial def fastAu (g : Sig) (o : OpId) (info : OpInfo) (nf : Bool) (es : Array Elem) (ss : Array Term)
    (l r lo hi : Nat) (σ : Subst) : Fast :=
  if l == r then if lo == hi then .ok σ else .fail else
  -- left end
  let left := match es[l]! with
    | .p q => if lo < hi then (match fast g q ss[lo]! σ with
        | .ok σ => some (Fast.ok σ, 1) | x => some (x, 0)) else some (.fail, 0)
    | .v x =>
      let b := σ[x.idx]!
      if !isUnbound b then
        let bs := elemsOf info o b
        if bs.size ≤ hi - lo && (List.range bs.size).all (fun i => bs[i]! == ss[lo+i]!) then some (.ok σ, bs.size)
        else some (.fail, 0)
      else if x.unit && !x.takeId then
        if lo < hi && g.leq ss[lo]!.sort x.sort then some (.ok (σ.set! x.idx ss[lo]!), 1) else some (.fail, 0)
      else none
    | .ext => some (.unk, 0)
  match left with
  | some (.ok σ, n) => fastAu g o info nf es ss (l+1) r (lo+n) hi σ
  | some (x, _) => x
  | none =>
  if l + 1 == r then
    match es[l]! with
    | .v x =>
      let t := g.mkFlat o (ss.extract lo hi) nf
      if lo == hi && !x.takeId then .fail
      else if g.leq t.sort x.sort then .ok (σ.set! x.idx t) else .fail
    | _ => .fail
  else
  let right := match es[r-1]! with
    | .p q => if lo < hi then (match fast g q ss[hi-1]! σ with
        | .ok σ => some (Fast.ok σ, 1) | x => some (x, 0)) else some (.fail, 0)
    | .v x =>
      let b := σ[x.idx]!
      if !isUnbound b then
        let bs := elemsOf info o b
        if bs.size ≤ hi - lo && (List.range bs.size).all (fun i => bs[i]! == ss[hi-bs.size+i]!) then some (.ok σ, bs.size)
        else some (.fail, 0)
      else if x.unit && !x.takeId then
        if lo < hi && g.leq ss[hi-1]!.sort x.sort then some (.ok (σ.set! x.idx ss[hi-1]!), 1) else some (.fail, 0)
      else none
    | .ext => some (.unk, 0)
  match right with
  | some (.ok σ, n) => fastAu g o info nf es ss l (r-1) lo (hi-n) σ
  | some (x, _) => x
  | none => .unk

partial def fastAcu (g : Sig) (o : OpId) (info : OpInfo) (nf : Bool) (vs : Array VarE) (i : Nat)
    (free : Option VarE) (ss : Array Term) (σ : Subst) : Fast :=
  if i < vs.size then
    let x := vs[i]!
    let b := σ[x.idx]!
    if isUnbound b then
      if free.isSome || x.mult != 1 then .unk else fastAcu g o info nf vs (i+1) (some x) ss σ
    else
      let bs := elemsOf info o b
      match (List.range x.mult).foldlM (fun ss _ => removeAll ss bs) ss with
      | some ss => fastAcu g o info nf vs (i+1) free ss σ
      | none => .fail
  else match free with
    | none => if ss.isEmpty then .ok σ else .fail
    | some x =>
      if ss.isEmpty && !x.takeId then .fail else
      let t := g.mkFlat o ss nf
      if g.leq t.sort x.sort then .ok (σ.set! x.idx t) else .fail
end

/-- Distinct elements and multiplicities of a sorted array. -/
def runs (as : Array Term) : Array Term × Array Nat := Id.run do
  let mut ts : Array Term := #[]
  let mut ms : Array Nat := #[]
  for a in as do
    if !ts.isEmpty && ts[ts.size-1]! == a then ms := ms.set! (ms.size-1) (ms[ms.size-1]! + 1)
    else
      ts := ts.push a
      ms := ms.push 1
  return (ts, ms)

def expand (ts : Array Term) (ms : Array Nat) : Array Term := Id.run do
  let mut r := #[]
  for i in [0:ts.size] do
    for _ in [0:ms[i]!] do r := r.push ts[i]!
  return r

/-- Take `n` copies of each argument of `t` out of the multiset. -/
def takeOut (info : OpInfo) (o : OpId) (ts : Array Term) (ms : Array Nat) (t : Term) (n : Nat) :
    Option (Array Nat) := do
  let mut ms := ms
  for a in elemsOf info o t do
    let j ← ts.findIdx? (· == a)
    if ms[j]! < n then none
    ms := ms.set! j (ms[j]! - n)
  return ms

/-- A row of the Diophantine system that shares out AC arguments: a
    variable, or (`none`) the part left unmatched. -/
structure Row where
  x : Option VarE
  coeff : Nat
  min : Nat
  max : Nat
  deriving Inhabited

mutual

/-- Sort of a term built during matching, taking membership axioms into account. -/
partial def trueSort (e : Eng) (t : Term) : IO Term := do
  match t with
  | .app o .. | .iter o .. => if e.mbs[o]!.isEmpty then return t else e.constrain o t
  | _ => return t

partial def matchP {α : Type} (e : Eng) (p : Pat) (s : Term) (σ : Subst)
    (k : Subst → IO (Option α)) : IO (Option α) := do
  match p with
  | .var i srt =>
    let b := σ[i]!
    if isUnbound b then if e.g.leq s.sort srt then k (σ.set! i s) else return none
    else if b == s then k σ else return none
  | .ground t => if t == s then k σ else return none
  | .free o ps => match s with
    | .app o' as _ _ _ => if o' == o then e.matchArgs ps as 0 σ k else return none
    | _ => return none
  | .iter o n q => match s with
    | .iter o' m a _ _ _ =>
      if o' != o || m < n then return none
      else if m == n then e.matchP q a σ k
      else e.matchP q (← e.trueSort (e.g.mkIter o (m - n) a s.isNF)) σ k
    | _ => return none
  | .cui o a b =>
    let info := e.g.op o
    let direct ← match s with
      | .app o' as _ _ _ =>
        if o' == o then
          match ← e.matchP a as[0]! σ (fun σ => e.matchP b as[1]! σ k) with
          | some r => pure (some r)
          | none =>
            if info.comm && !(as[0]! == as[1]!) then
              e.matchP a as[1]! σ (fun σ => e.matchP b as[0]! σ k)
            else pure none
        else pure none
      | _ => pure none
    if direct.isSome then return direct
    if let some u := info.idTerm then
      if info.leftId then
        if let some r ← e.matchP a u σ (fun σ => e.matchP b s σ k) then return some r
      if info.rightId then
        if !(info.leftId && s == u) then
          if let some r ← e.matchP b u σ (fun σ => e.matchP a s σ k) then return some r
    if info.idem && !Sig.isId info s then
      return ← e.matchP a s σ (fun σ => e.matchP b s σ k)
    return none
  | .au o es =>
    let info := e.g.op o
    match assocSubject? info o s with
    | none => return none
    | some ss => e.matchAu o info s.isNF es ss 0 0 0 0 σ (fun σ _ _ => k σ)
  | .acu o gs al vs greedy =>
    let info := e.g.op o
    match assocSubject? info o s with
    | none => return none
    | some ss => e.matchAcu o info s.isNF gs al vs greedy ss none σ (fun σ _ => k σ)

partial def matchArgs {α : Type} (e : Eng) (ps : Array Pat) (as : Array Term) (i : Nat)
    (σ : Subst) (k : Subst → IO (Option α)) : IO (Option α) :=
  if i < ps.size then e.matchP ps[i]! as[i]! σ (fun σ => e.matchArgs ps as (i+1) σ k)
  else k σ

/-- Associative matching.  `lo` and `hi` are the bounds of the matched part;
    they differ from `0` and `ss.size` only if `es` has `ext` ends. -/
partial def matchAu {α : Type} (e : Eng) (o : OpId) (info : OpInfo) (nf : Bool) (es : Array Elem)
    (ss : Array Term) (i pos lo hi : Nat) (σ : Subst)
    (k : Subst → Nat → Nat → IO (Option α)) : IO (Option α) := do
  if i ≥ es.size then
    if pos == ss.size then k σ lo (if hi == 0 then ss.size else hi) else return none
  else
  match es[i]! with
  | .p q =>
    if pos < ss.size then e.matchP q ss[pos]! σ (fun σ => e.matchAu o info nf es ss (i+1) (pos+1) lo hi σ k)
    else return none
  | .v x =>
    let b := σ[x.idx]!
    if !isUnbound b then
      let bs := elemsOf info o b
      if bs.size ≤ ss.size - pos && (List.range bs.size).all (fun j => bs[j]! == ss[pos+j]!) then
        e.matchAu o info nf es ss (i+1) (pos + bs.size) lo hi σ k
      else return none
    else if x.unit && !x.takeId then
      if pos < ss.size && e.g.leq ss[pos]!.sort x.sort then
        e.matchAu o info nf es ss (i+1) (pos+1) lo hi (σ.set! x.idx ss[pos]!) k
      else return none
    else block
  | .ext => block
where
  /-- A maximal run of elements of open length: choose the total length
      (shortest first), then how to divide it. -/
  block : IO (Option α) := do
    let mut j := i
    let mut parts : Array (Option VarE × Nat × Nat) := #[]
    let big := ss.size + 1
    repeat
      if j ≥ es.size then break
      match es[j]! with
      | .ext => parts := parts.push (none, 0, big)
      | .v x =>
        if !isUnbound σ[x.idx]! || (x.unit && !x.takeId)
            || parts.any (fun (y, _) => match y with | some y => y.idx == x.idx | none => false) then break
        parts := parts.push (some x, if x.takeId then 0 else 1, if x.unit then 1 else big)
      | .p _ => break
      j := j + 1
    let minRun := parts.foldl (fun n p => n + p.2.1) 0
    let maxRun := parts.foldl (fun n p => n + p.2.2) 0
    -- what the remaining elements need
    let mut restMin := 0
    let mut restMax := 0
    for m in [j:es.size] do
      let (a, b) := match es[m]! with
        | .p _ => (1, 1)
        | .ext => (0, big)
        | .v x =>
          let b := σ[x.idx]!
          if !isUnbound b then let n := (elemsOf info o b).size; (n, n)
          else (if x.takeId then 0 else 1, if x.unit then 1 else big)
      restMin := restMin + a
      restMax := restMax + b
    let avail := ss.size - pos
    if avail < minRun + restMin then return none
    let first := Nat.max minRun (avail - restMax)
    let last := Nat.min maxRun (avail - restMin)
    for len in [first:last+1] do
      if let some r ← divide parts j (pos + len) parts.size (pos + len) lo hi σ then return some r
    return none
  /-- Choose the starts of parts `m-1, ..., 0`, leftmost first; the start of
      the leftmost part varies fastest. -/
  divide (parts : Array (Option VarE × Nat × Nat)) (j stop m finish lo hi : Nat) (σ : Subst) : IO (Option α) := do
    if m == 0 then
      if finish == pos then e.matchAu o info nf es ss j stop lo hi σ k else return none
    else
      let (x, mn, mx) := parts[m-1]!
      let mut before := 0
      let mut beforeMax := 0
      for q in [0:m-1] do
        before := before + parts[q]!.2.1
        beforeMax := beforeMax + parts[q]!.2.2
      let s0 := Nat.max (pos + before) (finish - mx)
      if finish < mn then return none
      let s1 := Nat.min (finish - mn) (pos + beforeMax)
      for start in [s0:s1+1] do
        let r ← match x with
          | none =>
            -- the first element is the left extension, the last the right one
            if i == 0 && m == 1 then divide parts j stop (m-1) start finish hi σ
            else divide parts j stop (m-1) start lo start σ
          | some x =>
            let t ← if start == finish then pure (e.g.mkFlat o #[]) else
              e.trueSort (e.g.mkFlat o (ss.extract start finish) nf)
            if e.g.leq t.sort x.sort then divide parts j stop (m-1) start lo hi (σ.set! x.idx t)
            else pure none
        if r.isSome then return r
      return none

/-- AC matching.  With `ext = some n`, up to `n` arguments may stay
    unmatched; they are passed to the continuation. -/
partial def matchAcu {α : Type} (e : Eng) (o : OpId) (info : OpInfo) (nf : Bool) (gs : Array Term)
    (al : Array (Pat × Nat)) (vs : Array VarE) (greedy : Bool) (ss : Array Term)
    (ext : Option Nat) (σ : Subst)
    (k : Subst → Array Term → IO (Option α)) : IO (Option α) := do
  let (ts, ms) := runs ss
  let some ms := gs.foldlM (init := ms) (fun ms t => takeOut info o ts ms t 1) | return none
  let some ms := vs.foldlM (init := ms) (fun ms x =>
    let b := σ[x.idx]!
    if isUnbound b then some ms else takeOut info o ts ms b x.mult) | return none
  let vs := vs.filter fun x => isUnbound σ[x.idx]!
  let left := ms.foldl (· + ·) 0
  let need := al.foldl (fun n a => n + a.2) 0 + vs.foldl (fun n x => n + if x.takeId then 0 else x.mult) 0
  if left < need then return none
  if vs.isEmpty && ext.isNone && left != need then return none
  if let some mx := ext then
    if vs.isEmpty && left - need > mx then return none
  if greedy && vs.size > 1 then
    if let some σ' ← tryGreedy ts ms vs σ then
      if let some r ← k σ'.1 σ'.2 then return some r
  aliens ts vs 0 ms σ
where
  aliens (ts : Array Term) (vs : Array VarE) (i : Nat) (ms : Array Nat) (σ : Subst) : IO (Option α) := do
    if i < al.size then
      let (p, m) := al[i]!
      for j in [0:ts.size] do
        if ms[j]! ≥ m then
          if let some r ← e.matchP p ts[j]! σ (aliens ts vs (i+1) (ms.set! j (ms[j]! - m))) then
            return some r
      return none
    else
      -- variables may have been bound by the other arguments
      let some ms := vs.foldlM (init := ms) (fun ms x =>
        let b := σ[x.idx]!
        if isUnbound b then some ms else takeOut info o ts ms b x.mult) | return none
      let vs := vs.filter fun x => isUnbound σ[x.idx]!
      units ts (vs.filter fun x => x.unit && !x.takeId) (vs.filter fun x => !(x.unit && !x.takeId)) 0 ms σ
  units (ts : Array Term) (us vs : Array VarE) (i : Nat) (ms : Array Nat) (σ : Subst) : IO (Option α) := do
    if i < us.size then
      let x := us[i]!
      for j in [0:ts.size] do
        if ms[j]! ≥ x.mult && e.g.leq ts[j]!.sort x.sort then
          if let some r ← units ts us vs (i+1) (ms.set! j (ms[j]! - x.mult)) (σ.set! x.idx ts[j]!) then
            return some r
      return none
    else flex ts vs ms σ
  flex (ts : Array Term) (vs : Array VarE) (ms : Array Nat) (σ : Subst) : IO (Option α) := do
    let left := ms.foldl (· + ·) 0
    if vs.isEmpty then
      match ext with
      | none => if left == 0 then k σ #[] else return none
      | some mx => if left ≤ mx then k σ (expand ts ms) else return none
    else if left == 0 then
      -- every variable must take the identity
      let some u := info.idTerm | return none
      if vs.all (·.takeId) then k (vs.foldl (fun σ x => σ.set! x.idx u) σ) #[] else return none
    else
      let row (x : VarE) : Row := { x := some x, coeff := x.mult, min := if x.takeId then 0 else 1, max := if x.unit then 1 else left }
      let rows := vs.map row ++ (match ext with | some mx => #[{ x := none, coeff := 1, min := 0, max := mx }] | none => #[])
      let rows := rows.toList.mergeSort (fun a b => a.coeff > b.coeff || (a.coeff == b.coeff && a.max ≤ b.max))
      share ts rows ms σ #[]
  /-- Share the remaining arguments among the rows. -/
  share (ts : Array Term) (rows : List Row) (ms : Array Nat) (σ : Subst) (rest : Array Term) : IO (Option α) := do
    match rows with
    | [] => return none
    | [r] =>
      if ms.any (· % r.coeff != 0) then return none
      let sel := ms.map (· / r.coeff)
      let n := sel.foldl (· + ·) 0
      if n < r.min || n > r.max then return none
      give ts r sel σ rest fun σ rest => k σ rest
    | r :: rows =>
      let left := ms.foldl (· + ·) 0
      let minLeave := rows.foldl (fun n r => n + r.min * r.coeff) 0
      let maxLeave := rows.foldl (fun n r => n + r.max * r.coeff) 0
      let caps := ms.map (· / r.coeff)
      if left < minLeave then return none
      let lo := Nat.max r.min ((left - maxLeave + r.coeff - 1) / r.coeff)
      let hi := Nat.min (Nat.min r.max (caps.foldl (· + ·) 0)) ((left - minLeave) / r.coeff)
      for size in [lo:hi+1] do
        if let some x ← select ts r rows caps ms σ rest ts.size size (Array.replicate ts.size 0) then
          return some x
      return none
  /-- Choose `size` arguments among the first `n`; later arguments are used
      only when the earlier ones are exhausted. -/
  select (ts : Array Term) (r : Row) (rows : List Row) (caps ms : Array Nat) (σ : Subst) (rest : Array Term)
      (n size : Nat) (sel : Array Nat) : IO (Option α) := do
    if n == 0 then
      if size != 0 then return none
      let ms' := (Array.range ms.size).map fun i => ms[i]! - sel[i]! * r.coeff
      give ts r sel σ rest fun σ rest => share ts rows ms' σ rest
    else
      let before := (caps.extract 0 (n-1)).foldl (· + ·) 0
      for t in [size - before : Nat.min size caps[n-1]! + 1] do
        if let some x ← select ts r rows caps ms σ rest (n-1) (size - t) (sel.set! (n-1) t) then
          return some x
      return none
  give (ts : Array Term) (r : Row) (sel : Array Nat) (σ : Subst) (rest : Array Term)
      (k' : Subst → Array Term → IO (Option α)) : IO (Option α) := do
    let as := expand ts sel
    match r.x with
    | none => k' σ as
    | some x =>
      let t ← if as.isEmpty then pure (e.g.mkFlat o as) else e.trueSort (e.g.mkFlat o as nf)
      if e.g.leq t.sort x.sort then k' (σ.set! x.idx t) rest else return none
  /-- First give every variable one argument, then hand out the others,
      starting from the last variable. -/
  tryGreedy (ts : Array Term) (ms : Array Nat) (vs : Array VarE) (σ : Subst) :
      IO (Option (Subst × Array Term)) := do
    let mut ms := ms
    let mut got : Array (Array Nat) := vs.map fun _ => Array.replicate ts.size 0
    for i in [0:vs.size] do
      let x := vs[i]!
      match (List.range ts.size).find? fun j => ms[j]! ≥ x.mult && e.g.leq ts[j]!.sort x.sort with
      | some j =>
        ms := ms.set! j (ms[j]! - x.mult)
        got := got.modify i fun a => a.set! j 1
      | none => if !x.takeId then return none
    let mut extra := 0
    let mut rest := Array.replicate ts.size 0
    for j in [0:ts.size] do
      if ms[j]! > 0 then
        match (List.range vs.size).reverse.find? fun i =>
            let x := vs[i]!
            x.limit && !x.unit && e.g.leq ts[j]!.sort x.sort && ms[j]! % x.mult == 0 with
        | some i => got := got.modify i fun a => a.set! j (a[j]! + ms[j]! / vs[i]!.mult)
        | none =>
          extra := extra + ms[j]!
          rest := rest.set! j ms[j]!
          if extra > ext.getD 0 then return none
    let mut σ := σ
    for i in [0:vs.size] do
      let as := expand ts got[i]!
      let t ← if as.isEmpty then pure (e.g.mkFlat o as) else e.trueSort (e.g.mkFlat o as nf)
      if !e.g.leq t.sort vs[i]!.sort then return none
      σ := σ.set! vs[i]!.idx t
    return some (σ, expand ts rest)

/-- A pattern `X * ... * X` whose variable matters nowhere else takes all
    arguments that occur often enough at once. -/
partial def nonLinear (e : Eng) (o : OpId) (p : Pat) (ss : Array Term) (nf : Bool) (σ : Subst) :
    Option (Subst × Array Term) := do
  let .acu _ gs al vs true := p | none
  if !(gs.isEmpty && al.isEmpty && vs.size == 1) then none
  let x := vs[0]!
  if x.mult < 2 || x.takeId || !(x.unit || x.limit) || !isUnbound σ[x.idx]! then none
  let (ts, ms) := runs ss
  let mut got := Array.replicate ts.size 0
  let mut rest := ms
  for i in [0:ts.size] do
    if ms[i]! ≥ x.mult && e.g.leq ts[i]!.sort x.sort then
      let n := if x.unit then 1 else ms[i]! / x.mult
      got := got.set! i n
      rest := rest.set! i (ms[i]! - n * x.mult)
      if x.unit then break
  let as := expand ts got
  if as.isEmpty then none
  return (σ.set! x.idx (e.g.mkFlat o as nf), expand ts rest)

/-- Match at the top of a subject, allowing part of an associative or
    iterated operator's arguments to stay unmatched. -/
partial def matchTop {α : Type} (e : Eng) (withExt : Bool) (p : Pat) (s : Term) (σ : Subst)
    (k : Subst → Ext → IO (Option α)) : IO (Option α) := do
  if !withExt then return ← e.matchP p s σ (k · .whole)
  match p, s with
  | .au o es, .app o' ss _ _ _ =>
    if o == o' then
      e.matchAu o (e.g.op o) s.isNF ((#[Elem.ext] ++ es).push Elem.ext) ss 0 0 0 0 σ fun σ lo hi =>
        if lo == 0 && hi == ss.size then k σ .whole
        else if hi < lo + 2 then return none else k σ (.au lo hi)
    else e.matchP p s σ (k · .whole)
  | .acu o gs al vs gr, .app o' ss _ _ _ =>
    if o == o' then
      if let some (σ, rest) := e.nonLinear o p ss s.isNF σ then
        if let some r ← k σ (if rest.isEmpty then .whole else .acu rest) then return some r
      e.matchAcu o (e.g.op o) s.isNF gs al vs gr ss (some (ss.size - 2)) σ fun σ rest =>
        k σ (if rest.isEmpty then .whole else .acu rest)
    else e.matchP p s σ (k · .whole)
  | .ground (.app o as _ _ _), .app o' ss _ _ _ =>
    let info := e.g.op o
    if o == o' && info.assoc then
      if info.comm then
        match removeAll ss as with
        | some rest => k σ (if rest.isEmpty then .whole else .acu rest)
        | none => return none
      else
        for lo in [0:ss.size + 1 - as.size] do
          if (List.range as.size).all fun i => as[i]! == ss[lo+i]! then
            if let some r ← k σ (if as.size == ss.size then .whole else .au lo (lo + as.size)) then return some r
        return none
    else e.matchP p s σ (k · .whole)
  | .iter o n q, .iter o' m a _ _ _ =>
    if o != o' || m < n then return none
    else if m == n then e.matchP q a σ (k · .whole)
    else match q with
      | .var .. =>
        -- the variable takes as many as it can, then fewer and fewer
        for j in [0:m - n + 1] do
          let part := if j == 0 then s else e.g.mkIter o (m - j) a
          if let some r ← e.matchP p part σ (k · (if j == 0 then .whole else .iter j)) then return some r
        return none
      | _ => e.matchP q a σ (k · (.iter (m - n)))
  | .ground (.iter o n a _ _ _), .iter o' m b _ _ _ =>
    if o == o' && n ≤ m && a == b then k σ (if n == m then .whole else .iter (m - n)) else return none
  | _, _ => e.matchP p s σ (k · .whole)

/-- Put a replacement back into the part of the subject that was not matched. -/
partial def plug (e : Eng) (s : Term) (x : Ext) (v : Term) : Term :=
  match x, s with
  | .whole, _ => v
  | .au lo hi, .app o ss _ _ _ => e.g.mkApp o ((ss.extract 0 lo).push v ++ ss.extract hi ss.size)
  | .acu rest, .app o .. => e.g.mkApp o (rest.push v)
  | .iter n, .iter o .. => e.g.mkIter o n v
  | _, _ => v

/-- Apply membership axioms to a reduced term until its sort is least. -/
partial def constrain (e : Eng) (o : OpId) (t : Term) : IO Term := do
  for m in e.mbs[o]! do
    if m.sort != t.sort && e.g.leq m.sort t.sort then
      let r ← e.matchP m.lhs t (Array.replicate m.vars.size unbound) fun σ => do
        e.solve (← IO.mkRef {}) m.conds 0 σ fun σ => return some σ
      if let some σ := r then
        if let some h := e.hook then h (.mb m) t σ (t.withSort m.sort)
        count e.cnt.mb
        return ← e.constrain o (t.withSort m.sort)
  return t

/-- Solve condition fragments from left to right. -/
partial def solve {α : Type} (e : Eng) (vars : VarVals) (cs : Array Frag) (i : Nat) (σ : Subst)
    (k : Subst → IO (Option α)) : IO (Option α) := do
  if i ≥ cs.size then return ← k σ
  match cs[i]! with
  | .eq l r =>
    let a ← e.evalNew l σ vars
    let b ← e.evalNew r σ vars
    if a == b then e.solve vars cs (i+1) σ k else return none
  | .assign p r =>
    let v ← e.evalNew r σ vars
    e.matchP p v σ fun σ => e.solve vars cs (i+1) σ k
  | .sort t s =>
    let v ← e.evalNew t σ vars
    if e.g.leq v.sort s then e.solve vars cs (i+1) σ k else return none
  | .rew t p =>
    let v ← e.evalNew t σ vars
    -- breadth-first over the states reachable from `v`
    let mut seen : Std.HashSet Term := ({} : Std.HashSet Term).insert v
    let mut queue := #[v]
    let mut n := 0
    if let some r ← e.matchP p v σ fun σ => e.solve vars cs (i+1) σ k then return some r
    while n < queue.size do
      let st ← IO.mkRef (seen, queue)
      let r ← e.successors queue[n]! fun _ u => do
        let (sn, q) ← st.get
        if sn.contains u then return none
        st.set (sn.insert u, q.push u)
        e.matchP p u σ fun σ => e.solve vars cs (i+1) σ k
      if r.isSome then return r
      (seen, queue) ← st.get
      n := n + 1
    return none

/-- Reduced value of a variable. -/
partial def varVal (e : Eng) (σ : Subst) (vars : VarVals) (i : Nat) : IO Term := do
  let t := σ[i]!
  if t.isNF then return t
  match (← vars.get).get? i with
  | some v => return v
  | none =>
    let v ← e.go (.red t)
    vars.modify (·.insert i v)
    return v

/-- Evaluate a right side with a fresh table for its shared parts. -/
partial def evalNew (e : Eng) (r : Rhs) (σ : Subst) (vars : VarVals) : IO Term := do
  match r with
  | .var i => e.varVal σ vars i
  | .const t => return t
  | _ => e.go (.ev r σ { parts := ← IO.mkRef {}, vars })

partial def reduce (e : Eng) (t : Term) : IO Term := do
  if t.isNF then return t else e.go (.red t)

partial def eval (e : Eng) (σ : Subst) (m : Shared) (r : Rhs) : IO Term := do
  match r with
  | .var i =>
    e.varVal σ m.vars i
  | .const t => return t
  | r => e.go (.ev r σ m)

/-- Instantiate without reducing (for arguments that are not evaluated). -/
partial def inst (e : Eng) (σ : Subst) (r : Rhs) : Term :=
  match r with
  | .var i => σ[i]!
  | .const t => t
  | .app o as => e.g.mkApp o (as.map (e.inst σ))
  | .iter o n a => e.g.mkIter o n (e.inst σ a)
  | .shared _ r => e.inst σ r

/-- The reduction loop. -/
partial def go (e : Eng) (st : State) : IO Term := do
  match st with
  | .ev r σ m => match r with
    | .var i => e.varVal σ m.vars i
    | .const t => return t
    | .shared k r =>
      match (← m.parts.get).get? k with
      | some t => return t
      | none =>
        let t ← e.go (.ev r σ m)
        m.parts.modify (·.insert k t)
        return t
    | .iter o n a =>
      let a ← e.eval σ m a
      e.go (.top (e.g.mkIter o n a))
    | .app o as =>
      let info := e.g.op o
      if info.special == .branch then
        let c ← e.eval σ m as[0]!
        match e.truth c with
        | some b =>
          count e.cnt.eq
          e.go (.ev as[if b then 1 else 2]! σ m)
        | none =>
          let a ← e.eval σ m as[1]!
          let b ← e.eval σ m as[2]!
          e.go (.top (e.g.mkApp o #[c, a, b]))
      else match info.strat with
        | none =>
          let mut bs := Array.mkEmpty as.size
          for a in as do bs := bs.push (← e.eval σ m a)
          e.go (.top (e.g.mkApp o bs))
        | some _ => e.go (.red (e.g.mkApp o (as.map (e.inst σ))))
  | .red t =>
    if t.isNF then return t else
    match t with
    | .iter o n a _ _ _ =>
      if a.isNF then e.go (.top t) else
      let a ← e.go (.red a)
      e.go (.top (e.g.mkIter o n a))
    | .app o as _ _ _ =>
      let info := e.g.op o
      if info.special == .branch then
        let c ← e.go (.red as[0]!)
        match e.truth c with
        | some b =>
          count e.cnt.eq
          e.go (.red as[if b then 1 else 2]!)
        | none =>
          let a ← e.go (.red as[1]!)
          let b ← e.go (.red as[2]!)
          e.go (.top (e.g.mkApp o #[c, a, b]))
      else match info.strat with
        | none =>
          if as.all Term.isNF then e.go (.top t) else
          let mut bs := Array.mkEmpty as.size
          for i in [0:as.size] do
            -- equal arguments of a commutative operator are one shared node
            if info.comm && i > 0 && as[i]! == as[i-1]! then bs := bs.push bs[i-1]!
            else bs := bs.push (← e.go (.red as[i]!))
          e.go (.top (e.g.mkApp o bs))
        | some strat => e.go (.strat t strat.toList)
    | t => return t
  | .strat t [] => e.finish t
  | .strat t (0 :: rest) =>
    match ← e.step t (!rest.isEmpty) with
    | some st => e.go st
    | none => e.go (.strat t rest)
  | .strat t (i :: rest) =>
    match t with
    | .app o as _ _ _ =>
      if (e.g.op o).assoc then
        -- all arguments of a flattened operator are treated alike
        let mut bs := #[]
        for a in as do bs := bs.push (← e.go (.red a))
        let t' := e.g.mkApp o bs
        if t'.head? != some o then e.go (.red t') else e.go (.strat t' rest)
      else
      let a ← e.go (.red as[i-1]!)
      let t' := e.g.mkApp o (as.set! (i-1) a)
      if t'.head? != some o then e.go (.red t') else e.go (.strat t' rest)
    | t => return t
  | .top t =>
    if t.isNF then return t else
    match t with
    | .app o .. =>
      if (e.g.op o).memo then
        match (← e.memo.get).get? t with
        | some r => return r
        | none =>
          let r ← match ← e.step t with
            | some st => e.go st
            | none => e.finish t
          e.memo.modify (·.insert t r)
          return r
      else match ← e.step t with
        | some st => e.go st
        | none => e.finish t
    | _ => match ← e.step t with
      | some st => e.go st
      | none => e.finish t

partial def finish (e : Eng) (t : Term) : IO Term := do
  match t with
  | .app o .. | .iter o .. =>
    if e.mbs[o]!.isEmpty then return t.withNF else return (← e.constrain o t).withNF
  | t => return t

partial def truth (e : Eng) (t : Term) : Option Bool :=
  match t with
  | .app o _ _ _ _ => if some o == e.g.trueOp then some true else if some o == e.g.falseOp then some false else none
  | _ => none

/-- One equational step at the top of a term whose arguments are reduced. -/
partial def step (e : Eng) (t : Term) (noOwise : Bool := false) : IO (Option State) := do
  let o := match t with | .app o .. => o | .iter o .. => o | _ => 0
  let info := e.g.op o
  if info.special matches .modelCheck then
    match ← (← modelCheckHook.get) e t with
    | .ok r =>
      if let some h := e.hook then h .builtinEq t #[] r
      count e.cnt.eq
      return some (.red r)
    | .error t' => if t' != t then return some (.strat t' [])
  else if info.special != .none then
    if let some r ← e.builtin o info t then
      if let some h := e.hook then h .builtinEq t #[] r
      count e.cnt.eq
      return some (.red r)
  let ext := info.assoc || info.iter
  for q in e.eqs[o]! do
    if noOwise && q.owise then continue
    let σ0 := Array.replicate q.vars.size unbound
    if !ext && q.conds.isEmpty then
      match fast e.g q.lhs t σ0 with
      | .fail => continue
      | .ok σ =>
        if let some h := e.hook then h (.eq q) t σ (e.inst σ q.rhs)
        count e.cnt.eq
        return some (.ev q.rhs σ { parts := ← IO.mkRef {}, vars := ← IO.mkRef {} })
      | .unk => pure ()
    let r ← e.matchTop ext q.lhs t σ0 fun σ x => do
      let vars ← IO.mkRef {}
      e.solve vars q.conds 0 σ fun σ => return some (σ, x, vars)
    if let some (σ, x, vars) := r then
      if let some h := e.hook then h (.eq q) t σ (e.plug t x (e.inst σ q.rhs))
      count e.cnt.eq
      match x with
      | .whole => return some (.ev q.rhs σ { parts := ← IO.mkRef {}, vars })
      | x =>
        let v ← e.evalNew q.rhs σ vars
        let t' := e.plug t x v
        return some (if t'.isNF then .red t' else .top t')
  return none

/-- Built-in operators.  The result still has to be reduced. -/
partial def builtin (e : Eng) (o : OpId) (info : OpInfo) (t : Term) : IO (Option Term) := do
  match info.special, t with
  | .equality neg, .app _ as _ _ _ => return e.g.boolTerm ((as[0]! == as[1]!) != neg)
  | .decompEquality, .app _ as _ _ _ => return e.decompose as[0]! as[1]!
  | .sortTest s, .app _ as _ _ _ => return e.g.boolTerm (e.g.leq as[0]!.sort s)
  | .branch, .app _ as _ _ _ => match e.truth as[0]! with
    | some b => return some as[if b then 1 else 2]!
    | none => return none
  | .counter, _ => return none
  | .qidOp op, .app _ as _ _ _ => match op, as[0]! with
    | "string", .qid _ _ s _ => return e.g.strTerm s
    | "qid", .str _ s _ => match prefixName? s with
      | some s => return e.g.qidTerm (← intern s) s
      | none => return none
    | _, _ => return none
  | .random, .app _ as _ _ _ => match e.g.natOf? as[0]! with
    | some n => return e.g.natTerm (← randomAt n)
    | none => return none
  | sp, .app _ as _ _ _ => return Builtin.apply e.g o sp as
  | _, _ => return none

/-- An operator that no equation, axiom or instantiation can change at the top. -/
partial def stable (e : Eng) (t : Term) : Bool :=
  match t with
  | .var .. => false
  | .app o .. | .iter o .. =>
    let i := e.g.op o
    e.eqs[o]!.isEmpty && i.idTerm.isNone && !i.idem
      && (i.special == .none || i.special == .sysTrue || i.special == .sysFalse)
  | _ => false

/-- The initial equality predicate `_.=._` on reduced terms. -/
partial def decompose (e : Eng) (l r : Term) : Option Term := do
  let g := e.g
  let no := g.boolTerm false
  if l == r then return ← g.boolTerm true
  if !l.hasVar && !r.hasVar then return ← no
  let eq (a b : Term) : Option Term := do
    let k := g.kindOf a.sort
    let o ← (← g.opsByName.get? "_.=._").find? fun o => (g.op o).domKind[0]? == some k
    return g.mkApp o #[a, b]
  let conn (name : String) (as : Array Term) : Option Term := do
    if as.size == 1 then return as[0]!
    let o ← (← g.opsByName.get? name)[0]?
    return g.mkApp o as
  let below (big small : Term) : Bool := match big with
    | .app _ as _ _ _ => as.contains small
    | .iter _ _ a _ _ _ => a == small
    | _ => false
  let ls := e.stable l
  let rs := e.stable r
  if !ls then
    if rs && (!l.hasVar || below r l) then return ← no else none
  if below l r then return ← no
  if l.head? != r.head? then
    if rs || !r.hasVar then return ← no else none
  match l, r with
  | .iter o n a _ _ _, .iter _ m b _ _ _ =>
    if n > m then eq (g.mkIter o (n - m) a) b
    else eq a (if n < m then g.mkIter o (m - n) b else b)
  | .app o as _ _ _, .app _ bs _ _ _ =>
    let info := g.op o
    if info.assoc && info.comm then
      let (as', bs') := e.cancel as.toList bs.toList
      if e.unequal as' bs' then no
      else if as'.length < as.size then eq (g.mkApp o as'.toArray) (g.mkApp o bs'.toArray) else none
    else if info.assoc then
      let (st, ps, xs, ys) := e.peel as.toList bs.toList []
      if st then no else
      let (st, qs, xs, ys) := e.peel xs.reverse ys.reverse []
      if st then no else
      let xs := xs.reverse; let ys := ys.reverse
      if xs.isEmpty != ys.isEmpty then no
      else if !xs.isEmpty && (let (a, b) := e.cancel xs ys; e.unequal a b) then no
      else if xs.length == as.size then none
      else
        let es ← (ps ++ qs).mapM fun (a, b) => eq a b
        let last ← if xs.isEmpty then some [] else (eq (g.mkApp o xs.toArray) (g.mkApp o ys.toArray)).map ([·])
        conn "_and_" (es ++ last).toArray
    else if info.comm then
      let a0 := as[0]!; let a1 := as[1]!; let b0 := bs[0]!; let b1 := bs[1]!
      if a0 == b0 then eq a1 b1 else if a1 == b1 then eq a0 b0
      else if a0 == b1 then eq a1 b0 else if a1 == b0 then eq a0 b1
      else
        let x ← conn "_and_" #[← eq a0 b0, ← eq a1 b1]
        let y ← conn "_and_" #[← eq a0 b1, ← eq a1 b0]
        conn "_or_" #[x, y]
    else
      let es ← (as.zip bs).mapM fun (a, b) => eq a b
      if es.isEmpty then none else conn "_and_" es
  | _, _ => none

/-- Peel off leading pairs of arguments that must be equal one by one.
    The flag tells that some pair can never be equal. -/
partial def peel (e : Eng) (as bs : List Term) (acc : List (Term × Term)) :
    Bool × List (Term × Term) × List Term × List Term :=
  match as, bs with
  | a :: as', b :: bs' =>
    if a == b then e.peel as' bs' acc else
    let fixed (t : Term) := !t.hasVar || e.stable t
    if !a.hasVar && !b.hasVar then (true, [], [], [])
    else if !(fixed a && fixed b) then (false, acc.reverse, as, bs)
    else if a.head? != b.head? then (true, [], [], [])
    else e.peel as' bs' ((a, b) :: acc)
  | _, _ => (false, acc.reverse, as, bs)

/-- Remove common elements from two multisets. -/
partial def cancel (e : Eng) (as bs : List Term) : List Term × List Term :=
  match as with
  | [] => ([], bs)
  | a :: as =>
    if bs.contains a then e.cancel as (bs.erase a)
    else let (x, y) := e.cancel as bs; (a :: x, y)

/-- Two disjoint multisets that no instantiation can make equal. -/
partial def unequal (e : Eng) (as bs : List Term) : Bool :=
  if as.isEmpty != bs.isEmpty then true else
  let fixed (t : Term) := !t.hasVar || e.stable t
  -- an element without a possible partner, if the other side cannot grow
  let lonely (xs ys : List Term) : Bool := ys.all fixed && xs.any fun x =>
    fixed x && ys.all fun y => (!x.hasVar && !y.hasVar) || x.head? != y.head?
  lonely as bs || lonely bs as || (bs.all fixed && as.length > bs.length) || (as.all fixed && as.length < bs.length)

/-- All one-step rewrites of a state by rules, in the order of positions
    (breadth first) and rules.  New states are reduced. -/
partial def successors {α : Type} (e : Eng) (t : Term) (k : Stmt → Term → IO (Option α)) :
    IO (Option α) := do
  let mut pos : Array (Term × Nat × Nat) := #[(t, 0, 0)]
  let mut n := 0
  while n < pos.size do
    let (s, _, _) := pos[n]!
    let hasRules := match s.head? with
      | some o => o < e.rls.size && !e.rls[o]!.isEmpty
      | none => false
    let known ← if hasRules then (·.contains s) <$> e.unrew.get else pure true
    let found ← IO.mkRef false
    let r ← if known then pure none else e.rulesAt s (fun q v => do
      found.set true
      -- rebuild the term above the position
      let mut u := v
      let mut i := n
      while i != 0 do
        let (_, p, a) := pos[i]!
        u := e.replaceArg pos[p]!.1 a u
        i := p
      k q (← e.reduce u))
    if r.isSome then return r
    if !known && !(← found.get) then e.unrew.modify (·.insert s)
    for (a, i) in e.subterms s do pos := pos.push (a, n, i)
    n := n + 1
  return none

/-- Arguments in which rules may be applied, with their positions.  Equal
    arguments of an AC operator are listed once. -/
partial def subterms (e : Eng) (s : Term) (all : Bool := false) : Array (Term × Nat) := Id.run do
  match s with
  | .app o as _ _ _ =>
    let info := e.g.op o
    let mut r := #[]
    for i in [0:as.size] do
      if !all && info.frozen.contains (if info.assoc then min i 1 else i) then continue
      if info.assoc && info.comm && i > 0 && as[i]! == as[i-1]! then continue
      r := r.push (as[i]!, i)
    return r
  | .iter o _ a _ _ _ => return if !all && (e.g.op o).frozen.contains 0 then #[] else #[(a, 0)]
  | _ => return #[]

partial def replaceArg (e : Eng) (s : Term) (i : Nat) (v : Term) : Term :=
  match s with
  | .app o as _ _ _ => e.g.mkApp o (as.set! i v)
  | .iter o n _ _ _ _ => e.g.mkIter o n v
  | _ => v

/-- Apply the rules for the head of `s`, at the top; the results are reduced. -/
partial def rulesAt {α : Type} (e : Eng) (s : Term) (k : Stmt → Term → IO (Option α)) :
    IO (Option α) := do
  let some o := s.head? | return none
  if o ≥ e.rls.size then return none
  for q in e.rls[o]! do
    if let some r ← e.applyRule q s (k q) then return some r
  return none

partial def applyRule {α : Type} (e : Eng) (q : Stmt) (s : Term) (k : Term → IO (Option α)) :
    IO (Option α) := do
  if q.nonexec then return none
  e.matchTop true q.lhs s (Array.replicate q.vars.size unbound) fun σ x => do
    let vars ← IO.mkRef {}
    e.solve vars q.conds 0 σ fun σ => do
      if let some h := e.hook then h (.rl q) s σ (e.plug s x (e.inst σ q.rhs))
      count e.cnt.rl
      let v ← e.evalNew q.rhs σ vars
      k (match x with | .whole => v | x => e.plug s x v)

end

/-- First rewrite with a rule at the top of `s`, taking turns between rules. -/
def ruleTurn (e : Eng) (s : Term) : IO (Option Term) := do
  let some o := s.head? | return none
  if (e.g.op o).special == .counter then
    let n ← e.counter.modifyGet fun c => let n := c.getD o 0; (n, c.insert o (n + 1))
    if let some h := e.hook then
      if let some r := e.g.natTerm n then h .builtinRl s #[] r
    count e.cnt.rl
    return e.g.natTerm n
  if o ≥ e.rls.size then return none
  let rs := e.rls[o]!
  let start := (← e.nextRule.get)[o]!
  for i in [0:rs.size] do
    let n := (start + i) % rs.size
    if let some v ← e.applyRule rs[n]! s (fun v => return some v) then
      e.nextRule.modify (·.set! o (n + 1))
      return some v
  return none

/-- `rewrite`: outermost, rule-fair. -/
partial def rewrite (e : Eng) (t : Term) (limit : Option Nat) : IO Term := do
  let t ← e.reduce t
  if limit == some 0 then return t
  let mut pos : Array (Term × Nat × Nat) := #[(t, 0, 0)]
  let mut n := 0
  while n < pos.size do
    let (s, _, _) := pos[n]!
    if let some v ← e.ruleTurn s then
      let mut u := v
      let mut i := n
      while i != 0 do
        let (_, p, a) := pos[i]!
        u := e.replaceArg pos[p]!.1 a u
        i := p
      return ← e.rewrite u (limit.map (· - 1))
    for (a, i) in e.subterms s do pos := pos.push (a, n, i)
    n := n + 1
  return t

/-- One depth-first pass of `frewrite`: up to `gas` rewrites at each
    position, arguments first.  Returns the new term and whether anything
    was rewritten. -/
partial def fairPass (e : Eng) (gas : Nat) (left : IO.Ref (Option Nat)) (t : Term) : IO (Term × Bool) := do
  let mut t := t
  let mut changed := false
  let mut done : Array (Nat × Term) := #[]
  for (a, i) in e.subterms t do
    if (← left.get) == some 0 then break
    let (a', c) ← e.fairPass gas left a
    if c then
      done := done.push (i, a')
      changed := true
  if changed then
    t := match t with
      | .app o as _ _ _ => Id.run do
        -- a shared argument is replaced in all its occurrences
        let mut bs := as
        for (i, a') in done do
          let old := as[i]!
          let mut j := i
          while j < as.size && as[j]! == old && (j == i || (e.g.op o).comm) do
            bs := bs.set! j a'
            j := j + 1
        return e.g.mkApp o bs
      | .iter o n _ _ _ _ => e.g.mkIter o n done[0]!.2
      | t => t
    t ← e.reduce t
  for _ in [0:gas] do
    if (← left.get) == some 0 then break
    match ← e.ruleTurn t with
    | none => break
    | some v =>
      t ← e.reduce v
      changed := true
      left.modify (·.map (· - 1))
  return (t, changed)

partial def frewrite (e : Eng) (t : Term) (limit : Option Nat) (gas : Nat) : IO Term := do
  let mut t ← e.reduce t
  let left ← IO.mkRef limit
  repeat
    let (t', c) ← e.fairPass gas left t
    t := t'
    if !c || (← left.get) == some 0 then break
  return t

end Eng
end Maude

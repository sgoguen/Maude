/-
  Terms and flat signatures.

  A *flat signature* (`Sig`) is what the engine works with: sorts, kinds
  and operators are plain indices into arrays.  The module system
  (`Maude/Module.lean`) produces one `Sig` for each module it is asked to
  run something in.

  Representation choices, which follow the C++ implementation where they
  are visible to the user (they decide the order in which solutions and
  results are printed):

  * arguments of associative operators are kept flattened, arguments of
    commutative operators sorted, and identities removed (`mkApp`);
  * `s_^n(t)` for an `iter` operator is one node with a count, so numbers
    are cheap;
  * the term ordering compares operators by arity, then by order of
    declaration.
-/
import Std.Data.HashMap
import Std.Data.HashSet

namespace Maude

/-- Codes of names, in order of first appearance; quoted identifiers and
    variables are ordered by code. -/
initialize nameCodes : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

def intern (s : String) : BaseIO Nat := do
  match (← nameCodes.get).get? s with
  | some n => return n
  | none =>
    nameCodes.modifyGet fun m => (m.size, m.insert s m.size)

/-- Index of a sort in `Sig.sorts`.  Kinds are sorts too (the first of each
    connected component, above all the others). -/
abbrev SortId := Nat
/-- Index of an operator in `Sig.ops`. -/
abbrev OpId := Nat

inductive Term where
  /-- a variable; `idx` is its slot in a substitution -/
  | var (code : Nat) (name : String) (sort : SortId) (idx : Nat)
  /-- `nf` means "known to be fully reduced by equations" -/
  | app (op : OpId) (args : Array Term) (sort : SortId) (hash : UInt64) (nf : Bool)
  /-- `op^n(arg)`, `n ≥ 1`, with `arg` not headed by `op` -/
  | iter (op : OpId) (n : Nat) (arg : Term) (sort : SortId) (hash : UInt64) (nf : Bool)
  | str (op : OpId) (s : String) (sort : SortId)
  | qid (op : OpId) (code : Nat) (s : String) (sort : SortId)
  | flt (op : OpId) (f : Float) (sort : SortId)
  deriving Inhabited

namespace Term

def sort : Term → SortId
  | var _ _ s _ | app _ _ s _ _ | iter _ _ _ s _ _ | str _ _ s | qid _ _ _ s | flt _ _ s => s

def hash : Term → UInt64
  | var c _ s _ => mixHash (.ofNat c) (.ofNat s)
  | app _ _ _ h _ | iter _ _ _ _ h _ => h
  | str _ s _ => Hashable.hash s
  | qid _ c _ _ => mixHash 77 (.ofNat c)
  | flt _ f _ => f.toBits

def isNF : Term → Bool
  | app _ _ _ _ nf | iter _ _ _ _ _ nf => nf
  | var .. => true
  | _ => true

def withNF (t : Term) (b : Bool := true) : Term := match t with
  | app o as s h _ => app o as s h b
  | iter o n a s h _ => iter o n a s h b
  | t => t

def withSort (t : Term) (s : SortId) : Term := match t with
  | app o as _ h b => app o as s h b
  | iter o n a _ h b => iter o n a s h b
  | t => t

def head? : Term → Option OpId
  | app o .. | iter o .. | str o .. | qid o .. | flt o .. => some o
  | var .. => none

unsafe def samePtrImpl (a b : Term) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by samePtrImpl] opaque samePtr (a b : Term) : Bool

/-- Structural equality.  Because terms are kept in normal form modulo the
    axioms, this is equality modulo axioms. -/
partial def eqv (t u : Term) : Bool :=
  samePtr t u || match t, u with
  | app o as _ h _, app o' bs _ h' _ =>
      h == h' && o == o' && as.size == bs.size && go as bs 0
  | iter o n a _ h _, iter o' n' b _ h' _ => h == h' && o == o' && n == n' && eqv a b
  | var c _ s _, var c' _ s' _ => c == c' && s == s'
  | str o a _, str o' b _ => o == o' && a == b
  | qid _ a _ _, qid _ b _ _ => a == b
  | flt o a _, flt o' b _ => o == o' && a.toBits == b.toBits
  | _, _ => false
where
  go (as bs : Array Term) (i : Nat) : Bool :=
    if i < as.size then eqv as[i]! bs[i]! && go as bs (i+1) else true

instance : BEq Term := ⟨eqv⟩
instance : Hashable Term := ⟨hash⟩

partial def hasVar : Term → Bool
  | var .. => true
  | app _ as _ _ _ => as.any hasVar
  | iter _ _ a _ _ _ => hasVar a
  | _ => false

/-- Variables, in order of first occurrence. -/
partial def vars (t : Term) (acc : Array Term := #[]) : Array Term :=
  match t with
  | var .. => if acc.contains t then acc else acc.push t
  | app _ as _ _ _ => as.foldl (fun acc a => vars a acc) acc
  | iter _ _ a _ _ _ => vars a acc
  | _ => acc

end Term

/-- Built-in behaviour attached to an operator by `special`. -/
inductive Special where
  | none
  | sysTrue | sysFalse
  | succ | minus | division
  | equality (negated : Bool)
  | decompEquality
  | branch
  | sortTest (s : SortId)
  | number (op : String)      -- NumberOpSymbol, ACU_NumberOpSymbol, CUI_NumberOpSymbol
  | floats | strings | qids (which : String)
  | floatOp (op : String) | stringOp (op : String) | qidOp (op : String)
  | random | counter
  | modelCheck
  | unsupported (name : String)
  deriving Inhabited, BEq, Repr

structure Decl where
  dom : Array SortId
  rng : SortId
  ctor : Bool := false
  deriving Inhabited

/-- A piece of an operator's mixfix syntax. -/
inductive Piece where
  | tok (s : String)
  | hole
  deriving Inhabited, BEq, Repr

instance {α : Type} [Inhabited α] : Inhabited (Thunk α) := ⟨.pure default⟩

structure OpInfo where
  /-- canonical (back-quoted) prefix name -/
  name : String
  /-- mixfix syntax; empty for operators with prefix syntax only -/
  pieces : Array Piece := #[]
  arity : Nat
  decls : Array Decl := #[]
  assoc : Bool := false
  comm : Bool := false
  idem : Bool := false
  iter : Bool := false
  leftId : Bool := false
  rightId : Bool := false
  idTerm : Option Term := none
  strat : Option (Array Nat) := none
  frozen : Array Nat := #[]
  memo : Bool := false
  ctor : Bool := false
  prec : Nat := 0
  /-- maximal precedence of each argument in mixfix syntax -/
  gather : Array Nat := #[]
  format : Array String := #[]
  special : Special := .none
  /-- index of the sort declared by a polymorphic operator's instance -/
  poly : Array Nat := #[]
  /-- position in the term ordering -/
  order : Nat := 0
  /-- sort of an application for operators of one or two arguments,
      indexed by the positions of the argument sorts in their kinds -/
  sortTab : Thunk (Array SortId) := .pure #[]
  domKind : Array SortId := #[]
  rngKind : SortId := 0
  /-- same name, same argument kinds, other result kind -/
  domOverloaded : Bool := false
  adHoc : Bool := false
  rngOverloaded : Bool := false
  deriving Inhabited

structure SortInfo where
  name : String
  kind : SortId := 0
  /-- position in its kind; 0 is the kind itself -/
  pos : Nat := 0
  deriving Inhabited

structure Sig where
  sorts : Array SortInfo := #[]
  /-- `leqTab[a * n + b] = 1` iff sort `a` is below or equal to sort `b` -/
  leqTab : ByteArray := .empty
  /-- number of sorts in each kind, indexed by the kind -/
  kindSize : Array Nat := #[]
  ops : Array OpInfo := #[]
  sortIds : Std.HashMap String SortId := {}
  opsByName : Std.HashMap String (Array OpId) := {}
  trueOp : Option OpId := none
  falseOp : Option OpId := none
  succOp : Option OpId := none
  zeroOp : Option OpId := none
  minusOp : Option OpId := none
  divOp : Option OpId := none
  strOp : Option OpId := none
  fltOp : Option OpId := none
  qidOp : Option OpId := none
  deriving Inhabited

namespace Sig

@[inline] def op (g : Sig) (o : OpId) : OpInfo := g.ops[o]!

@[inline] def leq (g : Sig) (a b : SortId) : Bool :=
  a == b || g.leqTab.get! (a * g.sorts.size + b) != 0

@[inline] def kindOf (g : Sig) (s : SortId) : SortId := g.sorts[s]!.kind

def isKind (g : Sig) (s : SortId) : Bool := g.sorts[s]!.pos == 0

/-- Sorts of a kind, the kind itself first. -/
def sortsOfKind (g : Sig) (k : SortId) : Array SortId :=
  (Array.range g.kindSize[k]!).map (k + ·)

/-- Printed name; a kind prints as its maximal sorts in brackets. -/
def sortName (g : Sig) (s : SortId) : String :=
  let i := g.sorts[s]!
  if i.pos == 0 then
    let ss := (g.sortsOfKind s).toList.drop 1
    let mx := ss.filter fun a => ss.all fun b => a == b || !g.leq a b
    "[" ++ ",".intercalate (mx.map (g.sorts[·]!.name)) ++ "]"
  else i.name

/-- Least result sort of the declarations that apply to the given sorts. -/
def computeSort (g : Sig) (info : OpInfo) (ss : Array SortId) : SortId := Id.run do
  let mut best := info.rngKind
  let mut inf : List SortId := (g.sortsOfKind info.rngKind).toList
  for d in info.decls do
    let mut ok := true
    for i in [0:ss.size] do
      if !g.leq ss[i]! d.dom[i]! then ok := false
    if ok then
      inf := inf.filter (g.leq · d.rng)
      -- `d.rng` is below all earlier results iff everything below it survived
      if inf.contains d.rng then best := d.rng
  return best

def applySort (g : Sig) (info : OpInfo) (ss : Array SortId) : SortId :=
  let tab := info.sortTab.get
  if tab.isEmpty then g.computeSort info ss
  else if ss.size == 1 then tab[ss[0]! - info.domKind[0]!]!
  else tab[(ss[0]! - info.domKind[0]!) * g.kindSize[info.domKind[1]!]! + (ss[1]! - info.domKind[1]!)]!

@[inline] def applySort2 (g : Sig) (info : OpInfo) (a b : SortId) : SortId :=
  let tab := info.sortTab.get
  if tab.isEmpty then g.computeSort info #[a, b]
  else tab[(a - info.domKind[0]!) * g.kindSize[info.domKind[1]!]! + (b - info.domKind[1]!)]!

/-- Position of a term's head in the term ordering. -/
@[inline] def headOrder (g : Sig) : Term → Nat
  -- a variable counts as a constant declared after all others
  | .var _ _ s _ => 2^19 + s
  | .app o .. | .iter o .. | .str o .. | .qid o .. | .flt o .. => g.ops[o]!.order

/-- Number of distinct elements of a sorted array. -/
def distinct (as : Array Term) : Nat := Id.run do
  let mut n := 0
  for i in [0:as.size] do
    if i == 0 || !(as[i]! == as[i-1]!) then n := n + 1
  return n

/-- Total ordering on terms in normal form modulo axioms. -/
partial def cmp (g : Sig) (t u : Term) : Ordering :=
  if Term.samePtr t u then .eq else
  match compare (g.headOrder t) (g.headOrder u) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
  match t, u with
  | .var c _ _ _, .var c' _ _ _ => compare c c'
  | .str _ a _, .str _ b _ => compare a b
  | .qid _ a _ _, .qid _ b _ _ => compare a b
  | .flt _ a _, .flt _ b _ => if a < b then .lt else if a == b then .eq else .gt
  | .iter _ n a _ _ _, .iter _ m b _ _ _ => (compare n m).then (g.cmp a b)
  | .app o as _ h _, .app _ bs _ h' _ =>
    if h == h' && t == u then .eq else
    let info := g.ops[o]!
    if info.assoc && info.comm then
      match compare (distinct as) (distinct bs) with
      | .eq => runs as bs 0 0
      | r => r
    else if info.assoc && as.size != bs.size then compare as.size bs.size
    else args as bs 0
  | _, _ => .eq
where
  args (as bs : Array Term) (i : Nat) : Ordering :=
    if i < as.size && i < bs.size then
      match g.cmp as[i]! bs[i]! with
      | .eq => args as bs (i+1)
      | r => r
    else .eq
  runEnd (as : Array Term) (i j : Nat) : Nat :=
    if j < as.size && as[j]! == as[i]! then runEnd as i (j+1) else j
  runs (as bs : Array Term) (i j : Nat) : Ordering :=
    if i < as.size && j < bs.size then
      let i' := runEnd as i (i+1)
      let j' := runEnd bs j (j+1)
      match (compare (i' - i) (j' - j)).then (g.cmp as[i]! bs[j]!) with
      | .eq => runs as bs i' j'
      | r => r
    else .eq

/-- Merge two sorted arrays. -/
partial def merge (g : Sig) (as bs : Array Term) : Array Term :=
  if as.isEmpty then bs else if bs.isEmpty then as else
  go 0 0 (Array.mkEmpty (as.size + bs.size))
where
  go (i j : Nat) (acc : Array Term) : Array Term :=
    if i < as.size then
      if j < bs.size then
        if g.cmp bs[j]! as[i]! == .lt then go i (j+1) (acc.push bs[j]!)
        else go (i+1) j (acc.push as[i]!)
      else acc ++ as.extract i as.size
    else acc ++ bs.extract j bs.size

def isId (info : OpInfo) (t : Term) : Bool :=
  match info.idTerm with
  | some e => t == e
  | none => false

def hashArgs (o : OpId) (as : Array Term) : UInt64 :=
  as.foldl (fun h a => mixHash h a.hash) (mixHash 31 (.ofNat o))

/-- Sort of an application of an associative operator to flattened arguments. -/
def assocSort (g : Sig) (info : OpInfo) (as : Array Term) : SortId := Id.run do
  let mut s := as[0]!.sort
  for i in [1:as.size] do
    s := g.applySort2 info s as[i]!.sort
  return s

/-- Application of an associative operator to arguments that are already
    flat, free of identities and (if commutative) sorted. -/
def mkFlat (g : Sig) (o : OpId) (as : Array Term) (nf : Bool := false) : Term :=
  let info := g.op o
  if as.size == 0 then info.idTerm.getD (.app o #[] info.rngKind 0 false)
  else if as.size == 1 then as[0]!
  else .app o as (g.assocSort info as) (hashArgs o as) nf

/-- Application node with its base sort and hash; no normalization. -/
@[inline] def mkRaw (g : Sig) (o : OpId) (as : Array Term) (nf : Bool := false) : Term :=
  .app o as (g.applySort (g.op o) (as.map Term.sort)) (hashArgs o as) nf

def mkIter (g : Sig) (o : OpId) (n : Nat) (a : Term) (nf : Bool := false) : Term :=
  if n == 0 then a else
  match a with
  | .iter o' m b _ _ _ => if o == o' then mk (n + m) b else mk n a
  | _ => mk n a
where
  mk (n : Nat) (a : Term) : Term :=
    let info := g.op o
    -- the sort of `f^k(a)` becomes constant after at most as many steps as
    -- there are sorts in the kind
    let bound := g.kindSize[info.rngKind]! + 1
    let s := Id.run do
      let mut s := a.sort
      for _ in [0:min n (bound + n % 2)] do s := g.applySort info #[s]
      return s
    .iter o n a s (mixHash (mixHash 57 (.ofNat o)) (mixHash (.ofNat n) a.hash)) nf

/-- Build `o(as)` in normal form modulo the axioms of `o`. -/
def mkApp (g : Sig) (o : OpId) (as : Array Term) : Term :=
  let info := g.op o
  if info.assoc then
    let needs := as.any fun a => match a with
      | .app o' .. => o' == o || (info.idTerm.isSome && isId info a)
      | _ => info.idTerm.isSome && isId info a
    if info.comm then
      if !needs then g.mkFlat o (as.qsort fun a b => g.cmp a b == .lt) else
      let (single, merged) := as.foldl (init := (#[], #[])) fun (s, m) a =>
        match a with
        | .app o' bs _ _ _ => if o' == o then (s, g.merge m bs)
            else if isId info a then (s, m) else (s.push a, m)
        | _ => if isId info a then (s, m) else (s.push a, m)
      g.mkFlat o (g.merge merged (single.qsort fun a b => g.cmp a b == .lt))
    else if !needs then g.mkFlat o as else
      let flat := as.foldl (init := #[]) fun acc a =>
        match a with
        | .app o' bs _ _ _ => if o' == o then acc ++ bs else acc.push a
        | _ => acc.push a
      if info.idTerm.isNone then g.mkFlat o flat
      else if info.leftId && info.rightId then g.mkFlat o (flat.filter fun a => !isId info a)
      else if info.leftId then
        let last := flat[flat.size-1]!
        g.mkFlat o ((flat.pop.filter fun a => !isId info a).push last)
      else
        g.mkFlat o (#[flat[0]!] ++ (flat.extract 1 flat.size).filter fun a => !isId info a)
  else if as.size == 2 && (info.comm || info.idem || info.idTerm.isSome) then
    let a := as[0]!; let b := as[1]!
    if info.leftId && isId info a then b
    else if info.rightId && isId info b then a
    else if info.idem && a == b then a
    else if info.comm && g.cmp b a == .lt then g.mkRaw o #[b, a]
    else g.mkRaw o as
  else if info.iter then g.mkIter o 1 as[0]!
  else g.mkRaw o as

def boolTerm (g : Sig) (b : Bool) : Option Term := do
  let o ← if b then g.trueOp else g.falseOp
  pure (g.mkRaw o #[] true)

def natTerm (g : Sig) (n : Nat) : Option Term := do
  let z ← g.zeroOp
  let zero := g.mkRaw z #[] true
  if n == 0 then pure zero else
  let s ← g.succOp
  pure (g.mkIter s n zero true)

def intTerm (g : Sig) (i : Int) : Option Term := do
  if i ≥ 0 then g.natTerm i.toNat else
  let m ← g.minusOp
  let n ← g.natTerm i.natAbs
  pure (g.mkRaw m #[n] true)

def natOf? (g : Sig) (t : Term) : Option Nat :=
  match t with
  | .iter o n (.app z _ _ _ _) _ _ _ =>
    if some o == g.succOp && some z == g.zeroOp then some n else none
  | .app z _ _ _ _ => if some z == g.zeroOp then some 0 else none
  | _ => none

def intOf? (g : Sig) (t : Term) : Option Int :=
  match t with
  | .app m as _ _ _ =>
    if some m == g.minusOp then
      match as[0]! with
      | .iter .. => (g.natOf? as[0]!).map fun n => -(n : Int)
      | _ => none
    else (g.natOf? t).map Int.ofNat
  | _ => (g.natOf? t).map Int.ofNat

/-- Integers and fractions in lowest terms. -/
def ratOf? (g : Sig) (t : Term) : Option (Int × Nat) :=
  match t with
  | .app d as _ _ _ =>
    if some d == g.divOp then do
      let n ← g.intOf? as[0]!
      let m ← g.natOf? as[1]!
      if m ≤ 1 || Nat.gcd n.natAbs m != 1 then none else pure (n, m)
    else (g.intOf? t).map (·, 1)
  | _ => (g.intOf? t).map (·, 1)

def ratTerm (g : Sig) (n : Int) (d : Nat) : Option Term := do
  let k := Nat.gcd n.natAbs d
  let n' := n / (k : Int)
  let d' := d / k
  if d' == 1 then g.intTerm n' else
  let o ← g.divOp
  pure (g.mkRaw o #[← g.intTerm n', ← g.natTerm d'] true)

def strTerm (g : Sig) (s : String) : Option Term := do
  let o ← g.strOp
  let info := g.op o
  -- `<Strings>` is declared once for one-character strings, once for all
  let char := info.decls[0]!.rng
  let all := info.decls[info.decls.size-1]!.rng
  pure (.str o s (if s.length == 1 then char else all))

def fltTerm (g : Sig) (f : Float) : Option Term := do
  let o ← g.fltOp
  let info := g.op o
  let fin := info.decls[0]!.rng
  let all := info.decls[info.decls.size-1]!.rng
  pure (.flt o f (if f.isFinite then fin else all))

def qidTerm (g : Sig) (code : Nat) (s : String) : Option Term := do
  let o ← g.qidOp
  pure (.qid o code s (g.op o).decls[0]!.rng)

end Sig
end Maude

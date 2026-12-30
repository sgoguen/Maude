/-
  From LTL formulas to Büchi automata, and the search for an accepting run.

  This follows `src/Temporal` of the C++ implementation step by step (very
  weak alternating automaton, generalized Büchi automaton, Büchi automaton,
  nested depth-first search), so that counterexamples come out the same.
  Sets of numbers are bit masks.
-/
namespace Maude.Ltl

inductive Bdd where
  | ff | tt
  | node (v : Nat) (hi lo : Bdd)
  deriving Inhabited, BEq

namespace Bdd

def mk (v : Nat) (hi lo : Bdd) : Bdd := if hi == lo then hi else .node v hi lo

def not : Bdd → Bdd
  | ff => tt
  | tt => ff
  | node v h l => .node v h.not l.not

partial def and : Bdd → Bdd → Bdd
  | ff, _ | _, ff => ff
  | tt, b => b
  | a, tt => a
  | a@(node v h l), b@(node w h' l') =>
    if v < w then mk v (h.and b) (l.and b)
    else if w < v then mk w (a.and h') (a.and l')
    else mk v (h.and h') (l.and l')

def or (a b : Bdd) : Bdd := (a.not.and b.not).not

def implies (a b : Bdd) : Bool := a.and b.not == ff

end Bdd

abbrev Set := Nat

@[inline] def Set.has (s : Set) (i : Nat) : Bool := s.testBit i
@[inline] def Set.sub (a b : Set) : Bool := a &&& b == a
@[inline] def Set.one (i : Nat) : Set := 1 <<< i
def Set.elems (s : Set) : List Nat := (List.range (s.log2 + 1)).filter s.testBit

inductive Op where
  | prop | tru | fls | not | next | and | or | until | release
  deriving Inhabited, BEq

/-- A formula in negative normal form, as a table of subformulas. -/
abbrev Formula := Array (Op × Nat × Nat)

def addNode (f : Formula) (n : Op × Nat × Nat) : Formula × Nat :=
  match f.findIdx? (· == n) with
  | some i => (f, i)
  | none => (f.push n, f.size)

/-- Maps with ordered numeric keys, as sorted arrays. -/
abbrev Map := Array (Nat × Bdd)

namespace Map

def put (m : Map) (k : Nat) (b : Bdd) : Map :=
  match m.findIdx? fun e => e.1 ≥ k with
  | none => m.push (k, b)
  | some i => if m[i]!.1 == k then m.set! i (k, b) else m.insertIdx! i (k, b)

/-- Union of the valuations for one key. -/
def join (m : Map) (k : Nat) (b : Bdd) : Map :=
  match m.find? (·.1 == k) with
  | some (_, c) => m.put k (c.or b)
  | none => m.put k b

/-- Add a transition.  Valuations are taken away from transitions for which
    `worse` holds, and from the new one if there are `better` ones. -/
def add (m : Map) (k : Nat) (b : Bdd) (worse better : Nat → Bool) : Map := Id.run do
  if b == .ff then return m
  let mut b := b
  let mut m := m
  for (k', c) in m do
    if k' == k then continue
    if worse k' then
      let c := c.and b.not
      m := if c == .ff then m.filter (·.1 != k') else m.put k' c
    else if better k' then
      b := b.and c.not
      if b == .ff then return m
  return m.join k b

/-- Add a transition to a conjunction of states. -/
def addSet (m : Map) (k : Nat) (b : Bdd) : Map := m.add k b (Set.sub k ·) (Set.sub · k)

def union (m n : Map) : Map := n.foldl (fun m (k, b) => m.addSet k b) m

def product (m n : Map) : Map :=
  m.foldl (fun r (k, b) => n.foldl (fun r (k', c) => r.addSet (k ||| k') (b.and c)) r) #[]

end Map

/-! ### Very weak alternating automaton -/

structure Vwaa where
  states : Array Map
  finals : Array Nat := #[]

namespace Vwaa
mutual

partial def dnf (f : Formula) (i : Nat) : StateM Vwaa Map := do
  let (op, a, b) := f[i]!
  match op with
  | .and => return Map.product (← dnf f a) (← dnf f b)
  | .or => return Map.union (← dnf f a) (← dnf f b)
  | _ =>
    transitions f i
    return #[(Set.one i, .tt)]

partial def transitions (f : Formula) (i : Nat) : StateM Vwaa Unit := do
  if !(← get).states[i]!.isEmpty then return
  let (op, a, b) := f[i]!
  let r : Map ← match op with
    | .prop => pure #[(0, .node a .tt .ff)]
    | .tru => pure #[(0, .tt)]
    | .fls => pure #[]
    | .not => pure #[(0, .node f[a]!.2.1 .ff .tt)]
    | .next => dnf f a
    | _ =>
      transitions f a
      transitions f b
      let l := (← get).states[a]!
      let r := (← get).states[b]!
      match op with
      | .and => pure (l.product r)
      | .or => pure (l.union r)
      | .until =>
        modify fun s => { s with finals := s.finals.push i }
        pure ((l.product #[(Set.one i, .tt)]).union r)
      | _ => pure ((l.addSet (Set.one i) .tt).product r)
  modify fun s => { s with states := s.states.set! i r }

end

partial def reach (sts : Array Map) (m : Map) (ren : Array (Option Nat) × Nat) : Array (Option Nat) × Nat :=
  m.foldl (init := ren) fun ren (k, _) => (Set.elems k).foldl (init := ren) fun ren j =>
    if ren.1[j]!.isSome then ren else reach sts sts[j]! (ren.1.set! j (some ren.2), ren.2 + 1)

/-- Automaton for subformula `top` with its initial conjunctions of states;
    only reachable states are kept. -/
def make (f : Formula) (top : Nat) : Vwaa × Map := Id.run do
  let (init, a) := (dnf f top).run { states := Array.replicate (top + 1) #[] }
  let (ren, n) := reach a.states init (Array.replicate (top + 1) none, 0)
  let rset (k : Nat) := (Set.elems k).foldl (fun s j => s ||| Set.one (ren[j]!.getD 0)) 0
  let rmap (m : Map) : Map := m.foldl (fun r (k, b) => r.put (rset k) b) #[]
  let mut states : Array Map := Array.replicate n #[]
  for i in [0:top+1] do
    if let some j := ren[i]! then states := states.set! j (rmap a.states[i]!)
  return ({ states, finals := a.finals.filterMap (ren[·]!) }, rmap init)

def isFair (a : Vwaa) (k : Nat) (b : Bdd) (q : Nat) : Bool :=
  !Set.has k q || a.states[q]!.any fun (k', c) => !Set.has k' q && Set.sub k' k && b.implies c

def fairness (a : Vwaa) (k : Nat) (b : Bdd) : Set :=
  (List.range a.finals.size).foldl (fun s i => if a.isFair k b a.finals[i]! then s ||| Set.one i else s) 0

end Vwaa

/-! ### Generalized Büchi automaton -/

/-- Index of a value in a table without repetitions. -/
def intern {α : Type} [BEq α] (t : Array α) (x : α) : Array α × Nat :=
  match t.findIdx? (· == x) with
  | some i => (t, i)
  | none => (t.push x, t.size)

/-- Transitions have the target state and the index of a fairness set as key. -/
@[inline] def key (s f : Nat) : Nat := s <<< 32 ||| f
@[inline] def target (k : Nat) : Nat := k >>> 32
@[inline] def fairOf (k : Nat) : Nat := k % 2^32

structure Gba where
  nFair : Nat
  /-- conjunctions of states that the states stand for -/
  sets : Array Set := #[]
  /-- transition set of each state, as an index of `trans` -/
  states : Array (Option Nat) := #[]
  trans : Array Map := #[]
  fairs : Array Set := #[]
  init : Set := 0

namespace Gba

def stateOf (k : Set) : StateM Gba Nat := modifyGet fun g =>
  let (sets, i) := intern g.sets k
  (i, { g with sets, states := if i < g.states.size then g.states else g.states.push none })

def fairIdx (k : Set) : StateM Gba Nat := modifyGet fun g =>
  let (fairs, i) := intern g.fairs k
  (i, { g with fairs })

def setTrans (i : Nat) (m : Map) : StateM Gba Unit := modify fun g =>
  let (trans, j) := intern g.trans m
  { g with trans, states := g.states.set! i (some j) }

partial def generate (a : Vwaa) (i : Nat) : StateM Gba Unit := do
  if (← get).states[i]!.isSome then return
  let comps := (← get).sets[i]!
  if comps == 0 then
    let f ← fairIdx (2 ^ (← get).nFair - 1)
    setTrans i #[(key i f, .tt)]
    return
  -- product of the transitions, sorted by target
  let mut pi : Array (Nat × Bdd) := #[]
  let mut first := true
  for c in Set.elems comps do
    if first then pi := a.states[c]!
    else
      let mut r : Array (Nat × Bdd) := #[]
      for (k, b) in pi do
        for (k', b') in a.states[c]! do
          let d := b.and b'
          if d != .ff then
            let k := k ||| k'
            r := match r.findIdx? fun e => e.1 > k with
              | some j => r.insertIdx! j (k, d)
              | none => r.push (k, d)
      pi := r
    first := false
  let mut m : Map := #[]
  for (k, b) in pi do
    let s ← stateOf k
    let f ← fairIdx (a.fairness k b)
    let g ← get
    let st (x : Nat) := g.sets[target x]!
    let fr (x : Nat) := g.fairs[fairOf x]!
    let n := key s f
    m := m.add n b (fun x => Set.sub (st n) (st x) && Set.sub (fr x) (fr n))
      (fun x => Set.sub (st x) (st n) && Set.sub (fr n) (fr x))
  setTrans i m
  for (k, _) in m do generate a (target k)

/-- Add a transition, comparing only with those to the same state. -/
def add2 (fairs : Array Set) (m : Map) (k : Nat) (b : Bdd) : Map :=
  let fr (x : Nat) := fairs[fairOf x]!
  m.add k b (fun x => target x == target k && Set.sub (fr x) (fr k))
    (fun x => target x == target k && Set.sub (fr k) (fr x))

/-- Image of a set under a partial map. -/
def remap (s : Set) (f : Array (Option Nat)) : Set :=
  (List.range f.size).foldl (fun r i => match f[i]! with
    | some j => if Set.has s i then r ||| Set.one j else r
    | none => r) 0

/-- Identify states with the same transitions. -/
partial def collapse (g : Gba) : Gba :=
  if g.trans.size ≥ g.states.size then g else Id.run do
    let mut states := #[]
    let mut trans := #[]
    for m in g.trans do
      let m' := m.foldl (fun r (k, b) => add2 g.fairs r (key (g.states[target k]!.getD 0) (fairOf k)) b) #[]
      let (t, j) := intern trans m'
      trans := t
      states := states.push (some j)
    return collapse { g with init := remap g.init g.states, states, trans, sets := #[] }

inductive Status where | dead | unfair | fair
  deriving Inhabited, BEq

/-- Strongly connected components; components reach only lower numbers. -/
partial def components (g : Gba) : Array Nat × Nat := Id.run do
  let n := g.states.size
  let (_, st) := ((Set.elems g.init).forM fun i => do
      if Set.has g.init i then let _ ← visit i : StateM (Array Nat × Array Nat × Nat × Nat × List Nat) Unit).run
    (Array.replicate n 0, Array.replicate n 0, 0, 0, [])
  return (st.2.1, st.2.2.2.1)
where
  /-- numbers, components, next number, next component, stack -/
  visit (v : Nat) : StateM (Array Nat × Array Nat × Nat × Nat × List Nat) Nat := do
    modify fun (num, comp, c, k, st) => (num.set! v (c+1), comp, c+1, k, v :: st)
    let mine := (← get).1[v]!
    let mut low := mine
    for (k, _) in g.trans[g.states[v]!.getD 0]! do
      let w := target k
      let nw := (← get).1[w]!
      let l ← if nw == 0 then visit w else pure nw
      if l < low then low := l
    if mine == low then
      let mut again := true
      while again do
        let (num, comp, c, k, st) ← get
        match st with
        | [] => again := false
        | i :: st =>
          set (num.set! i (2^40), comp.set! i k, c, k, st)
          if i == v then again := false
      modify fun (num, comp, c, k, st) => (num, comp, c, k+1, st)
    return low

/-- Remove states without accepting runs and redundant fairness sets. -/
def sccOpt (g : Gba) : Gba := Id.run do
  let n := g.states.size
  let all := 2 ^ g.nFair - 1
  let (comp, nc) := components g
  let tr (i : Nat) := g.trans[g.states[i]!.getD 0]!
  let mut status : Array Status := #[]
  let mut redundant : Array Set := #[]
  let mut essential : Set := 0
  for c in [0:nc] do
    let mut implies : Array Set := Array.replicate g.nFair all
    let mut sum : Set := 0
    let mut live := false
    let mut inner := false
    for i in [0:n] do
      if comp[i]! != c then continue
      for (k, _) in tr i do
        let d := comp[target k]!
        if d == c then
          inner := true
          let f := g.fairs[fairOf k]!
          sum := sum ||| f
          implies := (Array.range g.nFair).map fun j => if Set.has f j then implies[j]! &&& f else implies[j]!
        else if status[d]! != .dead then live := true
    if !inner || sum != all then
      status := status.push (if live then .unfair else .dead)
      redundant := redundant.push 0
    else
      let mut red : Set := 0
      for i in [0:g.nFair] do
        if !Set.has red i then red := red ||| (if Set.has implies[i]! i then implies[i]! ^^^ Set.one i else implies[i]!)
      status := status.push .fair
      redundant := redundant.push red
      essential := essential ||| (all ^^^ (all &&& red))
  let mut stateMap : Array (Option Nat) := #[]
  let mut live := 0
  for i in [0:n] do
    if status[comp[i]!]! == .dead then stateMap := stateMap.push none
    else
      stateMap := stateMap.push (some live)
      live := live + 1
  let mut fairMap : Array (Option Nat) := #[]
  let mut nFair := 0
  for i in [0:g.nFair] do
    if Set.has essential i then
      fairMap := fairMap.push (some nFair)
      nFair := nFair + 1
    else fairMap := fairMap.push none
  let mut fairs : Array Set := #[]
  let mut trans : Array Map := #[]
  let mut states := #[]
  for i in [0:n] do
    if stateMap[i]!.isNone then continue
    let c := comp[i]!
    let mut m : Map := #[]
    for (k, b) in tr i do
      let some to := stateMap[target k]! | continue
      let f := if status[c]! == .fair && comp[target k]! == c then
        remap (g.fairs[fairOf k]! ||| redundant[c]!) fairMap else 0
      let (fs, j) := intern fairs f
      fairs := fs
      m := add2 fairs m (key to j) b
    let (t, j) := intern trans m
    trans := t
    states := states.push (some j)
  return { nFair, states, trans, fairs, init := remap g.init stateMap }

def make (f : Formula) (top : Nat) : Gba := Id.run do
  let (a, init) := Vwaa.make f top
  let (_, g) := (init.forM fun (k, _) => do
      let i ← stateOf k
      modify fun g => { g with init := g.init ||| Set.one i }
      generate a i : StateM Gba Unit).run { nFair := a.finals.size }
  return (sccOpt g.collapse).collapse

end Gba

/-! ### Büchi automaton -/

structure Buchi where
  /-- transition set of each state, as an index of `trans` -/
  states : Array (Option Nat) := #[]
  trans : Array Map := #[]
  accepting : Set := 0
  init : Set := 0
  deriving Inhabited

namespace Buchi

partial def generate (g : Gba) (old inst : Nat) : StateM Buchi Unit := do
  let n := g.states.size
  let me := old + inst * n
  modify fun b => { b with states := b.states.set! me (some 0) }
  let mut m : Map := #[]
  for (k, b) in g.trans[g.states[old]!.getD 0]! do
    let f := g.fairs[fairOf k]!
    let mut j := if inst == g.nFair then 0 else inst
    while Set.has f j do j := j + 1
    let to := target k + j * n
    m := m.join to b
    if (← get).states[to]!.isNone then generate g (target k) j
  modify fun b =>
    let (trans, i) := intern b.trans m
    { b with trans, states := b.states.set! me (some i)
             accepting := if inst == g.nFair then b.accepting ||| Set.one me else b.accepting }

def collapse (b : Buchi) : Buchi := Id.run do
  let mut acc : Set := 0
  let mut non : Set := 0
  for i in [0:b.states.size] do
    if let some t := b.states[i]! then
      if Set.has b.accepting i then acc := acc ||| Set.one t else non := non ||| Set.one t
  let shared := acc &&& non
  let nt := b.trans.size
  let mut fresh := nt
  let mut accMap : Array (Option Nat) := #[]
  for i in [0:nt] do
    if Set.has shared i && b.trans[i]!.any fun (k, _) => !Set.has b.accepting k then
      accMap := accMap.push (some fresh)
      fresh := fresh + 1
    else accMap := accMap.push none
  let states := b.states.mapIdx fun i t => match t with
    | some t => if Set.has b.accepting i then (match accMap[t]! with | some r => some r | none => some t) else some t
    | none => none
  let mut newStates : Array (Option Nat) := Array.replicate fresh none
  let mut trans : Array Map := #[]
  for i in [0:nt] do
    let m := b.trans[i]!.foldl (fun r (k, c) => Map.join r (states[k]!.getD 0) c) #[]
    let (t, j) := intern trans m
    trans := t
    newStates := newStates.set! i (some j)
    if let some a := accMap[i]! then newStates := newStates.set! a (some j)
  return { states := newStates, trans, init := Gba.remap b.init states, accepting := Gba.remap b.accepting states }

partial def shrink (b : Buchi) : Buchi :=
  let c := b.collapse
  if c.states.size < b.states.size then c.shrink else c

def make (f : Formula) (top : Nat) : Buchi :=
  let g := Gba.make f top
  let n := g.states.size
  if n == 0 then {} else
  let start : Buchi := { states := Array.replicate (n * (g.nFair + 1)) none, init := g.init }
  let (_, b) := ((Set.elems g.init).forM fun i => if Set.has g.init i then generate g i 0 else pure () : StateM Buchi Unit).run start
  if b.trans.size < b.states.size then b.shrink else b

def transitions (b : Buchi) (i : Nat) : Map := b.trans[b.states[i]!.getD 0]!

end Buchi

/-! ### Search for a counterexample -/

/-- The system to check. -/
structure System where
  next : Nat → Nat → IO (Option Nat)
  /-- does proposition `p` hold in state `s`? -/
  holds : Nat → Nat → IO Bool

/-- What is known about the pairs with one system state. -/
structure Seen where
  dfs1 : Set := 0
  onStack : Set := 0
  dfs2 : Set := 0
  tested : Set := 0
  true_ : Set := 0
  deriving Inhabited

/-- A run found: the states up to the cycle, and the cycle.  Until the start
    of the cycle has been reached, `junction` is the pair where it closes. -/
structure Found where
  path : List Nat := []
  cycle : List Nat := []
  junction : Option (Nat × Nat)

structure Checker where
  sys : System
  aut : Buchi
  seen : IO.Ref (Array Seen)

namespace Checker

def upd (c : Checker) (s : Nat) (f : Seen → Seen) : IO Unit :=
  c.seen.modify fun a => (if s < a.size then a else a ++ Array.replicate (s + 1 - a.size) default).modify s f

def get (c : Checker) (s : Nat) : IO Seen := return (← c.seen.get).getD s default

partial def satisfies (c : Checker) (s : Nat) (b : Bdd) : IO Bool := do
  match b with
  | .tt => return true
  | .ff => return false
  | .node v hi lo =>
    let k ← c.get s
    let r ← if Set.has k.tested v then pure (Set.has k.true_ v) else do
      let r ← c.sys.holds s v
      c.upd s fun k => { k with tested := k.tested ||| Set.one v, true_ := if r then k.true_ ||| Set.one v else k.true_ }
      pure r
    c.satisfies s (if r then hi else lo)

mutual

/-- Second search: a way back to a pair on the stack of the first one. -/
partial def back (c : Checker) (s q : Nat) : IO (Option Found) := do
  c.upd s fun k => { k with dfs2 := k.dfs2 ||| Set.one q }
  let mut i := 0
  repeat
    let some n ← c.sys.next s i | break
    i := i + 1
    for (q', b) in c.aut.transitions q do
      if ← c.satisfies n b then
        if Set.has (← c.get n).onStack q' then return some { junction := some (n, q') }
        if !Set.has (← c.get n).dfs2 q' then
          if let some f ← c.back n q' then return some { f with path := n :: f.path }
  return none

partial def forward (c : Checker) (s q : Nat) : IO (Option Found) := do
  for (q', b) in c.aut.transitions q do
    if ← c.satisfies s b then
      if !Set.has (← c.get s).dfs1 q' then
        c.upd s fun k => { k with onStack := k.onStack ||| Set.one q' }
        let r ← match ← c.successors s q' with
          | some f => pure (some f)
          | none => if Set.has c.aut.accepting q' then c.back s q' else pure none
        if let some f := r then
          let path := s :: f.path
          if f.junction == some (s, q') then return some { path := [], cycle := path, junction := none }
          return some { f with path }
        c.upd s fun k => { k with onStack := k.onStack ^^^ Set.one q' }
  return none

partial def successors (c : Checker) (s q : Nat) : IO (Option Found) := do
  c.upd s fun k => { k with dfs1 := k.dfs1 ||| Set.one q }
  let mut i := 0
  repeat
    let some n ← c.sys.next s i | break
    i := i + 1
    if let some f ← c.forward n q then return some f
  return none

end
end Checker

/-- A run of the system that satisfies the formula: lead-in and cycle. -/
def findRun (sys : System) (f : Formula) (top : Nat) : IO (Option (List Nat × List Nat)) := do
  let aut := Buchi.make f top
  let c : Checker := { sys, aut, seen := ← IO.mkRef #[{}] }
  for q in Set.elems aut.init do
    if Set.has aut.init q then
      if let some r ← c.forward 0 q then return some (r.path, r.cycle)
  return none

end Maude.Ltl

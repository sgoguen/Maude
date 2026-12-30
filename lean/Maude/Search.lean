/-
  Compiling a flat module for the engine, and breadth-first search.
-/
import Maude.Print

namespace Maude

/-- Compile the statements of a flat module. -/
def mkEng (f : Flat) : IO Eng := do
  let g := f.sig
  let codes ← codesNow
  let n := g.ops.size
  let mut eqs : Array (Array Stmt) := Array.replicate n #[]
  let mut rls : Array (Array Stmt) := Array.replicate n #[]
  let mut mbs : Array (Array Stmt) := Array.replicate n #[]
  let mut rlsX : Array (Array Stmt) := Array.replicate n #[]
  let mut uid := 0
  let mut late : Array (OpId × Stmt) := #[]
  let own := f.mods.back!
  for m in #[own] ++ f.mods.pop do
    for s in m.stmts do
      match g.compileStmt codes s with
      | .error e => IO.eprintln s!"Warning: in module {m.name}: {e}"
      | .ok s =>
        let s := { s with uid }
        uid := uid + 1
        if s.nonexec && s.kind != .rl then continue
        for o in g.headsOf s.srcL do
          match s.kind with
          | .eq => if s.owise then late := late.push (o, s) else eqs := eqs.modify o (·.push s)
          | .rl => if s.nonexec then rlsX := rlsX.modify o (·.push s) else rls := rls.modify o (·.push s)
          | .mb => mbs := mbs.modify o (·.push s)
  for (o, s) in late do eqs := eqs.modify o (·.push s)
  -- smaller sorts first
  mbs := mbs.map fun ms => (ms.toList.mergeSort fun a b => g.sorts[a.sort]!.pos ≥ g.sorts[b.sort]!.pos).toArray
  return { g, eqs, rls, rlsX, mbs
           cnt := { eq := ← IO.mkRef 0, rl := ← IO.mkRef 0, mb := ← IO.mkRef 0 }
           memo := ← IO.mkRef {}, nextRule := ← IO.mkRef (Array.replicate n 0), counter := ← IO.mkRef {}
           unrew := ← IO.mkRef {} }

namespace Eng

def clear (e : Eng) : IO Unit := do
  e.cnt.eq.set 0
  e.cnt.rl.set 0
  e.cnt.mb.set 0

def resetRules (e : Eng) : IO Unit := do
  e.nextRule.set (Array.replicate e.g.ops.size 0)
  e.counter.set {}

end Eng

/-- Reduce a term given by the user.  Equal subterms are reduced once. -/
def Eng.start (e : Eng) (t : Term) : IO Term := do
  let vs := t.vars #[]
  let (r, _) := Sig.compileRhs (e.g.normalize (slotIn vs) t)
  e.evalNew r vs (← IO.mkRef {})

/-- Numbers of rewrites of each kind. -/
structure Cost where
  eq : Nat := 0
  rl : Nat := 0
  mb : Nat := 0
  deriving Inhabited

def Cost.sub (a b : Cost) : Cost := ⟨a.eq - b.eq, a.rl - b.rl, a.mb - b.mb⟩

/-- Results of a search, each with what it cost to get from the one before
    to it, and the cost of finding out that there are no more. -/
structure Stream (α : Type) where
  items : Array (α × Cost) := #[]
  tail : Cost := {}
  deriving Inhabited

namespace Eng

def cost (e : Eng) : IO Cost := return ⟨← e.cnt.eq.get, ← e.cnt.rl.get, ← e.cnt.mb.get⟩

def setCost (e : Eng) (c : Cost) : IO Unit := do
  e.cnt.eq.set c.eq
  e.cnt.rl.set c.rl
  e.cnt.mb.set c.mb

def charge (e : Eng) (c : Cost) : IO Unit := do
  e.cnt.eq.modify (· + c.eq)
  e.cnt.rl.modify (· + c.rl)
  e.cnt.mb.modify (· + c.mb)

/-- Run a search to the end, without counting its rewrites yet. -/
def collect {α : Type} (e : Eng) (run : (α → IO (Option Unit)) → IO (Option Unit)) : IO (Stream α) := do
  let start ← e.cost
  let last ← IO.mkRef start
  let items ← IO.mkRef (#[] : Array (α × Cost))
  let _ ← run fun a => do
    let now ← e.cost
    items.modify (·.push (a, now.sub (← last.get)))
    last.set now
    return none
  let tail := (← e.cost).sub (← last.get)
  e.setCost start
  return { items := ← items.get, tail }

end Eng

/-- How one state leads to another. -/
inductive TransLabel where
  | rule (name : String) | unlabeled | deadlock | solution
  /-- an opaque strategy -/
  | strat (name : String)
  deriving Inhabited, BEq

inductive SearchType where | one | plus | star | bang | hash
  deriving Inhabited, BEq

def SearchType.str : SearchType → String
  | one => "=>1" | plus => "=>+" | star => "=>*" | bang => "=>!" | hash => "=>#"

structure Node where
  t : Term
  parent : Nat := 0
  rule : Option Stmt := none
  /-- successors with the rules that lead to them -/
  arcs : Array (Nat × Array Stmt) := #[]
  deriving Inhabited

abbrev Graph := Array Node

/-- Breadth-first search from `init`.  `k` gets each solution and says
    whether to stop. -/
partial def search (e : Eng) (init : Term) (ty : SearchType) (depth : Option Nat) (pat : Pat) (nVars : Nat)
    (conds : Array Frag) (graph : IO.Ref Graph) (k : Nat → Subst → IO Bool) : IO Unit := do
  let t0 ← e.reduce init
  graph.set #[{ t := t0 }]
  let index ← IO.mkRef (({} : Std.HashMap Term Nat).insert t0 0)
  let maxDepth := if ty == .one then some 1 else depth
  let test (n : Nat) : IO (Option Unit) := do
    let t := (← graph.get)[n]!.t
    e.matchP pat t (Array.replicate nVars unbound) fun σ => do e.solve (← IO.mkRef {}) conds 0 σ fun σ => do
      if ← k n σ then return some () else return none
  if ty == .star then
    if (← test 0).isSome then return
  let retry ← IO.mkRef (ty == .one || ty == .plus)
  let mut explore := 0
  let mut level := 0
  let mut firstDeeper := 1
  let full := ty == .bang || ty == .hash
  while explore < (← graph.get).size do
    if explore == firstDeeper then
      level := level + 1
      firstDeeper := (← graph.get).size
    if let some d := maxDepth then
      if (if full then level > d else level == d) then break
    let cur := explore
    let lev := level
    let arcs ← IO.mkRef (0, 0, false)
    let r ← e.successors (← graph.get)[cur]!.t fun q u => do
      let (next, new) ← match (← index.get).get? u with
        | some n => pure (n, false)
        | none =>
          let n := (← graph.get).size
          graph.modify (·.push { t := u, parent := cur, rule := some q })
          index.modify (·.insert u n)
          pure (n, true)
      graph.modify fun g => g.modify cur fun nd =>
        match nd.arcs.findIdx? (·.1 == next) with
        | some i => { nd with arcs := nd.arcs.modify i fun (m, qs) =>
            (m, if qs.any (fun p => p.srcL == q.srcL && p.srcR == q.srcR && p.label == q.label) then qs else qs.push q) }
        | none => { nd with arcs := nd.arcs.push (next, #[q]) }
      let (cnt, first, returned) ← arcs.get
      arcs.set (cnt + 1, if cnt == 0 then next else first, returned)
      if ty == .bang then
        -- at the depth limit it is enough to know that there is a successor
        return if some lev == maxDepth then some false else none
      if ty == .hash then
        if !returned && cnt ≥ 1 && next != first then
          arcs.set (cnt + 1, first, true)
          return (← test cur).map fun _ => true
        return none
      if new then return (← test next).map fun _ => true
      if next == 0 && (← retry.get) then
        retry.set false
        return (← test 0).map fun _ => true
      return none
    if r == some true then return
    if ty == .bang && (← arcs.get).1 == 0 then
      if (← test cur).isSome then return
    explore := explore + 1

end Maude

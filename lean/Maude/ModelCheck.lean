/-
  The built-in operator `modelCheck`.
-/
import Maude.Search
import Maude.Buchi

namespace Maude
open Ltl

/-- The operators around a `modelCheck` operator, found by name and kind. -/
structure LtlOps where
  g : Sig
  state : SortId
  formula : SortId
  options : SortId
  result : SortId

namespace LtlOps

def of (g : Sig) (o : OpId) : LtlOps :=
  let i := g.op o
  { g, state := i.domKind[0]!, formula := i.domKind[1]!, options := i.domKind[2]!, result := i.rngKind }

def find (l : LtlOps) (name : String) (rng : SortId) (dom : Option (Array SortId) := none) : Option OpId :=
  (l.g.opsByName.getD name #[]).find? fun o =>
    let i := l.g.op o
    i.rngKind == rng && (dom.isNone || dom == some i.domKind)

def isOp (l : LtlOps) (o : OpId) (name : String) : Bool := (l.g.op o).name == name

/-- Translate a formula in negative normal form. -/
partial def build (l : LtlOps) (t : Term) (f : Formula) (props : Array Term) : Option (Nat × Formula × Array Term) := do
  let done (n : Op × Nat × Nat) (f : Formula) (ps : Array Term) :=
    let (f, i) := addNode f n
    some (i, f, ps)
  let prop :=
    let (ps, i) := match props.findIdx? (· == t) with
      | some i => (props, i)
      | none => (props.push t, props.size)
    done (.prop, i, 0) f ps
  match t with
  | .app o as _ _ _ =>
    match (l.g.op o).name, as.size with
    | "True", 0 => done (.tru, 0, 0) f props
    | "False", 0 => done (.fls, 0, 0) f props
    | "~_", 1 =>
      let (a, f, ps) ← l.build as[0]! f props
      if f[a]!.1 != .prop then none
      done (.not, a, 0) f ps
    | "O_", 1 =>
      let (a, f, ps) ← l.build as[0]! f props
      done (.next, a, 0) f ps
    | "_/\\_", 2 => pair .and as
    | "_\\/_", 2 => pair .or as
    | "_U_", 2 => pair .until as
    | "_R_", 2 => pair .release as
    | _, _ => prop
  | _ => prop
where
  pair (op : Op) (as : Array Term) : Option (Nat × Formula × Array Term) := do
    let (a, f, ps) ← l.build as[0]! f props
    let (b, f, ps) ← l.build as[1]! f ps
    let (f, i) := addNode f (op, a, b)
    return (i, f, ps)

end LtlOps

/-- A state space for model checking. -/
structure Space where
  next : Nat → Nat → IO (Option Nat)
  term : Nat → IO Term
  /-- the first way to get from one state to another -/
  label : Nat → Nat → IO TransLabel

/-- States of a system, found as they are needed.  All successors of a state
    are computed at once, but their rewrites are counted only when they are
    asked for. -/
structure PlainState where
  t : Term
  succ : Array (Nat × Cost) := #[]
  tail : Cost := {}
  known : Nat := 0
  done : Bool := false
  labels : Array (Nat × Stmt) := #[]
  deriving Inhabited

def plainSpace (e : Eng) (init : Term) : IO Space := do
  let sts ← IO.mkRef #[({ t := init, known := 0 } : PlainState)]
  let expanded ← IO.mkRef (({} : Std.HashSet Nat))
  let found : IO.Ref (Array (Array (Term × Stmt × Cost))) ← IO.mkRef #[]
  let index ← IO.mkRef (({} : Std.HashMap Term Nat).insert init 0)
  let raw ← IO.mkRef (({} : Std.HashMap Nat (Array ((Term × Stmt) × Cost) × Cost)))
  let _ := found
  let next (s i : Nat) : IO (Option Nat) := do
    if !(← expanded.get).contains s then
      expanded.modify (·.insert s)
      let t := (← sts.get)[s]!.t
      let st ← e.collect fun k => e.successors t fun q u => k (u, q)
      raw.modify (·.insert s (st.items, st.tail))
    let (items, tail) := ((← raw.get).get? s).getD (#[], {})
    repeat
      let st := (← sts.get)[s]!
      if i < st.known then break
      match items[st.known]? with
      | none =>
        if !st.done then
          e.charge tail
          sts.modify (·.modify s ({ · with done := true }))
        break
      | some ((u, q), c) =>
        e.charge c
        let n ← match (← index.get).get? u with
          | some n => pure n
          | none =>
            let n := (← sts.get).size
            sts.modify (·.push { t := u })
            index.modify (·.insert u n)
            pure n
        sts.modify (·.modify s fun st => { st with
          known := st.known + 1, succ := st.succ.push (n, c)
          labels := if st.labels.any (·.1 == n) then st.labels else st.labels.push (n, q) })
    match (← sts.get)[s]!.succ[i]? with
    | some (n, _) => return some n
    | none => return if i == 0 then some s else none
  return { next, term := fun s => return (← sts.get)[s]!.t
           label := fun s n => return match (← sts.get)[s]!.labels.find? (·.1 == n) with
             | some (_, q) => if q.label == "" then .unlabeled else .rule q.label
             | none => .deadlock }

/-- Set by `Maude/Strat.lean`: a state space under the control of a strategy. -/
initialize strategySpaceHook : IO.Ref (Eng → Term → String → List String → Bool → Bool → IO (Option Space)) ←
  IO.mkRef fun _ _ _ _ _ _ => pure none

/-- The result, or the term with a reduced formula if there is something
    wrong with it.  The arguments have not been evaluated. -/
def modelCheck (e : Eng) (t : Term) : IO (Except Term Term) := do
  let formula ← IO.mkRef t
  match ← go formula with
  | some r => return .ok r
  | none => return .error (← formula.get)
where go (formula : IO.Ref Term) : IO (Option Term) := do
  let .app o as _ _ _ := t | return none
  if as.size != 3 then return none
  let g := e.g
  let l := LtlOps.of g o
  let some neg := l.find "~_" l.formula (some #[l.formula]) | return none
  let some sat := l.find "_|=_" (g.op (g.trueOp.getD 0)).rngKind (some #[l.state, l.formula]) | return none
  let some true_ := g.boolTerm true | return none
  let some cex := l.find "counterexample" l.result | return none
  let list := (g.op cex).domKind[0]!
  let some trans := l.find "`{_`,_`}" list | return none
  let names := (g.op trans).domKind[1]!
  let const (n : String) (k : SortId) : IO Term := match l.find n k (some #[]) with
    | some o => return g.mkApp o #[]
    | none => fail s!"modelCheck: no constant {n}"
  -- the negated formula; its rewrites count only if it can be used
  let before ← e.cost
  let nf ← e.reduce as[1]!
  formula.set (g.mkApp o #[as[0]!, nf, as[2]!])
  let nf ← e.reduce (g.mkApp neg #[nf])
  let negCost := (← e.cost).sub before
  e.setCost before
  let opts ← e.reduce as[2]!
  let mut strat : Option String := none
  let mut full := false
  let mut opaques := []
  let items := match opts with
    | .app p bs _ _ _ => if l.isOp p "__" then bs else if l.isOp p "none" then #[] else #[opts]
    | _ => #[opts]
  for i in items do
    match i with
    | .app p bs _ _ _ => match (g.op p).name, (bs[0]? : Option Term) with
      | "using", some (.qid _ _ s _) =>
        if strat.isSome then
          IO.eprintln "Warning: the using option is given twice."
          return none
        strat := some s
      | "full-matchrew", _ => full := true
      | "opaque", some (.qid _ _ s _) => opaques := s :: opaques
      | "opaque", _ => pure ()
      | "using", _ =>
        IO.eprintln "Warning: the argument of the using option is not a quoted identifier."
        return none
      | _, _ => return none
    | _ => return none
  if strat.isNone then
    if full then IO.eprintln "Advisory: full-matchrew does not make sense when no strategy is given to control rewriting."
    if !opaques.isEmpty then IO.eprintln "Advisory: opaque does not make sense when no strategy is given to control rewriting."
  let some (top, f, props) := l.build nf #[] #[]
    | IO.eprintln "Advisory: negated LTL formula did not reduce to a valid negative normal form."
      return none
  let before ← e.cost
  let init ← e.reduce as[0]!
  let space? ← match strat with
    | none => some <$> plainSpace e init
    | some s => (← strategySpaceHook.get) e init s opaques full (init != as[0]!)
  let some space := space?
    | e.setCost before
      return none
  e.charge negCost
  let holds (s p : Nat) : IO Bool := do
    let r ← e.reduce (g.mkApp sat #[← space.term s, props[p]!])
    return r == true_
  match ← findRun { next := space.next, holds } f top with
  | none => return some true_
  | some (lead, cycle) =>
    let junction := cycle.headD 0
    let some app := l.find "__" list | return none
    let nil ← const "nil" list
    let mk (path : List Nat) (first : Bool) : IO Term := do
      let mut r := #[]
      for (s, i) in path.zipIdx do
        let to := path.getD (i+1) junction
        let lab ← space.label s to
        -- the loop that stands for a solution is not part of the lead-in
        if first && i + 1 == path.length && lab matches .solution then break
        let lt ← match lab with
          | .rule n => match g.qidTerm (← intern n) n with
            | some q => pure q
            | none => fail "modelCheck: no quoted identifiers"
          | .unlabeled => const "unlabeled" names
          | .deadlock => const "deadlock" names
          | .solution => const "solution" names
          | .strat n => match l.find "strat" names, g.qidTerm (← intern n) n with
            | some o, some q => pure (g.mkApp o #[q])
            | _, _ => fail "modelCheck: no operator strat"
        r := r.push (g.mkApp trans #[← space.term s, lt])
      return if r.isEmpty then nil else if r.size == 1 then r[0]! else g.mkApp app r
    return some (g.mkApp cex #[← mk lead true, ← mk cycle false])

initialize modelCheckHook.set modelCheck

end Maude

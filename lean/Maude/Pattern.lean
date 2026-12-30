/-
  Compiled statements: patterns for left sides, `Rhs` trees for right
  sides, and condition fragments.
-/
import Maude.Term

namespace Maude

/-- A variable directly under an associative operator. -/
structure VarE where
  idx : Nat
  sort : SortId
  mult : Nat := 1
  /-- the operator has an identity, and it belongs to the variable's sort -/
  takeId : Bool := false
  /-- the variable can never stand for a term headed by the operator -/
  unit : Bool := false
  /-- two terms of the variable's sort always combine to one of that sort -/
  limit : Bool := false
  deriving Inhabited

mutual
inductive Pat where
  | var (i : Nat) (s : SortId)
  /-- a pattern without variables, in normal form modulo axioms -/
  | ground (t : Term)
  | free (op : OpId) (args : Array Pat)
  | iter (op : OpId) (n : Nat) (arg : Pat)
  /-- binary operator that is commutative, idempotent or has an identity,
      but is not associative -/
  | cui (op : OpId) (a b : Pat)
  /-- associative, not commutative: a sequence of elements -/
  | au (op : OpId) (es : Array Elem)
  /-- associative and commutative: ground arguments, other non-variable
      arguments with multiplicities, and variables -/
  | acu (op : OpId) (gs : Array Term) (al : Array (Pat × Nat)) (vs : Array VarE) (greedy : Bool)

inductive Elem where
  | v (x : VarE)
  | p (p : Pat)
  /-- the unmatched part at either end when matching with extension -/
  | ext
end

instance : Inhabited Pat := ⟨.ground default⟩
instance : Inhabited Elem := ⟨.ext⟩

inductive Rhs where
  | var (i : Nat)
  | const (t : Term)
  | app (op : OpId) (args : Array Rhs)
  | iter (op : OpId) (n : Nat) (a : Rhs)
  /-- a subterm that occurs more than once, evaluated once -/
  | shared (k : Nat) (r : Rhs)
  deriving Inhabited

inductive Frag where
  | eq (l r : Rhs)
  | assign (p : Pat) (r : Rhs)
  | sort (t : Rhs) (s : SortId)
  | rew (t : Rhs) (p : Pat)
  deriving Inhabited

/-- The three parts of a condition fragment as written, for printing. -/
inductive SrcFrag where
  | eq (l r : Term) | assign (l r : Term) | sort (t : Term) (s : SortId) | rew (l r : Term)
  deriving Inhabited

inductive StmtKind where | eq | rl | mb
  deriving Inhabited, BEq

structure Stmt where
  kind : StmtKind := .eq
  label : String := ""
  /-- variables, by slot -/
  vars : Array Term := #[]
  lhs : Pat
  rhs : Rhs := default
  conds : Array Frag := #[]
  nShared : Nat := 0
  /-- variables from here on are not bound by matching -/
  nBound : Nat := 0
  /-- number of the statement in its module -/
  uid : Nat := 0
  owise : Bool := false
  nonexec : Bool := false
  /-- sort of a membership axiom -/
  sort : SortId := 0
  /-- source terms, for printing -/
  srcL : Term := default
  srcR : Term := default
  srcC : Array SrcFrag := #[]
  /-- items of the `print` attribute: texts and variables -/
  print : Option (Array (String ⊕ Term)) := none
  /-- as written, with quotes -/
  metadata : String := ""
  /-- attributes that only matter to parts that this version leaves out -/
  marks : List String := []
  deriving Inhabited

abbrev Subst := Array Term

/-- Marks a slot of a substitution that has no value yet. -/
def unbound : Term := .str 1000000007 "" 0
@[inline] def isUnbound (t : Term) : Bool := match t with
  | .str 1000000007 _ _ => true
  | _ => false

namespace Sig

/-- All sorts that `o` can give to a term with two arguments. -/
def binaryResults (g : Sig) (info : OpInfo) : Array (SortId × SortId × SortId) := Id.run do
  let mut r := #[]
  for a in g.sortsOfKind info.domKind[0]! do
    for b in g.sortsOfKind info.domKind[1]! do
      r := r.push (a, b, g.applySort2 info a b)
  return r

def mkVarE (g : Sig) (info : OpInfo) (res : Array (SortId × SortId × SortId))
    (i : Nat) (s : SortId) (mult : Nat) : VarE :=
  { idx := i, sort := s, mult
    takeId := match info.idTerm with | some e => g.leq e.sort s | none => false
    unit := !g.isKind s && res.all fun (_, _, r) => !g.leq r s
    limit := res.all fun (a, b, r) => !(g.leq a s && g.leq b s) || g.leq r s }

/-- Number of occurrences of each variable slot. -/
partial def occurrences (t : Term) (acc : Std.HashMap Nat Nat := {}) : Std.HashMap Nat Nat :=
  match t with
  | .var _ _ _ i => acc.insert i (acc.getD i 0 + 1)
  | .app _ as _ _ _ => as.foldl (fun acc a => occurrences a acc) acc
  | .iter _ _ a _ _ _ => occurrences a acc
  | _ => acc

/-- Compile a term (in normal form modulo axioms) to a pattern.
    `greedy` allows committing to the first way to split the arguments of
    an AC operator when nothing outside depends on the choice. -/
partial def compilePat (g : Sig) (occ : Std.HashMap Nat Nat) (greedy : Bool) (t : Term) : Pat :=
  if !t.hasVar then .ground t else
  match t with
  | .var _ _ s i => .var i s
  | .iter o n a _ _ _ => .iter o n (g.compilePat occ greedy a)
  | .app o as _ _ _ =>
    let info := g.op o
    if info.assoc then
      let res := g.binaryResults info
      if info.comm then Id.run do
        let mut gs := #[]
        let mut al : Array (Term × Nat) := #[]
        let mut vs : Array VarE := #[]
        let mut gr := greedy
        let mut i := 0
        while i < as.size do
          let a := as[i]!
          let mut m := 1
          while i + m < as.size && as[i+m]! == a do m := m + 1
          match a with
          | .var _ _ s j =>
            vs := vs.push (g.mkVarE info res j s m)
            if occ.getD j 0 != m then gr := false
          | _ => if a.hasVar then al := al.push (a, m) else for _ in [0:m] do gs := gs.push a
          i := i + m
        -- greedy matching of other arguments is only safe without choices below
        return .acu o gs (al.map fun (a, m) => (g.compilePat occ greedy a, m)) vs (gr && al.isEmpty)
      else
        .au o (as.map fun a => match a with
          | .var _ _ s j => .v (g.mkVarE info res j s 1)
          | _ => .p (g.compilePat occ greedy a))
    else if as.size == 2 && (info.comm || info.idem || info.idTerm.isSome) then
      .cui o (g.compilePat occ greedy as[0]!) (g.compilePat occ greedy as[1]!)
    else .free o (as.map (g.compilePat occ greedy))
  | t => .ground t

/-- Compile a right side; equal subterms are shared. -/
partial def compileRhs (t : Term) : Rhs × Nat :=
  let counts := count t {}
  let (r, st) := (go counts t).run ({}, 0)
  (r, st.2)
where
  count (t : Term) (m : Std.HashMap Term Nat) : Std.HashMap Term Nat :=
    match t with
    | .app _ as _ _ _ =>
      let n := m.getD t 0
      let m := m.insert t (n + 1)
      if n > 0 then m else as.foldl (fun m a => count a m) m
    | .iter _ _ a _ _ _ =>
      let n := m.getD t 0
      let m := m.insert t (n + 1)
      if n > 0 then m else count a m
    | _ => m
  go (counts : Std.HashMap Term Nat) (t : Term) : StateM (Std.HashMap Term Nat × Nat) Rhs := do
    let build : StateM (Std.HashMap Term Nat × Nat) Rhs := match t with
      | .var _ _ _ i => pure (.var i)
      | .app o as _ _ _ => return .app o (← as.mapM (go counts))
      | .iter o n a _ _ _ => return .iter o n (← go counts a)
      | t => pure (.const t)
    if counts.getD t 0 > 1 then
      let (ids, _) ← get
      match ids.get? t with
      | some k => return .shared k (← build)
      | none =>
        let r ← build
        let (ids, n) ← get
        set (ids.insert t n, n + 1)
        return .shared n r
    else build

end Sig
end Maude

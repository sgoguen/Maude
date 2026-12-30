/-
  Modules and views as data, and the parsing of declarations.

  Modules are kept in symbolic form: sorts and operators are referred to by
  name, so that renaming and instantiation are maps on names
  (`Maude/Module.lean`).
-/
import Maude.Parser
import Maude.Pattern

namespace Maude

/-- A term that does not depend on a particular flat signature.  Operators
    are identified by name, argument sorts and result sort. -/
inductive PTerm where
  | var (name sort : String)
  | op (name : String) (dom : Array String) (rng : String) (args : Array PTerm)
  | iter (name : String) (dom : Array String) (rng : String) (n : Nat) (arg : PTerm)
  | test (t : PTerm) (sort : String)
  | str (s : String)
  | qid (s : String)
  | flt (f : Float)
  deriving Inhabited

inductive PFrag where
  | eq (l r : PTerm) | assign (l r : PTerm) | sort (t : PTerm) (s : String) | rew (l r : PTerm)
  deriving Inhabited

inductive Branch where
  /-- `not(a)`, `test(a)`, `try(a)`, `a or-else b`, `a ? b : c`, `a !` -/
  | not | test | try | orElse | cond | bang
  deriving Inhabited, BEq

/-- Strategy expressions over terms `T` and condition fragments `F`.  The
    first number of `test` and `rew` says where to match: 0 at the top, 1 at
    the top with extension (`x`), 2 anywhere (`a`). -/
inductive Strat (T F : Type) where
  | fail | idle
  /-- a rule (`all` without a label), with values for its variables and
      strategies for its rewrite conditions -/
  | app (label : Option String) (top : Bool) (sub : Array (T × T)) (ss : Array (Strat T F))
  | call (name : String) (dom : Array String) (args : Array T)
  | one (s : Strat T F)
  | iter (s : Strat T F) (zero : Bool)
  | seq (ss : Array (Strat T F))
  | union (ss : Array (Strat T F))
  | branch (k : Branch) (ss : Array (Strat T F))
  | test (place : Nat) (p : T) (cs : Array F)
  | rew (place : Nat) (p : T) (cs : Array F) (subs : Array (T × Strat T F))
  deriving Inhabited

partial def Strat.map {T F T' F' : Type} (f : T → T') (g : F → F') (s : Strat T F) : Strat T' F' :=
  match s with
  | fail => .fail
  | idle => .idle
  | app l t sub ss => .app l t (sub.map fun (a, b) => (f a, f b)) (ss.map (map f g))
  | call n d as => .call n d (as.map f)
  | one s => .one (map f g s)
  | iter s z => .iter (map f g s) z
  | seq ss => .seq (ss.map (map f g))
  | union ss => .union (ss.map (map f g))
  | branch k ss => .branch k (ss.map (map f g))
  | test k p cs => .test k (f p) (cs.map g)
  | rew k p cs subs => .rew k (f p) (cs.map g) (subs.map fun (v, s) => (f v, map f g s))

abbrev PStrat := Strat PTerm PFrag

structure StratDecl where
  name : String
  dom : Array String
  subj : String
  metadata : String := ""
  deriving Inhabited

/-- Strategy definition `sd name(args) := body if conds`. -/
structure PDef where
  name : String
  dom : Array String
  args : Array PTerm
  body : PStrat
  conds : Array PFrag := #[]
  label : String := ""
  metadata : String := ""
  nonexec : Bool := false
  deriving Inhabited

structure PStmt where
  kind : StmtKind
  label : String := ""
  lhs : PTerm
  rhs : PTerm := default
  /-- for membership axioms -/
  sort : String := ""
  conds : Array PFrag := #[]
  owise : Bool := false
  nonexec : Bool := false
  print : Option (Array (String ⊕ PTerm)) := none
  metadata : String := ""
  marks : List String := []
  deriving Inhabited

/-- Attributes of an operator declaration, as written. -/
structure Attrs where
  assoc : Bool := false
  comm : Bool := false
  idem : Bool := false
  iter : Bool := false
  ctor : Bool := false
  memo : Bool := false
  ditto : Bool := false
  pconst : Bool := false
  leftId : Bool := false
  rightId : Bool := false
  /-- identity element, before and after parsing -/
  idToks : Array String := #[]
  idTerm : Option PTerm := none
  prec : Option Nat := none
  /-- `e`, `E` or `&` for each argument -/
  gather : Array String := #[]
  strat : Option (Array Nat) := none
  frozen : Option (Array Nat) := none
  poly : Option (Array Nat) := none
  format : Array String := #[]
  special : Special := .none
  deriving Inhabited

structure OpDecl where
  name : String
  dom : Array String
  rng : String
  attrs : Attrs := {}
  deriving Inhabited

inductive ViewExpr where
  /-- a parameter of the enclosing module -/
  | param (s : String)
  | view (s : String)
  | inst (v : ViewExpr) (args : Array ViewExpr)
  deriving Inhabited

/-- Which operators a mapping applies to: for each argument and the result,
    the names of the sorts of its kind. -/
abbrev TypeSet := Array (Array String)

structure OpMap where
  name : String
  type : Option TypeSet := none
  /-- the type as written -/
  typeSrc : Option (Array String × String) := none
  to : String := ""
  /-- mapping to a term over the named variables (only in views) -/
  term : Option (Array String × PTerm) := none
  prec : Option Nat := none
  gather : Array String := #[]
  format : Array String := #[]
  deriving Inhabited

/-- What a strategy is mapped to: a name, or an expression over variables. -/
structure StratMap where
  name : String
  dom : Option (Array String) := none
  to : String := ""
  expr : Option (Array String × PStrat) := none
  deriving Inhabited

structure Renaming where
  strats : Array StratMap := #[]
  sorts : Array (String × String) := #[]
  ops : Array OpMap := #[]
  labels : Array (String × String) := #[]
  deriving Inhabited

inductive ModExpr where
  | name (s : String)
  /-- copy of a theory for a parameter: `X :: T` -/
  | par (x : String) (t : ModExpr)
  | inst (e : ModExpr) (args : Array ViewExpr)
  | ren (e : ModExpr) (r : Renaming)
  | sum (es : Array ModExpr)
  deriving Inhabited

structure Mod where
  name : String
  /-- opening keyword -/
  key : String := "fmod"
  params : Array (String × ModExpr) := #[]
  /-- parameters of an enclosing module that are used here -/
  bound : Array (String × ModExpr) := #[]
  /-- mode and imported module; the implicitly included modules come first -/
  imports : Array (String × ModExpr) := #[]
  nAuto : Nat := 0
  sorts : Array String := #[]
  /-- `(s, t)` for `s < t` -/
  subsorts : Array (String × String) := #[]
  ops : Array OpDecl := #[]
  stmts : Array PStmt := #[]
  strats : Array StratDecl := #[]
  defs : Array PDef := #[]
  vars : Array (String × String) := #[]
  deriving Inhabited

def Mod.isTheory (m : Mod) : Bool := m.key == "fth" || m.key == "th" || m.key == "oth" || m.key == "sth"

structure View where
  name : String
  params : Array (String × ModExpr) := #[]
  source : ModExpr
  target : ModExpr
  sorts : Array (String × String) := #[]
  ops : Array OpMap := #[]
  strats : Array StratMap := #[]
  deriving Inhabited

/-! ### Names -/

partial def ViewExpr.str : ViewExpr → String
  | param s | view s => s
  | inst v args => v.str ++ "{" ++ ",".intercalate (args.map str).toList ++ "}"

/-- Quote a kind or sort list for a renaming. -/
def typeStr (t : Array String × String) : String :=
  " ".intercalate t.1.toList ++ (if t.1.isEmpty then "" else " ") ++ "-> " ++ t.2

def OpMap.str (m : OpMap) : String :=
  let ty := match m.typeSrc with | some t => " : " ++ typeStr t | none => ""
  let as := (match m.prec with | some p => [s!"prec {p}"] | none => []) ++
    (if m.gather.isEmpty then [] else ["gather (" ++ " ".intercalate m.gather.toList ++ ")"]) ++
    (if m.format.isEmpty then [] else ["format (" ++ " ".intercalate m.format.toList ++ ")"])
  s!"op {m.name}{ty} to {m.to}" ++ if as.isEmpty then "" else " [" ++ " ".intercalate as ++ "]"

def Renaming.str (r : Renaming) : String :=
  let ss := r.sorts.map fun ((a, b) : String × String) => s!"sort {a} to {b}"
  let ls := r.labels.map fun ((a, b) : String × String) => s!"label {a} to {b}"
  let ts := r.strats.map fun s => s!"strat {s.name}{match s.dom with | some d => " : " ++ String.join (d.map (· ++ " ")).toList ++ "@ ?" | none => ""} to {s.to}"
  ", ".intercalate (ss ++ r.ops.map OpMap.str ++ ls ++ ts).toList

partial def ModExpr.str : ModExpr → String
  | name s => s
  | par x t => s!"{x} :: {t.str}"
  | inst e args =>
    let s := match e with | .ren .. | .sum .. => "(" ++ e.str ++ ")" | _ => e.str
    s ++ "{" ++ ", ".intercalate (args.map ViewExpr.str).toList ++ "}"
  | ren e r =>
    let s := match e with | .sum .. => "(" ++ e.str ++ ")" | _ => e.str
    s!"{s} * ({r.str})"
  | sum es => " + ".intercalate (es.map str).toList

/-! ### Declarations -/

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- Index just after the bracket that closes the one at `pos`. -/
partial def closeBracket (ts : Array String) (pos : Nat) (depth : Nat := 0) : Nat :=
  if pos ≥ ts.size then pos else
  let t := ts[pos]!
  if t == "(" || t == "[" || t == "{" then closeBracket ts (pos+1) (depth+1)
  else if t == ")" || t == "]" || t == "}" then
    if depth ≤ 1 then pos+1 else closeBracket ts (pos+1) (depth-1)
  else if depth == 0 then pos+1 else closeBracket ts (pos+1) depth

/-- Split at a token outside of brackets. -/
def splitAtTok (ts : Array String) (sep : String) : Array (Array String) := Id.run do
  let mut r := #[]
  let mut cur := #[]
  let mut depth := 0
  for t in ts do
    if t == "(" || t == "[" || t == "{" then depth := depth + 1
    if t == ")" || t == "]" || t == "}" then depth := depth - 1
    if t == sep && depth == 0 then r := r.push cur; cur := #[]
    else cur := cur.push t
  return r.push cur

/-- One sort or kind name at `pos`: name and next position. -/
partial def sortNameAt (ts : Array String) (pos : Nat) : String × Nat :=
  if ts[pos]? == some "[" then
    let e := closeBracket ts pos
    -- a kind is named by one of its sorts
    ("[" ++ (sortNameAt ts (pos+1)).1 ++ "]", e)
  else Id.run do
    let mut s := ts.getD pos ""
    let mut p := pos + 1
    while ts[p]? == some "{" do
      let e := closeBracket ts p
      s := s ++ String.join (ts.extract p e).toList
      p := e
    return (s, p)

def sortNames (ts : Array String) : Array String := Id.run do
  let mut r := #[]
  let mut p := 0
  while p < ts.size do
    let (s, e) := sortNameAt ts p
    r := r.push s
    p := e
  return r

def stripParens (ts : Array String) : Array String :=
  if ts.size ≥ 3 && ts[0]! == "(" && closeBracket ts 0 == ts.size then ts.extract 1 (ts.size-1) else ts

def attrWords : List String :=
  ["assoc", "associative", "comm", "commutative", "id:", "left", "right", "idem", "idempotent", "iter",
   "iterated", "ctor", "constructor", "strat", "strategy", "memo", "frozen", "prec", "precedence",
   "gather", "format", "ditto", "poly", "special", "metadata", "pconst", "config", "configuration",
   "object", "msg", "message", "portal", "latex", "rpo"]

/-- The built-in named by `id-hook NAME (data)`. -/
def specialOf (ts : Array String) : Special :=
  match ts.findIdx? (· == "id-hook") with
  | none => .none
  | some i =>
    let name := ts.getD (i+1) ""
    let arg := if ts[i+2]? == some "(" then ts.getD (i+3) "" else ""
    match name with
    | "SystemTrue" => .sysTrue | "SystemFalse" => .sysFalse
    | "SuccSymbol" => .succ | "MinusSymbol" => .minus | "DivisionSymbol" => .division
    | "EqualitySymbol" =>
      -- `=/=` has `false` as the result for equal terms
      let j := (ts.findIdx? (· == "equalTerm")).getD 0
      .equality ((ts.extract j (j+3)).contains "false")
    | "CommutativeDecomposeEqualitySymbol" => .decompEquality
    | "BranchSymbol" => .branch
    | "NumberOpSymbol" | "ACU_NumberOpSymbol" | "CUI_NumberOpSymbol" => .number arg
    | "FloatSymbol" => .floats | "StringSymbol" => .strings
    | "QuotedIdentifierSymbol" => .qids arg
    | "FloatOpSymbol" => .floatOp arg | "StringOpSymbol" => .stringOp arg
    | "QuotedIdentifierOpSymbol" => .qidOp arg
    | "RandomOpSymbol" => .random | "CounterSymbol" => .counter
    | "ModelCheckerSymbol" => .modelCheck
    | n => .unsupported n

def parseAttrs (ts : Array String) : IO Attrs := do
  let mut a : Attrs := {}
  let mut p := 0
  let group (p : Nat) : Array String × Nat :=
    if ts[p]? == some "(" then
      let e := closeBracket ts p
      (ts.extract (p+1) (e-1), e)
    else (ts.extract p (p+1), p+1)
  let nats (g : Array String) : Array Nat := g.filterMap String.toNat?
  while p < ts.size do
    let t := ts[p]!
    p := p + 1
    match t with
    | "assoc" | "associative" => a := { a with assoc := true }
    | "comm" | "commutative" => a := { a with comm := true }
    | "idem" | "idempotent" => a := { a with idem := true }
    | "iter" | "iterated" => a := { a with iter := true }
    | "ctor" | "constructor" => a := { a with ctor := true }
    | "memo" => a := { a with memo := true }
    | "ditto" => a := { a with ditto := true }
    | "pconst" => a := { a with pconst := true }
    | "left" => a := { a with leftId := true }
    | "right" => a := { a with rightId := true }
    | "id:" =>
      if !a.leftId && !a.rightId then a := { a with leftId := true, rightId := true }
      let start := p
      while p < ts.size && (p == start || !attrWords.contains ts[p]!) do p := closeBracket ts p
      a := { a with idToks := ts.extract start p }
    | "prec" | "precedence" => a := { a with prec := (ts.getD p "").toNat? }; p := p + 1
    | "gather" => let (g, e) := group p; a := { a with gather := g }; p := e
    | "strat" | "strategy" => let (g, e) := group p; a := { a with strat := some (nats g) }; p := e
    | "poly" => let (g, e) := group p; a := { a with poly := some (nats g) }; p := e
    | "format" => let (g, e) := group p; a := { a with format := g }; p := e
    | "frozen" =>
      if ts[p]? == some "(" then let (g, e) := group p; a := { a with frozen := some ((nats g).map (· - 1)) }; p := e
      else a := { a with frozen := some #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] }
    | "special" => let (g, e) := group p; a := { a with special := specialOf g }; p := e
    | "metadata" | "rpo" => p := p + 1
    | "latex" => p := (group p).2
    | "config" | "configuration" | "object" | "msg" | "message" | "portal" => pure ()
    | t => fail s!"bad operator attribute {t}"
  return a

/-- `op`/`ops` declaration (without the keyword and the final period). -/
def parseOpDecl (many : Bool) (ts : Array String) : IO (Array OpDecl) := do
  -- the arrow is the last one outside brackets
  let mut arrow? : Option Nat := none
  let mut depth := 0
  for i in [0:ts.size] do
    let t := ts[i]!
    if t == "(" || t == "[" || t == "{" then depth := depth + 1
    if t == ")" || t == "]" || t == "}" then depth := depth - 1
    if depth == 0 && (t == "->" || t == "~>") then arrow? := some i
  let some arrow := arrow? | fail "missing -> in operator declaration"
  let mut colon := arrow
  while colon > 0 && ts[colon]! != ":" do colon := colon - 1
  if colon == 0 then fail "missing : in operator declaration"
  let nameToks := ts.extract 0 colon
  let names := if many then Id.run do
      let mut r := #[]
      let mut p := 0
      while p < nameToks.size do
        let e := if nameToks[p]! == "(" then closeBracket nameToks p else p + 1
        r := r.push (joinName (stripParens (nameToks.extract p e)))
        p := e
      return r
    else #[joinName (stripParens nameToks)]
  let mut dom := sortNames (ts.extract (colon+1) arrow)
  let (rng, e) := sortNameAt ts (arrow+1)
  let mut rng := rng
  if ts[arrow]! == "~>" then
    let k (s : String) := if s.startsWith "[" then s else "[" ++ s ++ "]"
    dom := dom.map k
    rng := k rng
  let attrs ← if ts[e]? == some "[" then parseAttrs (ts.extract (e+1) (ts.size-1))
    else if e < ts.size then fail s!"unexpected {ts[e]!} in operator declaration" else pure {}
  return names.map fun name => { name, dom, rng, attrs }

/-! ### Module expressions -/

partial def parseViewExpr (params : Array String) (ts : Array String) (pos : Nat) : ViewExpr × Nat := Id.run do
  let n := ts.getD pos ""
  let mut v : ViewExpr := if params.contains n then .param n else .view n
  let mut p := pos + 1
  while ts[p]? == some "{" do
    let e := closeBracket ts p
    let args := (splitAtTok (ts.extract (p+1) (e-1)) ",").map fun a => (parseViewExpr params a 0).1
    v := .inst v args
    p := e
  return (v, p)

def parseRenItem (ts : Array String) (r : Renaming) : IO Renaming := do
  let last := (List.range ts.size).reverse.find? fun i => ts[i]! == "to"
  let some i := last | fail "missing `to` in renaming"
  let src := ts.extract 1 i
  let tgt := ts.extract (i+1) ts.size
  match ts[0]! with
  | "sort" | "class" => return { r with sorts := r.sorts.push ((sortNameAt src 0).1, (sortNameAt tgt 0).1) }
  | "label" => return { r with labels := r.labels.push (src[0]!, tgt[0]!) }
  | "op" | "msg" =>
    let (tgt, attrs) ← match tgt.findIdx? (· == "[") with
      | some j => if j > 0 && tgt.back? == some "]" && attrWords.contains (tgt.getD (j+1) "") then
          pure (tgt.extract 0 j, ← parseAttrs (tgt.extract (j+1) (tgt.size-1))) else pure (tgt, {})
      | none => pure (tgt, {})
    let arrow := (List.range src.size).reverse.find? fun i => src[i]! == "->" || src[i]! == "~>"
    let (name, ty) := match arrow with
      | some a =>
        let c := ((List.range a).reverse.find? fun i => src[i]! == ":").getD 0
        (src.extract 0 c, some (sortNames (src.extract (c+1) a), (sortNameAt src (a+1)).1))
      | none => (src, none)
    let m : OpMap := { name := joinName (stripParens name), typeSrc := ty, to := joinName (stripParens tgt)
                       prec := attrs.prec, gather := attrs.gather, format := attrs.format }
    return { r with ops := r.ops.push m }
  | "strat" =>
    let c := src.findIdx? (· == ":")
    let a := src.findIdx? (· == "@")
    let dom := match c, a with
      | some c, some a => some (sortNames (src.extract (c+1) a))
      | none, some _ => some #[]
      | _, _ => none
    return { r with strats := r.strats.push { name := src[0]!, dom, to := tgt[0]! } }
  | "attr" => return r
  | t => fail s!"bad renaming item {t}"

/-- Module expression at `pos`. -/
partial def parseModExpr (params : Array String) (ts : Array String) (pos : Nat) : IO (ModExpr × Nat) := do
  let (e, p) ← product pos
  let mut es := #[e]
  let mut p := p
  while ts[p]? == some "+" do
    let (e, q) ← product (p+1)
    es := es.push e
    p := q
  return (if es.size == 1 then es[0]! else .sum es, p)
where
  product (pos : Nat) : IO (ModExpr × Nat) := do
    let mut (e, p) ← if ts[pos]? == some "(" then do
        let (e, p) ← parseModExpr params ts (pos+1)
        if ts[p]? != some ")" then fail "missing ) in module expression"
        pure (e, p+1)
      else match ts[pos]? with
        | some n => pure (ModExpr.name n, pos+1)
        | none => fail "missing module name"
    repeat
      if ts[p]? == some "{" then
        let q := closeBracket ts p
        e := .inst e ((splitAtTok (ts.extract (p+1) (q-1)) ",").map fun a => (parseViewExpr params a 0).1)
        p := q
      else if ts[p]? == some "*" then
        let q := closeBracket ts (p+1)
        let mut r : Renaming := {}
        let parts := splitAtTok (ts.extract (p+2) (q-1)) ","
        -- a comma can also be part of an operator name
        let items := parts.foldl (init := (#[] : Array (Array String))) fun a it =>
          if a.isEmpty || (it.size > 1 && ["sort", "class", "op", "msg", "label", "strat", "attr"].contains it[0]!) then a.push it
          else a.modify (a.size-1) (·.push "," ++ it)
        for it in items do
          r ← parseRenItem it r
        e := .ren e r
        p := q
      else break
    return (e, p)

/-- Parameter list `{X :: T, Y :: U}` at `pos`. -/
def parseParams (ts : Array String) (pos : Nat) : IO (Array (String × ModExpr) × Nat) := do
  if ts[pos]? != some "{" then return (#[], pos)
  let e := closeBracket ts pos
  let mut r := #[]
  for p in splitAtTok (ts.extract (pos+1) (e-1)) "," do
    if p[1]? != some "::" then fail "bad parameter"
    let (t, _) ← parseModExpr #[] p 2
    r := r.push (p[0]!, t)
  return (r, e)

end Maude

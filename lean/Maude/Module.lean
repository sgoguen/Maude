/-
  The module database: module expressions, views and flattening.

  `evalMod` turns a module expression into the name of a stored module,
  creating renamed, instantiated and summed modules on demand.  A derived
  module is a copy of the original under a `Morph` (a map on sort and
  operator names); its imports are derived in the same way.
-/
import Maude.Build

namespace Maude

structure Flat where
  /-- the module and everything it imports, in the order of flattening -/
  mods : Array Mod
  sig : Sig
  gram : Grammar
  /-- strategies, imported ones first -/
  strats : Array StratDecl := #[]
  /-- labels of rules -/
  labels : Std.HashSet String := {}
  deriving Inhabited

structure DB where
  mods : Std.HashMap String Mod := {}
  views : Std.HashMap String View := {}
  /-- names of modules made by module expressions -/
  derived : Array String := #[]
  derivedViews : Array String := #[]
  flats : Std.HashMap String Flat := {}
  /-- modules that have been read but not looked at -/
  pending : Std.HashMap String (Array Tok × Array (String × String)) := {}
  pendingViews : Std.HashMap String (Array Tok) := {}
  /-- modules included automatically, with the mode of import -/
  auto : Array (String × String) := #[]
  /-- user modules in order of definition -/
  order : Array String := #[]
  current : String := ""
  deriving Inhabited

initialize db : IO.Ref DB ← IO.mkRef {}

def liftE {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => fail e

/-! ### Maps on names -/

structure Morph where
  sort : String → String := id
  ops : Array OpMap := #[]
  labels : Array (String × String) := #[]
  strats : Array StratMap := #[]
  deriving Inhabited

namespace Morph

def sortK (f : Morph) (s : String) : String :=
  if s.startsWith "[" then "[" ++ f.sort (bareSort s) ++ "]" else f.sort s

/-- Names of parameterized constants, such as `empty{X}`, are mapped like
    sort names. -/
def constName (f : Morph) (n : String) : String :=
  if n.endsWith "`}" && !n.startsWith "`" then
    let q := f.sort (n.replace "`" "")
    ((q.replace "{" "`{").replace "}" "`}").replace "," "`,"
  else n

/-- The mapping that applies to an operator, if any. -/
def find (f : Morph) (name : String) (dom : Array String) (rng : String) : Option OpMap :=
  let fits (m : OpMap) : Bool := m.name == name && match m.type with
    | none => true
    | some ty => ty.size == dom.size + 1
        && (List.range dom.size).all (fun i => ty[i]!.contains (bareSort dom[i]!))
        && ty[dom.size]!.contains (bareSort rng)
  -- mappings with a type take precedence
  f.ops.find? (fun m => m.type.isSome && fits m) <|> f.ops.find? fits

partial def subst (as : Array (String × PTerm)) (t : PTerm) : PTerm :=
  match t with
  | .var n _ => match as.find? (·.1 == n) with | some (_, u) => u | none => t
  | .op n d r bs => .op n d r (bs.map (subst as))
  | .iter n d r k a => .iter n d r k (subst as a)
  | .test t s => .test (subst as t) s
  | t => t

partial def term (f : Morph) (t : PTerm) : PTerm :=
  match t with
  | .var n s => .var n (f.sortK s)
  | .op n d r as =>
    let as := as.map f.term
    let d' := d.map f.sortK
    let r' := f.sortK r
    match f.find n d r with
    | none => .op (if as.isEmpty then f.constName n else n) d' r' as
    | some m => match m.term with
      | none => .op m.to d' r' as
      | some (vs, u) =>
        -- a flattened argument list is regrouped for the binary replacement
        if as.size > vs.size && vs.size == 2 then
          as.toList.dropLast.foldr (fun a b => subst #[(vs[0]!, a), (vs[1]!, b)] u) as.back!
        else subst (vs.zip as) u
  | .iter n d r k a =>
    let a := f.term a
    let d' := d.map f.sortK
    let r' := f.sortK r
    match f.find n d r with
    | none => .iter n d' r' k a
    | some m => match m.term with
      | none => .iter m.to d' r' k a
      | some (vs, u) => (List.range k).foldl (fun a _ => subst (vs.zip #[a]) u) a
  | .test t s => .test (f.term t) (f.sort s)
  | t => t

def frag (f : Morph) : PFrag → PFrag
  | .eq l r => .eq (f.term l) (f.term r)
  | .assign l r => .assign (f.term l) (f.term r)
  | .rew l r => .rew (f.term l) (f.term r)
  | .sort t s => .sort (f.term t) (f.sortK s)

def stmt (f : Morph) (s : PStmt) : PStmt :=
  { s with
    lhs := f.term s.lhs, rhs := f.term s.rhs, sort := f.sortK s.sort, conds := s.conds.map f.frag
    label := match f.labels.find? (·.1 == s.label) with | some (_, l) => l | none => s.label }

def label (f : Morph) (l : String) : String :=
  match f.labels.find? (·.1 == l) with | some (_, l) => l | none => l

def findStrat (f : Morph) (name : String) (dom : Array String) : Option StratMap :=
  let fits (m : StratMap) := m.name == name && match m.dom with
    | some d => d.size == dom.size && d.map bareSort == dom.map bareSort
    | none => match m.expr with | some (vs, _) => vs.size == dom.size | none => true
  f.strats.find? (fun m => m.dom.isSome && fits m) <|> f.strats.find? fits

partial def strat (f : Morph) (s : PStrat) : PStrat :=
  match s with
  | .app l t sub ss => .app (l.map f.label) t (sub.map fun (a, b) => (f.term a, f.term b)) (ss.map f.strat)
  | .call n d as =>
    let as := as.map f.term
    match f.findStrat n d with
    | none => .call n (d.map f.sortK) as
    | some m => match m.expr with
      | none => .call m.to (d.map f.sortK) as
      | some (vs, e) =>
        let σ := vs.zip as
        let g := subst σ
        e.map g fun
          | .eq l r => .eq (g l) (g r) | .assign l r => .assign (g l) (g r)
          | .rew l r => .rew (g l) (g r) | .sort t s => .sort (g t) s
  | .one s => .one (f.strat s)
  | .iter s z => .iter (f.strat s) z
  | .seq ss => .seq (ss.map f.strat)
  | .union ss => .union (ss.map f.strat)
  | .branch k ss => .branch k (ss.map f.strat)
  | .test k p cs => .test k (f.term p) (cs.map f.frag)
  | .rew k p cs subs => .rew k (f.term p) (cs.map f.frag) (subs.map fun (v, s) => (f.term v, f.strat s))
  | s => s

def stratDecl (f : Morph) (d : StratDecl) : StratDecl :=
  { d with name := (match f.findStrat d.name d.dom with | some m => if m.expr.isSome then d.name else m.to | none => d.name)
           dom := d.dom.map f.sortK, subj := f.sortK d.subj }

def stratDef (f : Morph) (d : PDef) : PDef :=
  { d with name := (match f.findStrat d.name d.dom with | some m => if m.expr.isSome then d.name else m.to | none => d.name)
           dom := d.dom.map f.sortK, args := d.args.map f.term, conds := d.conds.map f.frag, body := f.strat d.body }

def decl (f : Morph) (d : OpDecl) : OpDecl :=
  let d' := { d with dom := d.dom.map f.sortK, rng := f.sortK d.rng, attrs := { d.attrs with idTerm := d.attrs.idTerm.map f.term } }
  match f.find d.name d.dom d.rng with
  | some m =>
    if m.term.isSome then d' else
    { d' with name := m.to, attrs := { d'.attrs with
        prec := m.prec
        gather := m.gather
        format := m.format } }
  | none => if d.dom.isEmpty then { d' with name := f.constName d.name } else d'

/-- Everything a module declares itself, under a map. -/
def mod (f : Morph) (m : Mod) : Mod :=
  { m with
    sorts := m.sorts.map f.sort
    subsorts := m.subsorts.map fun (a, b) => (f.sort a, f.sort b)
    ops := m.ops.map f.decl
    stmts := m.stmts.map f.stmt
    strats := m.strats.map f.stratDecl
    defs := m.defs.map f.stratDef
    vars := m.vars.map fun (x, s) => (x, f.sortK s) }

end Morph

/-- What happens to a parameter name in structured sort names. -/
structure ParamSub where
  name : String
  /-- text of the argument -/
  arg : String
  /-- the argument is a view to a theory, so the parameter stays -/
  stays : Bool := false

/-- Replace parameters in names such as `List{X}` or `Map{X,Set{Y}}`. -/
partial def substName (ps : Array ParamSub) (s : String) : String :=
  if ps.isEmpty || !s.contains '{' then s else
  let ts := (lexAll s).map (·.s)
  let base := ts[0]!
  Id.run do
    let mut r := base
    let mut p := 1
    while ts[p]? == some "{" do
      let e := closeBracket ts p
      let args := splitAtTok (ts.extract (p+1) (e-1)) ","
      let mut new := #[]
      let mut kept := #[]
      for a in args do
        let a := String.join a.toList
        match ps.find? (·.name == a) with
        | some q => new := new.push q.arg; if q.stays then kept := kept.push a
        | none => new := new.push (substName ps a)
      r := r ++ "{" ++ ",".intercalate new.toList ++ "}"
      if !kept.isEmpty then r := r ++ "{" ++ ",".intercalate kept.toList ++ "}"
      p := e
    return r

/-- Replacements for parameters.  The flag tells that the argument is a view
    to a theory; the result of `M{X}` is then `M{V}{X}`, since the parameter
    of the view's target still has to be bound. -/
abbrev ParamArgs := Array (String × ViewExpr × Bool)

mutual
/-- Replace parameters in a list of arguments; also returns the parameters
    that have to be bound in a second step. -/
partial def substArgs (σ : ParamArgs) (as : Array ViewExpr) : Array ViewExpr × Array ViewExpr :=
  as.foldl (init := (#[], #[])) fun (r, kept) a =>
    match a with
    | .param s => match σ.find? (·.1 == s) with
      | some (_, w, stays) => (r.push w, if stays then kept.push a else kept)
      | none => (r.push a, kept)
    | v => (r.push (substView σ v), kept)

partial def substView (σ : ParamArgs) (v : ViewExpr) : ViewExpr :=
  match v with
  | .param s => match σ.find? (·.1 == s) with | some (_, w, _) => w | none => v
  | .view _ => v
  | .inst v as =>
    let (as, kept) := substArgs σ as
    let r := .inst (substView σ v) as
    if kept.isEmpty then r else .inst r kept
end

partial def substMod (f : Morph) (σ : ParamArgs) (e : ModExpr) : ModExpr :=
  match e with
  | .name _ => e
  | .par .. => e
  | .inst e as =>
    let (as, kept) := substArgs σ as
    let r := .inst (substMod f σ e) as
    if kept.isEmpty then r else .inst r kept
  | .ren e r => 
    -- names in the renaming mention the parameters too
    let ty (t : Option TypeSet) := t.map fun ss => ss.map fun s => s.map f.sort
    .ren (substMod f σ e) { r with
      sorts := r.sorts.map fun (a, b) => (f.sort a, f.sort b)
      ops := r.ops.map fun m => { m with
        name := f.constName m.name, to := f.constName m.to, type := ty m.type
        typeSrc := m.typeSrc.map fun (d, s) => (d.map f.sortK, f.sortK s) } }
  | .sum es => .sum (es.map (substMod f σ))

/-! ### Statements -/

structure RawStmt where
  key : String
  toks : Array Tok
  deriving Inhabited

def strs (ts : Array Tok) : Array String := ts.map (·.s)

def codesNow : IO (Std.HashMap String Nat) := nameCodes.get

/-- Conditions starting at `pos`: every way to read `pos ..` up to `stop`. -/
partial def parseConds (gr : Grammar) (ts : Array String) (tab : Table) (pos stop : Nat) : Option (Array SrcFrag) :=
  if pos ≥ ts.size then none else
  tab[pos]!.findSome? fun it =>
    let next (f : SrcFrag) (e : Nat) : Option (Array SrcFrag) :=
      if e == stop then some #[f]
      else if ts[e]? == some "/\\" then (parseConds gr ts tab (e+1) stop).map (#[f] ++ ·)
      else none
    let pair (mk : Term → Term → SrcFrag) : Option (Array SrcFrag) :=
      (tab.getD (it.stop+1) #[]).findSome? fun jt => if jt.kind == it.kind then next (mk it.t jt.t) jt.stop else none
    let here := match ts[it.stop]? with
      | some "=" => pair .eq
      | some ":=" => pair .assign
      | some "=>" => pair .rew
      | some ":" => (gr.sortsAt ts (it.stop+1)).findSome? fun (s, e) =>
          if gr.g.kindOf s == it.kind then next (.sort it.t s) e else none
      | _ => none
    here <|> (match gr.g.trueOp with
      | some o => if (gr.g.op o).rngKind == it.kind then next (.eq it.t (rawApp o #[])) it.stop else none
      | none => none)

/-- Conditions starting at `pos`, with all the places where they can end. -/
partial def condsAt (gr : Grammar) (ts : Array String) (tab : Table) (pos : Nat) : List (Array SrcFrag × Nat) :=
  if pos ≥ ts.size then [] else
  tab[pos]!.toList.flatMap fun it =>
    let next (f : SrcFrag) (e : Nat) : List (Array SrcFrag × Nat) :=
      (#[f], e) :: if ts[e]? == some "/\\" then (condsAt gr ts tab (e+1)).map fun (fs, e) => (#[f] ++ fs, e) else []
    let pair (mk : Term → Term → SrcFrag) :=
      (tab.getD (it.stop+1) #[]).toList.flatMap fun jt => if jt.kind == it.kind then next (mk it.t jt.t) jt.stop else []
    let here := match ts[it.stop]? with
      | some "=" => pair .eq
      | some ":=" => pair .assign
      | some "=>" => pair .rew
      | some ":" => (gr.sortsAt ts (it.stop+1)).flatMap fun (s, e) =>
          if gr.g.kindOf s == it.kind then next (.sort it.t s) e else []
      | _ => []
    here ++ (match gr.g.trueOp with
      | some o => if (gr.g.op o).rngKind == it.kind then next (.eq it.t (rawApp o #[])) it.stop else []
      | none => [])

/-- Everything needed to parse strategy expressions. -/
structure StratGrammar where
  gr : Grammar
  strats : Array StratDecl
  labels : Std.HashSet String
  ts : Array String
  tab : Table

abbrev RStrat := Strat Term SrcFrag

namespace StratGrammar

mutual

/-- Strategy expressions at `pos` with a precedence of at most `mx`, with
    precedence and end. -/
partial def at_ (p : StratGrammar) (pos mx : Nat) : List (RStrat × Nat × Nat) :=
  (p.prim pos).flatMap fun (s, q, e) => if q ≤ mx then p.more s q e mx else []

partial def more (p : StratGrammar) (s : RStrat) (q e mx : Nat) : List (RStrat × Nat × Nat) :=
  let tok := p.ts.getD e ""
  let infixOp (prec : Nat) (mk : RStrat → Nat → RStrat) : List (RStrat × Nat × Nat) :=
    if q < prec && prec ≤ mx then
      (p.at_ (e+1) prec).flatMap fun (r, q', e') => p.more (mk r q') prec e' mx
    else []
  (s, q, e) :: match tok with
    | "*" => if q == 0 then p.more (.iter s true) 0 (e+1) mx else []
    | "+" => if q == 0 then p.more (.iter s false) 0 (e+1) mx else []
    | "!" => if q == 0 then p.more (.branch .bang #[s]) 0 (e+1) mx else []
    | ";" => infixOp 39 fun r q' => match r with
        | .seq ss => if q' == 39 then .seq (#[s] ++ ss) else .seq #[s, r]
        | _ => .seq #[s, r]
    | "|" => infixOp 41 fun r q' => match r with
        | .union ss => if q' == 41 then .union (#[s] ++ ss) else .union #[s, r]
        | _ => .union #[s, r]
    | "or-else" => infixOp 43 fun r _ => .branch .orElse #[s, r]
    | "?" => if q < 55 && 55 ≤ mx then
        (p.at_ (e+1) 127).flatMap fun (a, _, e) =>
          if p.ts[e]? == some ":" then
            (p.at_ (e+1) 55).flatMap fun (b, _, e) => p.more (.branch .cond #[s, a, b]) 55 e mx
          else []
      else []
    | _ => []

partial def prim (p : StratGrammar) (pos : Nat) : List (RStrat × Nat × Nat) :=
  let t := p.ts.getD pos ""
  let tok (i : Nat) := p.ts.getD i ""
  let wrapped (mk : RStrat → Option RStrat) : List (RStrat × Nat × Nat) :=
    if tok (pos+1) == "(" then
      (p.at_ (pos+2) 127).filterMap fun (s, _, e) => if tok e == ")" then (mk s).map (·, 0, e+1) else none
    else []
  -- optional condition after a pattern
  let suchThat (e : Nat) : List (Array SrcFrag × Nat) :=
    (#[], e) :: if tok e == "s.t." then condsAt p.gr p.ts p.tab (e+1)
      else if tok e == "such" && tok (e+1) == "that" then condsAt p.gr p.ts p.tab (e+2) else []
  let test (k : Nat) := (p.tab.getD (pos+1) #[]).toList.flatMap fun it =>
    (suchThat it.stop).map fun (cs, e) => (.test k it.t cs, 21, e)
  let rew (k : Nat) := (p.tab.getD (pos+1) #[]).toList.flatMap fun it =>
    (suchThat it.stop).flatMap fun (cs, e) => if tok e == "by" then
      (p.usings (e+1)).map fun (us, e) => (.rew k it.t cs us, 21, e) else []
  let fixed := match t with
    | "fail" => [(.fail, 0, pos+1)]
    | "idle" => [(.idle, 0, pos+1)]
    | "all" => [(.app none false #[] #[], 0, pos+1)]
    | "(" => (p.at_ (pos+1) 127).filterMap fun (s, _, e) => if tok e == ")" then some (s, 0, e+1) else none
    | "top" => wrapped fun s => match s with
        | .app l _ sub ss => some (.app l true sub ss)
        | s => some s
    | "one" => wrapped fun s => some (.one s)
    | "not" => wrapped fun s => some (.branch .not #[s])
    | "test" => wrapped fun s => some (.branch .test #[s])
    | "try" => wrapped fun s => some (.branch .try #[s])
    | "match" => test 0 | "xmatch" => test 1 | "amatch" => test 2
    | "matchrew" => rew 0 | "xmatchrew" => rew 1 | "amatchrew" => rew 2
    | _ => []
  let calls := p.strats.toList.flatMap fun d =>
    if d.name != t then [] else
    if d.dom.isEmpty then
      (if p.labels.contains t then [] else [(Strat.call t d.dom #[], 0, pos+1)])
        ++ (if tok (pos+1) == "(" && tok (pos+2) == ")" then [(.call t d.dom #[], 0, pos+3)] else [])
    else if tok (pos+1) == "(" then (p.args d.dom.toList (pos+2)).map fun (as, e) => (.call t d.dom as.toArray, 0, e)
    else []
  let apps := if !p.labels.contains t then [] else
    let subs := if tok (pos+1) == "[" then p.subst (pos+2) else []
    let base : List (Array (Term × Term) × Nat) := (#[], pos+1) :: subs
    base.flatMap fun (σ, e) =>
      (Strat.app (some t) false σ #[], 0, e) ::
        if tok e == "{" then (p.list (e+1)).map fun (ss, e) => (.app (some t) false σ ss, 0, e) else []
  fixed ++ calls ++ apps

/-- `X <- t, ... ]` -/
partial def subst (p : StratGrammar) (pos : Nat) : List (Array (Term × Term) × Nat) :=
  (p.tab.getD pos #[]).toList.flatMap fun it =>
    if !(it.t matches .var ..) || p.ts[it.stop]? != some "<-" then [] else
    (p.tab.getD (it.stop+1) #[]).toList.flatMap fun jt =>
      if jt.kind != it.kind then [] else match p.ts[jt.stop]? with
      | some "]" => [(#[(it.t, jt.t)], jt.stop+1)]
      | some "," => (p.subst (jt.stop+1)).map fun (r, e) => (#[(it.t, jt.t)] ++ r, e)
      | _ => []

/-- `s, ... }` -/
partial def list (p : StratGrammar) (pos : Nat) : List (Array RStrat × Nat) :=
  (p.at_ pos 127).flatMap fun (s, _, e) => match p.ts[e]? with
    | some "}" => [(#[s], e+1)]
    | some "," => (p.list (e+1)).map fun (r, e) => (#[s] ++ r, e)
    | _ => []

/-- `X using s, ...` -/
partial def usings (p : StratGrammar) (pos : Nat) : List (Array (Term × RStrat) × Nat) :=
  (p.tab.getD pos #[]).toList.flatMap fun it =>
    if p.ts[it.stop]? != some "using" then [] else
    (p.at_ (it.stop+1) 20).flatMap fun (s, _, e) =>
      (if p.ts[e]? == some "," then (p.usings (e+1)).map fun (r, e) => (#[(it.t, s)] ++ r, e) else [])
        ++ [(#[(it.t, s)], e)]

/-- Arguments of a strategy call, up to the closing parenthesis. -/
partial def args (p : StratGrammar) (dom : List String) (pos : Nat) : List (List Term × Nat) :=
  match dom with
  | [] => []
  | s :: dom =>
    let k := (p.gr.g.sort? s).map p.gr.g.kindOf
    (p.tab.getD pos #[]).toList.flatMap fun it =>
      if some it.kind != k then [] else
      match p.ts[it.stop]?, dom with
      | some ")", [] => [([it.t], it.stop+1)]
      | some ",", _ :: _ => (p.args dom (it.stop+1)).map fun (r, e) => (it.t :: r, e)
      | _, _ => []

end
end StratGrammar

def fragP (g : Sig) (c : SrcFrag) : PFrag :=
  match c with
  | .eq a b => .eq (g.toP a) (g.toP b)
  | .assign a b => .assign (g.toP a) (g.toP b)
  | .rew a b => .rew (g.toP a) (g.toP b)
  | .sort t s => .sort (g.toP t) g.sorts[s]!.name

/-- A term that covers `pos .. stop`. -/
def termAt (tab : Table) (pos stop : Nat) : Option Item := (tab.getD pos #[]).find? (·.stop == stop)

def stmtAttrWords : List String :=
  ["label", "metadata", "nonexec", "owise", "otherwise", "print", "variant", "narrowing", "dnt", "latex"]

/-- Take trailing attributes `[...]` off a statement. -/
def splitAttrs (ts : Array String) : Array String × Array String :=
  if ts.back? != some "]" then (ts, #[]) else
  match (List.range ts.size).reverse.find? fun i => ts[i]! == "[" && closeBracket ts i == ts.size with
  | some i => if i > 0 && stmtAttrWords.contains (ts.getD (i+1) "") then (ts.extract 0 i, ts.extract (i+1) (ts.size-1)) else (ts, #[])
  | none => (ts, #[])

/-- Strategy definition: `sd call := expression` or `csd ... if condition`. -/
def parseDef (gr : Grammar) (strats : Array StratDecl) (labels : Std.HashSet String) (key : String)
    (toks : Array String) : IO PDef := do
  let mut ts := toks
  let mut label := ""
  if ts[0]? == some "[" && ts[2]? == some "]" && ts[3]? == some ":" then
    label := ts[1]!
    ts := ts.extract 4 ts.size
  let (rest, attrs) := splitAttrs ts
  ts := rest
  if let some j := attrs.findIdx? (· == "label") then label := attrs.getD (j+1) ""
  let metadata := match attrs.findIdx? (· == "metadata") with | some j => attrs.getD (j+1) "" | none => ""
  let codes ← codesNow
  let cond := key == "csd"
  let body := ts
  let read (gr : Grammar) : Option PDef :=
    let ts := body
    let tab := gr.table codes ts
    let p : StratGrammar := { gr, strats, labels, ts, tab }
    let g := gr.g
    strats.findSome? fun d =>
      if some d.name != ts[0]? then none else
      let heads : List (List Term × Nat) :=
        if d.dom.isEmpty then
          [([], 1)] ++ (if ts[1]? == some "(" && ts[2]? == some ")" then [([], 3)] else [])
        else if ts[1]? == some "(" then p.args d.dom.toList 2 else []
      heads.findSome? fun (as, e) =>
        if ts[e]? != some ":=" then none else
        (p.at_ (e+1) 127).findSome? fun (s, _, e) =>
          let mk (cs : Array SrcFrag) : PDef :=
            { name := d.name, dom := d.dom, args := as.toArray.map g.toP, body := s.map g.toP (fragP g)
              conds := cs.map (fragP g), label, metadata, nonexec := attrs.contains "nonexec" }
          if e == ts.size then (if cond then none else some (mk #[]))
          else if cond && ts[e]? == some "if" then (parseConds gr ts tab (e+1) ts.size).map mk else none
  let gr' := gr.withOtf ts
  match read gr <|> (if gr'.otf.isEmpty then none else read gr') with
  | some d => return d
  | none => fail s!"no parse for strategy definition\n{key} {" ".intercalate toks.toList} ."

/-- Strategy declaration: `strat a b : S T @ U`. -/
def parseStratDecl (toks : Array String) : IO (Array StratDecl) := do
  let (ts, attrs) := splitAttrs toks
  let some a := ts.findIdx? (· == "@") | fail "missing @ in strategy declaration"
  let c := match ts.findIdx? (· == ":") with | some c => if c < a then c else a | none => a
  let metadata := match attrs.findIdx? (· == "metadata") with | some j => attrs.getD (j+1) "" | none => ""
  return (ts.extract 0 c).map fun name =>
    { name, dom := sortNames (ts.extract (c+1) a), subj := (sortNameAt ts (a+1)).1, metadata }

/-- Where a statement stops making sense, for error messages. -/
def furthest (tab : Table) : Nat := (tab.getD 0 #[]).foldl (fun n it => max n it.stop) 0

def parseStmt (gr : Grammar) (key : String) (toks : Array String) : IO PStmt := do
  let mut ts := toks
  let mut label := ""
  let mut owise := false
  let mut nonexec := false
  let mut metadata := ""
  let mut marks : List String := []
  let mut print : Option (Array (String ⊕ PTerm)) := none
  if ts[0]? == some "[" && ts[2]? == some "]" && ts[3]? == some ":" then
    label := ts[1]!
    ts := ts.extract 4 ts.size
  -- trailing attributes
  if ts.back? == some "]" then
    let opens := (List.range ts.size).reverse.find? fun i => ts[i]! == "[" && closeBracket ts i == ts.size
    if let some i := opens then
      if i > 0 && stmtAttrWords.contains (ts.getD (i+1) "") then
        let as := ts.extract (i+1) (ts.size-1)
        if as.contains "owise" || as.contains "otherwise" then owise := true
        if as.contains "nonexec" then nonexec := true
        if let some j := as.findIdx? (· == "label") then label := as.getD (j+1) ""
        if as.contains "variant" then marks := marks ++ ["variant"]
        if as.contains "narrowing" then marks := marks ++ ["narrowing"]
        if let some j := as.findIdx? (· == "metadata") then metadata := as.getD (j+1) ""
        if let some j := as.findIdx? (· == "print") then
          -- the items: strings and variables
          let old : Array (String × SortId × Nat) := (gr.withOtf ts).otf.map (fun (n, s, _) => (n, s, 0))
          let grA := { gr.withOtf as with otf := old ++ (gr.withOtf as).otf }
          let tab : Table := grA.table (← codesNow) as
          let mut items := #[]
          let mut n := j + 1
          repeat
            let some t := as[n]? | break
            if let some s := stringLit? t then
              items := items.push (.inl s)
              n := n + 1
            else
              let vs := (tab.getD n #[]).filter fun it => it.t matches .var ..
              match vs.foldl (fun (b : Option Item) it => match b with | some x => if it.stop > x.stop then some it else b | none => some it) none with
              | some it =>
                items := items.push (.inr (gr.g.toP it.t))
                n := it.stop
              | none => break
          print := some items
        ts := ts.extract 0 i
  let kind : StmtKind := if key.endsWith "mb" then .mb else if key.endsWith "rl" then .rl else .eq
  let cond := key == "ceq" || key == "cq" || key == "cmb" || key == "crl"
  let codes ← codesNow
  let g := gr.g
  let sep := match kind with | .eq => "=" | .rl => "=>" | .mb => ":"
  let finish (l : Term) (r : Term) (s : SortId) (cs : Array SrcFrag) : PStmt :=
    { kind, label, owise, nonexec, metadata, marks, print
      lhs := g.toP l, rhs := if kind == .mb then default else g.toP r
      sort := if kind == .mb then g.sorts[s]!.name else ""
      conds := cs.map fun c => match c with
        | .eq a b => .eq (g.toP a) (g.toP b)
        | .assign a b => .assign (g.toP a) (g.toP b)
        | .rew a b => .rew (g.toP a) (g.toP b)
        | .sort t s => .sort (g.toP t) g.sorts[s]!.name }
  let rest (gr : Grammar) (tab : Table) (e : Nat) : Option (Array SrcFrag) :=
    if e == ts.size then (if cond then none else some #[])
    else if cond && ts[e]? == some "if" then parseConds gr ts tab (e+1) ts.size else none
  let read (gr : Grammar) (tab : Table) := (tab.getD 0 #[]).findSome? fun it =>
    if ts[it.stop]? != some sep then none
    else if kind == .mb then
      (gr.sortsAt ts (it.stop+1)).findSome? fun (s, e) =>
        if g.kindOf s == it.kind then (rest gr tab e).map (finish it.t default s ·) else none
    else (tab.getD (it.stop+1) #[]).findSome? fun jt =>
      if jt.kind == it.kind then (rest gr tab jt.stop).map (finish it.t jt.t 0 ·) else none
  let tab := gr.table codes ts
  if let some s := read gr tab then return s
  let gr' := gr.withOtf ts
  match (if gr'.otf.isEmpty then none else read gr' (gr'.table codes ts)) with
  | some s => return s
  | none =>
    -- the furthest token that some reading reaches
    let mut n := furthest tab
    let mut again := true
    while again do
      again := false
      if n < ts.size && [sep, "if", "/\\", ":=", "=", "=>", ":"].contains ts[n]! then
        let m := (tab.getD (n+1) #[]).foldl (fun n it => max n it.stop) n
        if m > n then n := m; again := true
    fail s!"no parse for statement\n{key} {" ".intercalate toks.toList} .\n(stuck at \"{ts.getD n "."}\")"

/-! ### Reading statements -/

def stmtKeys : List String :=
  ["pr", "protecting", "ex", "extending", "us", "using", "inc", "including", "gb", "generated-by",
   "sort", "sorts", "subsort", "subsorts", "op", "ops", "var", "vars", "mb", "cmb", "eq", "cq", "ceq",
   "rl", "crl", "sd", "csd", "strat", "strats", "dstrat", "msg", "msgs", "class", "subclass", "subclasses", "jbo"]

def warnAt (line : Option Nat) (msg : String) : IO Unit := do
  let l := match line with | some n => s!"line {n}: " | none => ""
  IO.eprintln s!"Warning: {l}{msg}"

/-- Split the body of a module into statements. -/
def splitStmts (ts : Array Tok) : Array RawStmt := Id.run do
  let mut r := #[]
  let mut i := 0
  while i < ts.size do
    let key := ts[i]!.s
    let mut j := i + 1
    let mut depth := 0
    let mut body := #[]
    while j < ts.size do
      let t := ts[j]!
      let s := t.s
      let ends := j + 1 ≥ ts.size || stmtKeys.contains ts[j+1]!.s
      if depth == 0 && s == "." && ends then break
      if depth == 0 && s.length > 1 && s.endsWith "." && ends && t.eol then
        body := body.push { t with s := s.dropRight 1 }
        break
      if s == "(" || s == "[" || s == "{" then depth := depth + 1
      if (s == ")" || s == "]" || s == "}") && depth > 0 then depth := depth - 1
      body := body.push t
      j := j + 1
    r := r.push { key, toks := body }
    i := j + 1
  return r

/-! ### Flattening -/

mutual

partial def getMod (n : String) : IO Mod := do
  let d ← db.get
  match d.mods.get? n with
  | some m => return m
  | none => match d.pending.get? n with
    | some (ts, auto) =>
      if ["META-MODULE", "META-VIEW", "META-LEVEL", "LOOP-MODE"].contains n then
        fail s!"module {n} needs the metalevel, which is not part of this version"
      db.modify fun d => { d with pending := d.pending.erase n }
      declare ts auto
      match (← db.get).mods.get? n with
      | some m => return m
      | none => fail s!"no module {n}"
    | none => fail s!"no module {n}"

partial def getView (n : String) : IO View := do
  let d ← db.get
  match d.views.get? n with
  | some v => return v
  | none => match d.pendingViews.get? n with
    | some ts =>
      db.modify fun d => { d with pendingViews := d.pendingViews.erase n }
      declareView ts
      match (← db.get).views.get? n with
      | some v => return v
      | none => fail s!"no view {n}"
    | none => fail s!"no view {n}"

/-- Names of the modules that `m` imports, in order. -/
partial def importsOf (m : Mod) : IO (Array String) := do
  let mut r := #[]
  for (x, t) in m.params ++ m.bound do r := r.push (← evalMod (.par x t))
  for (_, e) in m.imports do r := r.push (← evalMod e)
  return r

/-- A module's imports in postorder, without the module itself. -/
partial def closure (m : Mod) : IO (Array Mod) := do
  let seen ← IO.mkRef (({} : Std.HashSet String), (#[] : Array Mod))
  for n in ← importsOf m do visit seen n
  return (← seen.get).2
where
  visit (st : IO.Ref (Std.HashSet String × Array Mod)) (n : String) : IO Unit := do
    if (← st.get).1.contains n then return
    st.modify fun (s, a) => (s.insert n, a)
    let m ← getMod n
    for i in ← importsOf m do visit st i
    st.modify fun (s, a) => (s, a.push m)

partial def buildSig (mods : Array Mod) : IO Sig := do
  let mut names := #[]
  let mut seen : Std.HashSet String := {}
  let mut subs := #[]
  let mut ops := #[]
  for m in mods do
    for s in m.sorts do
      if !seen.contains s then
        seen := seen.insert s
        names := names.push s
    subs := subs ++ m.subsorts
    ops := ops ++ m.ops
  let g ← liftE (buildSorts names subs)
  let g ← liftE (buildOps g ops)
  -- identity elements need the finished operators
  let codes ← codesNow
  let mut g := g
  for o in ops do
    if let some e := o.attrs.idTerm then
      let i ← liftE (g.findOp o.name o.dom o.rng)
      if (g.op i).idTerm.isNone then
        let t ← liftE (g.toTerm codes e)
        g := { g with ops := g.ops.modify i fun x => { x with idTerm := some ((g.normalize (fun _ => 0) t).withNF) } }
  return g

partial def flatten (n : String) : IO Flat := do
  match (← db.get).flats.get? n with
  | some f => return f
  | none =>
    let m ← getMod n
    let mods := (← closure m).push m
    let sig ← buildSig mods
    let f ← mkFlat mods sig
    db.modify fun d => { d with flats := d.flats.insert n f }
    return f

partial def mkFlat (mods : Array Mod) (sig : Sig) : IO Flat := do
  let mut vars : Std.HashMap String SortId := {}
  for (x, s) in mods.back!.vars do
    vars := vars.insert x (← liftE (sig.sort! s))
  let kinds (d : StratDecl) := (d.name, d.dom.map fun s => (sig.sort? s).map sig.kindOf)
  let strats := mods.foldl (init := #[]) fun a m => m.strats.foldl (init := a) fun a d =>
    if a.any fun e => kinds e == kinds d then a else a.push d
  let labels := mods.foldl (init := ({} : Std.HashSet String)) fun h m => m.stmts.foldl (init := h) fun h s =>
    if s.kind == .rl && s.label != "" then h.insert s.label else h
  return { mods, sig, gram := Grammar.make sig vars, strats, labels }

-- Module expressions

/-- Store a derived module and return its name. -/
partial def store (m : Mod) : IO String := do
  db.modify fun d => { d with mods := d.mods.insert m.name m, derived := d.derived.push m.name }
  return m.name

partial def evalMod (e : ModExpr) : IO String := do
  match e with
  | .name n =>
    let _ ← getMod n
    return n
  | .sum es =>
    let ns ← es.mapM evalMod
    let name := " + ".intercalate ns.toList
    if (← db.get).mods.contains name then return name
    let ms ← ns.mapM getMod
    let bound := ms.foldl (fun b m => mergeParams b (m.params ++ m.bound)) #[]
    -- the most general kind among the parts; one theory makes a theory
    let pre := if ms.any (fun m => m.key.startsWith "s") then "s"
      else if ms.all fun m => m.key == "fmod" || m.key == "fth" then "f" else ""
    let key := pre ++ if ms.any Mod.isTheory then "th" else "mod"
    store { name, key, bound, imports := ns.map fun n => ("including", .name n) }
  | .par x t =>
    let tn ← evalMod t
    let name := s!"{x} :: {tn}"
    if (← db.get).mods.contains name then return name
    let m ← getMod tn
    if !m.isTheory then return tn
    let f ← paramCopy x tn
    let imports ← m.imports.mapM fun (md, i) => do
      let j ← getMod (← evalMod i)
      return (md, if j.isTheory then ModExpr.par x i else i)
    store { f.mod m with name, imports }
  | .ren b r =>
    let bn ← evalMod b
    let r ← resolveTypes bn r
    match ← restrict bn r with
    | none => return bn
    | some r => renamed bn r
  | .inst b args =>
    let bn ← evalMod b
    let m ← getMod bn
    let name := (ModExpr.inst (match b with | .ren .. | .sum .. => .name s!"({bn})" | _ => .name bn) args).str.replace ", " ","
    if (← db.get).mods.contains name then return name
    if m.params.size != args.size then fail s!"module {bn} takes {m.params.size} parameters"
    let (f, σ, params, bound, targets) ← paramMorph m.params args
    let fm := f.mod m
    let imports := targets.map (fun t => ("including", t)) ++ m.imports.map fun (md, i) => (md, substMod f σ i)
    store { fm with name, params, bound := mergeParams bound m.bound, imports, nAuto := 0 }

partial def mergeParams (a b : Array (String × ModExpr)) : Array (String × ModExpr) :=
  b.foldl (fun a p => if a.any (·.1 == p.1) then a else a.push p) a

/-- Sorts and operators that belong to a theory (and not to modules that it
    imports). -/
partial def theoryParts (tn : String) : IO (Array String × Array OpDecl) := do
  let f ← flatten tn
  let ms := f.mods.filter Mod.isTheory
  return (ms.foldl (fun a m => a ++ m.sorts) #[], ms.foldl (fun a m => a ++ m.ops) #[])

/-- Map from a theory to its copy for the parameter `x`. -/
partial def paramCopy (x tn : String) : IO Morph := do
  let (sorts, ops) ← theoryParts tn
  let set : Std.HashSet String := sorts.foldl (·.insert ·) {}
  return { sort := fun s => if set.contains s then s!"{x}${s}" else s
           ops := ops.filterMap fun o => if o.attrs.pconst && o.attrs.poly.isNone && o.dom.isEmpty then
             some { name := o.name, to := s!"{x}${o.name}" } else none }

/-- Sorts of the kind of each argument and of the result. -/
partial def typeSet (g : Sig) (dom : Array String) (rng : String) : TypeSet :=
  (dom.push rng).map fun s => match g.sort? s with
    | some i => ((g.sortsOfKind (g.kindOf i)).toList.drop 1).toArray.map fun j => g.sorts[j]!.name
    | none => #[s]

/-- Everything that follows from binding parameters to arguments: the map on
    names, the substitution for import expressions, the remaining
    parameters, the parameters of the context that are used, and the target
    modules to import. -/
partial def paramMorph (ps : Array (String × ModExpr)) (args : Array ViewExpr) :
    IO (Morph × ParamArgs × Array (String × ModExpr) × Array (String × ModExpr) × Array ModExpr) := do
  let mut sortMap : Std.HashMap String String := {}
  let mut subs : Array ParamSub := #[]
  let mut ops : Array OpMap := #[]
  let mut strats : Array StratMap := #[]
  let mut σ := #[]
  let mut params := #[]
  let mut bound := #[]
  let mut targets := #[]
  for i in [0:ps.size] do
    let (x, t) := ps[i]!
    let tn ← evalMod t
    let (sorts, tops) ← theoryParts tn
    let g := (← flatten tn).sig
    let copy ← paramCopy x tn
    match args[i]! with
    | .param y =>
      for s in sorts do sortMap := sortMap.insert s!"{x}${s}" s!"{y}${s}"
      for o in copy.ops do ops := ops.push { name := o.to, to := s!"{y}${o.name}" }
      subs := subs.push { name := x, arg := y }
      bound := mergeParams bound #[(y, t)]
      σ := σ.push (x, .param y, false)
    | v =>
      let w ← evalView v
      let target ← getMod (← evalMod w.target)
      let toTheory := target.isTheory
      let tsorts ← if toTheory then (·.1) <$> theoryParts target.name else pure #[]
      let tcopy ← if toTheory then paramCopy x target.name else pure {}
      for s in sorts do
        let s' := match w.sorts.find? (·.1 == s) with | some (_, b) => b | none => s
        sortMap := sortMap.insert s!"{x}${s}" (if tsorts.contains s' then s!"{x}${s'}" else s')
      strats := strats ++ w.strats
      let vm : Morph := { ops := w.ops }
      for o in tops do
        let ty := if o.attrs.poly.isSome then none else
          some ((typeSet g o.dom o.rng).map fun ss => ss.map copy.sort)
        let name := match copy.ops.find? (·.name == o.name) with
          | some c => if o.dom.isEmpty && o.attrs.pconst then c.to else o.name
          | none => o.name
        let fix (n : String) := match tcopy.ops.find? (·.name == n) with | some c => c.to | none => n
        match vm.find o.name o.dom o.rng with
        | some m => ops := ops.push { m with name, type := ty, to := fix m.to, term := m.term.map fun (vs, u) => (vs, tcopy.term u) }
        | none => if name != o.name || fix o.name != o.name then ops := ops.push { name, type := ty, to := fix o.name }
      subs := subs.push { name := x, arg := v.str, stays := toTheory }
      if toTheory then params := params.push (x, w.target)
      else targets := targets.push w.target
      bound := mergeParams bound w.params
      σ := σ.push (x, v, toTheory)
  let sm := sortMap
  let ss := subs
  let f : Morph := { sort := fun s => match sm.get? s with | some t => t | none => substName ss s, ops, strats }
  return (f, σ, params, bound, targets)

/-- A view, possibly instantiated.  The `params` of an instantiated view are
    the parameters of the context that it mentions. -/
partial def evalView (v : ViewExpr) : IO View := do
  match v with
  | .param s => fail s!"parameter {s} used as a view"
  | .view n =>
    let w ← getView n
    return w
  | .inst b args =>
    let name := v.str
    if let some w := (← db.get).views.get? name then return w
    let w ← evalView b
    -- a view from a theory to a theory leaves its parameter to be bound
    if w.params.isEmpty && args.all (fun a => a matches .param _) then return { w with name }
    let (f, σ, params, bound, _) ← paramMorph w.params args
    let extra := (← theoryParts (← evalMod w.source)).1.filterMap fun s =>
      if w.sorts.any (·.1 == s) || f.sort s == s then none else some (s, f.sort s)
    -- operators can go to operators of a parameter, which are mapped again
    let through (m : OpMap) : OpMap :=
      match f.ops.find? fun n => n.name == m.to && (match m.type, n.type with | some a, some b => a.size == b.size | _, _ => true) with
      | some n => { m with to := n.to, term := n.term }
      | none => { m with to := f.constName m.to }
    let g := (← flatten (← evalMod w.source)).sig
    let vm : Morph := { ops := w.ops }
    let implicit := (← theoryParts (← evalMod w.source)).2.filterMap fun o =>
      if (vm.find o.name o.dom o.rng).isSome then none else
      let m : OpMap := { name := o.name, to := o.name, type := if o.attrs.poly.isSome then none else some (typeSet g o.dom o.rng) }
      let m' := through m
      if m'.to == m.to && m'.term.isNone then none else some m'
    let r : View := { w with
      name, params := mergeParams params bound, target := substMod f σ w.target
      sorts := w.sorts.map (fun (a, b) => (a, f.sort b)) ++ extra
      ops := (w.ops.map fun m => match m.term with
          | some (vs, u) => { m with term := some (vs, f.term u) }
          | none => through m) ++ implicit
      strats := w.strats.map (fun m => match m.expr with
        | some (vs, e) => { m with expr := some (vs, f.strat e) }
        | none => match f.strats.find? (·.name == m.to) with
          | some n => { m with to := n.to, expr := n.expr }
          | none => m) }
    db.modify fun d => { d with views := d.views.insert name r, derivedViews := d.derivedViews.push name }
    return r

/-- Find out which operators the typed mappings of a renaming are about. -/
partial def resolveTypes (bn : String) (r : Renaming) : IO Renaming := do
  if r.ops.all fun m => m.typeSrc.isNone || m.type.isSome then return r
  let g := (← flatten bn).sig
  return { r with ops := r.ops.map fun m => match m.type, m.typeSrc with
    | none, some (d, rng) =>
      let kindName (s : String) := match g.sort? s with | some i => g.sortName (g.kindOf i) | none => s
      { m with type := some (typeSet g d rng), typeSrc := some (d.map kindName, kindName rng) }
    | _, _ => m }

/-- The part of a renaming that matters for a module. -/
partial def restrict (bn : String) (r : Renaming) : IO (Option Renaming) := do
  let m ← getMod bn
  let ms := (← closure m).push m
  let sorts := r.sorts.filter fun (a, b) => a != b && ms.any fun m => m.sorts.contains a
  let ops := r.ops.filter fun o => ms.any fun m => m.ops.any fun d => (({ ops := #[o] } : Morph).find d.name d.dom d.rng).isSome
  let labels := r.labels.filter fun (a, _) => ms.any fun m => m.stmts.any (·.label == a)
  let strats := r.strats.filter fun s => ms.any fun m => m.strats.any fun d => (({ strats := #[s] } : Morph).findStrat d.name d.dom).isSome
  if sorts.isEmpty && ops.isEmpty && labels.isEmpty && strats.isEmpty then return none
  return some { sorts, ops, labels, strats }

partial def renamed (bn : String) (r : Renaming) : IO String := do
  let name := (ModExpr.ren (.name (if (bn.splitOn " + ").length > 1 && !bn.contains '*' then s!"({bn})" else bn)) r).str
  if (← db.get).mods.contains name then return name
  let m ← getMod bn
  let map : Std.HashMap String String := r.sorts.foldl (fun h (a, b) => h.insert a b) {}
  let f : Morph := { sort := fun s => map.getD s s, ops := r.ops, labels := r.labels, strats := r.strats }
  store { f.mod m with name, nAuto := 0, imports := m.imports.map fun (md, i) => (md, .ren i r) }

-- Reading modules

/-- Process the tokens of a module. -/
partial def declare (toks : Array Tok) (auto : Array (String × String)) : IO Unit := do
  let key := toks[0]!.s
  let is := (toks.findIdx? (·.s == "is")).getD 2
  let head := strs (toks.extract 1 is)
  let name := head[0]!
  let (params, _) ← parseParams head 1
  let pnames := params.map (·.1)
  let raws := splitStmts (toks.extract (is+1) (toks.size-1))
  let mut m : Mod := { name, key, params }
  if !m.isTheory then
    m := { m with imports := auto.map fun (md, n) => (md, .name n), nAuto := auto.size }
  let mut warned := false
  -- declarations
  let mut lastAttrs : Std.HashMap String Attrs := {}
  for r in raws do
    let ts := strs r.toks
    try
      match r.key with
      | "pr" | "protecting" | "ex" | "extending" | "inc" | "including" | "us" | "using" | "gb" | "generated-by" =>
        let (e, _) ← parseModExpr pnames ts 0
        let e ← resolveExpr e
        let _ ← evalMod e
        let mode := match r.key with
          | "pr" | "protecting" => "protecting" | "ex" | "extending" => "extending"
          | "gb" | "generated-by" => "generated-by" | _ => "including"
        m := { m with imports := m.imports.push (mode, e) }
      | "sort" | "sorts" => m := { m with sorts := (sortNames ts).foldl (fun a s => if a.contains s then a else a.push s) m.sorts }
      | "subsort" | "subsorts" =>
        let groups := (splitAtTok ts "<").map sortNames
        for i in [1:groups.size] do
          for a in groups[i-1]! do
            for b in groups[i]! do
              m := { m with subsorts := m.subsorts.push (a, b) }
      | "op" | "ops" | "msg" | "msgs" =>
        for d in ← parseOpDecl (r.key == "ops" || r.key == "msgs") ts do
          let d := if d.attrs.ditto then
              match lastAttrs.get? d.name with
              | some a => { d with attrs := { a with ctor := d.attrs.ctor || a.ctor && false, ditto := false } }
              | none => d
            else d
          let d := if r.key.startsWith "msg" then { d with attrs := { d.attrs with ctor := true } } else d
          lastAttrs := lastAttrs.insert d.name d.attrs
          m := { m with ops := m.ops.push d }
      | "strat" | "strats" | "dstrat" => m := { m with strats := m.strats ++ (← parseStratDecl ts) }
      | "var" | "vars" =>
        if let some c := ts.findIdx? (· == ":") then
          let s := (sortNameAt ts (c+1)).1
          for x in ts.extract 0 c do m := { m with vars := m.vars.push (x, s) }
      | _ => pure ()
    catch e =>
      warned := true
      warnAt (r.toks[0]?.map (·.line)) (toString e)
  -- signature, first without identity elements
  let below ← closure m
  let mut sig ← buildSig (below.push m)
  let mut fl ← mkFlat (below.push m) sig
  if m.ops.any fun o => !o.attrs.idToks.isEmpty then
    let codes ← codesNow
    let mut ops := #[]
    for o in m.ops do
      if o.attrs.idToks.isEmpty || o.attrs.idTerm.isSome then ops := ops.push o else
      let ts := o.attrs.idToks
      let tab := fl.gram.table codes ts
      let k := (sig.sort? (if o.attrs.leftId then o.dom[0]! else o.dom[1]!)).map sig.kindOf
      match (tab.getD 0 #[]).find? fun it => it.stop == ts.size && some it.kind == k with
      | some it => ops := ops.push { o with attrs := { o.attrs with idTerm := some (sig.toP it.t) } }
      | none =>
        warnAt (some toks[0]!.line) s!"bad identity element for operator {o.name}"
        ops := ops.push o
    m := { m with ops }
    sig ← buildSig (below.push m)
    fl ← mkFlat (below.push m) sig
  -- statements
  for r in raws do
    match r.key with
    | "eq" | "ceq" | "cq" | "rl" | "crl" | "mb" | "cmb" =>
      try
        if r.key.endsWith "rl" && key.startsWith "f" then fail "rules are not allowed in functional modules"
        let s ← parseStmt fl.gram r.key (strs r.toks)
        m := { m with stmts := m.stmts.push s }
      catch e =>
        warned := true
        warnAt (r.toks[0]?.map (·.line)) (toString e)
    | _ => pure ()
  fl ← mkFlat (below.push m) sig
  for r in raws do
    if r.key == "sd" || r.key == "csd" then
      try
        let d ← parseDef fl.gram fl.strats fl.labels r.key (strs r.toks)
        m := { m with defs := m.defs.push d }
      catch e =>
        warned := true
        warnAt (r.toks[0]?.map (·.line)) (toString e)
  fl := { fl with mods := below.push m }
  db.modify fun d => { d with mods := d.mods.insert name m, flats := d.flats.insert name fl }

/-- Replace the types in renamings by sets of sorts, once and for all. -/
partial def resolveExpr (e : ModExpr) : IO ModExpr := do
  match e with
  | .ren b r =>
    let b ← resolveExpr b
    return .ren b (← resolveTypes (← evalMod b) r)
  | .inst b as => return .inst (← resolveExpr b) as
  | .sum es => return .sum (← es.mapM resolveExpr)
  | e => return e

/-- Process the tokens of a view. -/
partial def declareView (toks : Array Tok) : IO Unit := do
  let is := (toks.findIdx? (·.s == "is")).getD 2
  let head := strs (toks.extract 1 is)
  let name := head[0]!
  let (params, p) ← parseParams head 1
  let pnames := params.map (·.1)
  let (source, p) ← parseModExpr #[] head (p+1)
  let (target, _) ← parseModExpr pnames head (p+1)
  let target ← resolveExpr target
  let source ← resolveExpr source
  let sn ← evalMod source
  let tn ← evalMod target
  let sf ← flatten sn
  -- terms in the target may use the view's parameters
  let tm ← getMod tn
  let tf ← flatten tn
  let _ := tm
  let mut v : View := { name, params, source, target }
  let mut vars : Array (String × String) := #[]
  for r in splitStmts (toks.extract (is+1) (toks.size-1)) do
    let ts := strs r.toks
    match r.key with
    | "sort" | "class" =>
      if let some i := ts.findIdx? (· == "to") then
        v := { v with sorts := v.sorts.push ((sortNameAt ts 0).1, (sortNameAt ts (i+1)).1) }
    | "var" | "vars" =>
      if let some c := ts.findIdx? (· == ":") then
        let s := (sortNameAt ts (c+1)).1
        for x in ts.extract 0 c do vars := vars.push (x, s)
    | "strat" =>
      let some i := (List.range ts.size).reverse.find? fun i => ts[i]! == "to" | fail "missing `to` in view"
      if ts[i+1]? == some "expr" then
        let mapSort (s : String) := match v.sorts.find? (·.1 == bareSort s) with
          | some (_, b) => if s.startsWith "[" then "[" ++ b ++ "]" else b
          | none => s
        let mut tv : Std.HashMap String SortId := {}
        for (x, s) in vars do tv := tv.insert x (← liftE (tf.sig.sort! (mapSort s)))
        let et := ts.extract (i+2) ts.size
        let gr := (Grammar.make tf.sig tv).withOtf et
        let p : StratGrammar := { gr, strats := tf.strats, labels := tf.labels, ts := et, tab := gr.table (← codesNow) et }
        let some (e, _, _) := (p.at_ 0 127).find? fun (_, _, e) => e == et.size | fail s!"bad strategy expression in view {name}"
        let xs := if ts[1]? == some "(" then ((splitAtTok (ts.extract 2 (i-1)) ",").map fun a => ((a.getD 0 "").splitOn ":").headD "") else #[]
        v := { v with strats := v.strats.push { name := ts[0]!, expr := some (xs, e.map tf.sig.toP (fragP tf.sig)) } }
      else
        let r ← parseRenItem (#["strat"] ++ ts) {}
        v := { v with strats := v.strats ++ r.strats }
    | "op" | "msg" =>
      let some i := (List.range ts.size).reverse.find? fun i => ts[i]! == "to" | fail "missing `to` in view"
      let codes ← codesNow
      if ts[i+1]? == some "term" then
        -- op pattern over variables to a term
        let mut sv : Std.HashMap String SortId := {}
        let mut tv : Std.HashMap String SortId := {}
        let mapSort (s : String) := match v.sorts.find? (·.1 == bareSort s) with
          | some (_, b) => if s.startsWith "[" then "[" ++ b ++ "]" else b
          | none => s
        for (x, s) in vars do
          sv := sv.insert x (← liftE (sf.sig.sort! s))
          tv := tv.insert x (← liftE (tf.sig.sort! (mapSort s)))
        let lt := ts.extract 0 i
        let rt := ts.extract (i+2) ts.size
        let some l := termAt ((Grammar.make sf.sig sv).table codes lt) 0 lt.size | fail s!"bad operator pattern in view {name}"
        let rtab := (Grammar.make tf.sig tv).table codes rt
        match sf.sig.toP l.t with
        | .op n d r as =>
          let want := (tf.sig.sort? (mapSort r)).map tf.sig.kindOf
          let some u := (rtab.getD 0 #[]).find? fun it => it.stop == rt.size && (want.isNone || want == some it.kind)
            | fail s!"bad term in view {name}"
          let xs := as.map fun a => match a with | .var x _ => x | .iter _ _ _ _ (.var x _) => x | _ => "?"
          v := { v with ops := v.ops.push { name := n, type := some (typeSet sf.sig d r), term := some (xs, tf.sig.toP u.t) } }
        | .iter n d r _ (.var x _) =>
          let some u := termAt rtab 0 rt.size | fail s!"bad term in view {name}"
          v := { v with ops := v.ops.push { name := n, type := some (typeSet sf.sig d r), term := some (#[x], tf.sig.toP u.t) } }
        | _ => fail s!"bad operator pattern in view {name}"
      else
        let r ← parseRenItem (#["op"] ++ ts) {}
        let m := r.ops[0]!
        let m := match m.typeSrc with
          | some (d, rng) => { m with type := some (typeSet sf.sig d rng) }
          | none => m
        v := { v with ops := v.ops.push m }
    | _ => pure ()
  db.modify fun d => { d with views := d.views.insert name v }

end

/-- Forget everything that was derived from other modules. -/
def dropDerived : IO Unit :=
  db.modify fun d => { d with
    mods := d.derived.foldl (·.erase ·) d.mods, derived := #[]
    views := d.derivedViews.foldl (·.erase ·) d.views, derivedViews := #[]
    flats := {} }

end Maude

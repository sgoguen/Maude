/-
  Printing terms the way the C++ version does, including the breaking of
  long lines.
-/
import Maude.Module
import Maude.Engine

namespace Maude

/-! ### Breaking long lines -/

/-- Copy of `AutoWrapBuffer`: lines are broken before a space or after one
    of `,([{`, if the next piece does not fit. -/
structure Wrap where
  out : String := ""
  col : Nat := 0
  /-- text since the last place where a break is allowed -/
  pend : Option String := none
  inString : Bool := false
  backslash : Bool := false
  backquote : Bool := false

namespace Wrap

def width : Nat := 80

@[inline] def char (w : Wrap) (c : Char) : Wrap :=
  match w.pend with
  | none => { w with out := w.out.push c }
  | some p =>
    let p := p.push c
    if p.length > width - 5 then { w with out := w.out ++ p, pend := none } else { w with pend := some p }

@[inline] def decide (w : Wrap) : Wrap :=
  match w.pend with
  | none => w
  | some p =>
    if w.col > width - 1 then
      let q := if p.startsWith " " then p.drop 1 else p
      { w with out := w.out ++ "\n    " ++ q, col := 4 + q.length, pend := none }
    else { w with out := w.out ++ p, pend := none }

@[inline] def legal (w : Wrap) : Wrap := { w with pend := some "", col := w.col % width }

def step (w : Wrap) (c : Char) : Wrap :=
  let n := c.toNat
  let w := if n < 32 || n ≥ 127 then { w with inString := false } else w
  let w := match c with
    | '"' =>
      let w := if w.backslash then w else { w with inString := !w.inString }
      { w.char c with col := w.col + 1 }
    | '\n' => let w := w.decide; { w with out := w.out.push c, col := 0 }
    | '\t' => let w := w.decide.legal; { w.char c with col := (w.col / 8 + 1) * 8 }
    | ' ' =>
      let w := if w.inString then w else w.decide.legal
      { w.char c with col := w.col + 1 }
    | ',' | '(' | '[' | '{' =>
      let w' := { w.char c with col := w.col + 1 }
      if w.inString || w.backquote then w' else w'.decide.legal
    | _ => { w.char c with col := w.col + 1 }
  { w with backquote := c == '`', backslash := w.inString && !w.backslash && c == '\\' }

def text (s : String) : String :=
  let w := s.foldl step {}
  w.out ++ w.pend.getD ""

end Wrap

/-- Characters 0-255 back to bytes. -/
def toBytes (s : String) : ByteArray :=
  s.foldl (fun b c => b.push c.toNat.toUInt8) (ByteArray.emptyWithCapacity s.length)

def fromBytes (b : ByteArray) : String :=
  b.foldl (fun s c => s.push (Char.ofNat c.toNat)) ""

/-- Whether `say` breaks long lines. -/
initialize wrapLines : IO.Ref Bool ← IO.mkRef true

/-- Print text to standard output, with long lines broken. -/
def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.write (toBytes (if ← wrapLines.get then Wrap.text s else s))

/-! ### Terms -/

structure PrintOpts where
  mixfix : Bool := true
  parens : Bool := false
  flat : Bool := true
  aliases : Bool := true
  format : Bool := true
  number : Bool := true
  rat : Bool := true
  disambig : Bool := false
  deriving Inhabited

def quoteStr (s : String) : String :=
  let octal (n : Nat) : String := s!"\\{n / 64}{n / 8 % 8}{n % 8}"
  let cs := s.toList
  let rec go : List Char → String → String
    | [], acc => acc
    | c :: cs, acc =>
      let n := c.toNat
      let acc := match c with
        | '"' => acc ++ "\\\"" | '\\' => acc ++ "\\\\" | '\n' => acc ++ "\\n" | '\t' => acc ++ "\\t"
        | '\r' => acc ++ "\\r"
        | _ =>
          if n ≥ 127 then acc ++ octal n
          else if n == 7 then acc ++ "\\a" else if n == 8 then acc ++ "\\b" else if n == 12 then acc ++ "\\f" else if n == 11 then acc ++ "\\v"
          else if n < 32 then acc ++ octal n
          else acc.push c
      go cs acc
  "\"" ++ go cs "" ++ "\""

structure PrintSt where
  out : String := ""
  indent : Nat := 0

abbrev PrintM := StateM PrintSt

def put (s : String) : PrintM Unit := modify fun p => { p with out := p.out ++ s }

/-- Carry out a `format` word; tells whether it printed white space. -/
def fancySpace (w : String) : PrintM Bool := do
  let mut space := false
  for c in w.toList do
    match c with
    | '+' => modify fun p => { p with indent := p.indent + 1 }
    | '-' => modify fun p => { p with indent := p.indent - 1 }
    | 'n' => put "\n"; space := true
    | 't' => put "\t"; space := true
    | 's' => put " "; space := true
    | 'i' =>
      let n := (← get).indent
      if n > 0 then put (String.mk (List.replicate n ' ')); space := true
    | _ => pure ()
  return space

structure Printer where
  g : Sig
  opts : PrintOpts := {}
  vars : Std.HashMap String SortId := {}
  /-- rule labels; a strategy with such a name is printed with `()` -/
  labels : Std.HashSet String := {}

def unboundedPrec : Nat := 1000000

namespace Printer

def isBracket (t : String) : Bool := t == "(" || t == ")" || t == "[" || t == "]" || t == "{" || t == "}"

/-- Tokens from piece `pos` up to the next hole or the end. -/
partial def tokens (p : Printer) (o : OpInfo) (pos : Nat) (noSpace : Bool) : PrintM (Nat × Bool) := do
  let hasFormat := p.opts.format && !o.format.isEmpty
  match o.pieces[pos]? with
  | some (.tok t) =>
    let special := isBracket t
    let done ← if hasFormat then fancySpace (o.format.getD pos "d") else pure false
    if !(done || special || noSpace || t == ",") then put " "
    put t
    p.tokens o (pos+1) (special || (hasFormat && t == ","))
  | _ => return (pos, noSpace)

def prefixName (p : Printer) (o : OpInfo) (n : String) : PrintM Unit := do
  if p.opts.format && o.format.size == 2 then
    let _ ← fancySpace o.format[0]!
    put n
    let _ ← fancySpace o.format[1]!
  else put n

/-- Sort for `(t).S`: the largest one that the operator can give. -/
def disambiguator (p : Printer) (o : OpInfo) : SortId :=
  o.decls.foldl (init := none) (fun (b : Option Nat) d =>
    if p.g.isKind d.rng then b else match b with | none => some d.rng | some x => some (min x d.rng)) |>.getD (o.rngKind + 1)

/-- Is the operator's name also the name of some built-in constant? -/
def pseudo (p : Printer) (o : OpInfo) : Bool :=
  if o.arity != 0 then false else
  let n := o.name
  let c := if n == "" then ' ' else n.toList.head!
  if n == "0" then p.g.succOp.isSome && (p.g.opsByName.getD "0" #[]).size > 1
  else if c.isDigit || c == '-' then
    let b := if c == '-' then n.drop 1 else n
    if b.length > 0 && b.all Char.isDigit then (if c == '-' then p.g.minusOp.isSome else p.g.succOp.isSome)
    else p.g.fltOp.isSome && looksLikeFloat n
  else if c == '"' then p.g.strOp.isSome
  else if c == '\'' then p.g.qidOp.isSome && n.length > 1
  else false

mutual

partial def term (p : Printer) (t : Term) (req : Nat) (lc : Nat) (lk : Option SortId) (rc : Nat) (rk : Option SortId)
    (rangeKnown : Bool) : PrintM Unit := do
  let g := p.g
  let sortOf (o : OpInfo) : String :=
    let s := t.sort
    g.sortName (if !t.isNF || g.isKind s then p.disambiguator o else s)
  let wrap (need : Bool) (o : OpInfo) (body : PrintM Unit) : PrintM Unit := do
    if need then
      put "("; body; put s!").{sortOf o}"
    else body
  match t with
  | .var _ n s _ => put (if p.opts.aliases && p.vars.get? n == some s then n else s!"{n}:{g.sortName s}")
  | .str o s _ => wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD (quoteStr s) #[]).isEmpty)) (g.op o) (put (quoteStr s))
  | .qid o _ s _ => wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD ("'" ++ s) #[]).isEmpty)) (g.op o) (put ("'" ++ s))
  | .flt o f _ => wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD (floatToString f) #[]).isEmpty)) (g.op o) (put (floatToString f))
  | .iter o n a _ _ _ =>
    let info := g.op o
    match (if p.opts.number then g.natOf? t else none) with
    | some n =>
      wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD (toString n) #[]).isEmpty)) info (put (toString n))
    | none =>
      if n == 1 then p.app info #[a] req lc lk rc rk rangeKnown t else
      let others := (g.opsByName.getD info.name #[]).filter fun q => q != o && (g.op q).iter
      let dom := others.any fun q => (g.op q).domKind == info.domKind
      let rng := others.any fun q => (g.op q).rngKind == info.rngKind
      let need := !rangeKnown && dom
      let argKnown := others.isEmpty || !(rng || (!rangeKnown && !need))
      wrap need info do
        p.prefixName info s!"{info.name}^{n}"
        put "("
        p.term a prefixPrec unboundedPrec none unboundedPrec none argKnown
        put ")"
  | .app o as _ _ _ =>
    let info := g.op o
    if some o == g.minusOp && p.opts.number then
      if let some n := g.intOf? t then
        return ← wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD (toString n) #[]).isEmpty)) info (put (toString n))
    if some o == g.divOp && p.opts.rat then
      if let some (n, d) := g.ratOf? t then
        return ← wrap (p.opts.disambig || (!rangeKnown && !(g.opsByName.getD s!"{n}/{d}" #[]).isEmpty)) info (put s!"{n}/{d}")
    p.app info as req lc lk rc rk rangeKnown t

partial def app (p : Printer) (info : OpInfo) (as : Array Term) (req lc : Nat) (lk : Option SortId) (rc : Nat)
    (rk : Option SortId) (rangeKnown : Bool) (t : Term) : PrintM Unit := do
  let g := p.g
  let need := (!rangeKnown && (info.domOverloaded || p.pseudo info)) || (info.arity == 0 && p.opts.disambig)
  let argKnown := info.arity == 0 || !info.adHoc || (!info.rngOverloaded && (rangeKnown || need))
  if need then put "("
  if (p.opts.mixfix || (info.special matches .sortTest _)) && !info.pieces.isEmpty then
    let left := info.pieces[0]! == .hole
    let right := info.pieces[info.pieces.size-1]! == .hole
    let n := info.arity
    let paren := !need && (p.opts.parens || req < info.prec
      || (left && lc ≤ info.gather[0]! && lk == some info.domKind[0]!)
      || (right && rc ≤ info.gather[n-1]! && rk == some info.domKind[n-1]!))
    let assocParen := info.assoc && (p.opts.parens || info.gather[1]! < info.prec
      || (left && right && info.prec ≤ info.gather[0]!))
    if paren then put "("
    let hasFormat := p.opts.format && !info.format.isEmpty
    -- white space before an argument
    let space (pos : Nat) (noSpace : Bool) : PrintM Unit := do
      let done ← if hasFormat then fancySpace (info.format.getD pos "d") else pure false
      if !(done || noSpace) then put " "
    let mut pos := 0
    let mut tails := 1
    let mut arg := 0
    for i in [0:as.size] do
      let more := i + 1 < as.size
      let (q, ns) ← p.tokens info pos (pos == 0)
      space q ns
      pos := q + 1
      if arg == n - 1 && more then
        tails := tails + 1
        arg := 0
        if assocParen then put "("
        let (q, ns) ← p.tokens info 0 true
        space q ns
        pos := q + 1
      let mut l := unboundedPrec
      let mut lK := none
      let mut r := unboundedPrec
      let mut rK := none
      if arg == 0 && left then
        r := info.prec
        rK := some info.domKind[0]!
        if !paren && !need then l := lc; lK := lk
      else if !more && right then
        l := info.prec
        lK := some info.domKind[n-1]!
        if !paren && !need then r := rc; rK := rk
      p.term as[i]! info.gather[arg]! l lK r rK argKnown
      arg := arg + 1
    for i in [0:tails] do
      let (q, _) ← p.tokens info pos (pos == 0)
      if hasFormat then let _ ← fancySpace (info.format.getD q "d")
      if i + 1 < tails && assocParen then put ")"
    if paren then put ")"
  else
    p.prefixName info info.name
    if !as.isEmpty then
      put "("
      let mut tails := 1
      for i in [0:as.size] do
        if i > 0 then put ", "
        if i + 1 < as.size && i + 1 ≥ info.arity && !p.opts.flat then
          tails := tails + 1
          p.prefixName info info.name
          put "("
        p.term as[i]! prefixPrec unboundedPrec none unboundedPrec none argKnown
      put (String.mk (List.replicate tails ')'))
  if need then
    let s := t.sort
    put s!").{g.sortName (if !t.isNF || g.isKind s then p.disambiguator info else s)}"

end

def str (p : Printer) (t : Term) : String :=
  ((p.term t unboundedPrec unboundedPrec none unboundedPrec none false).run {}).2.out

def cond (p : Printer) (cs : Array SrcFrag) : String :=
  " /\\ ".intercalate (cs.map fun c => match c with
    | .eq l r =>
      -- a Boolean condition is written without `= true`
      match r with
      | .app o _ _ _ _ => if some o == p.g.trueOp then p.str l ++ " = true" else s!"{p.str l} = {p.str r}"
      | _ => s!"{p.str l} = {p.str r}"
    | .assign l r => s!"{p.str l} := {p.str r}"
    | .sort t s => s!"{p.str t} : {p.g.sortName s}"
    | .rew l r => s!"{p.str l} => {p.str r}").toList

/-- Strategy expression; also tells whether a space must follow. -/
partial def stratAux (p : Printer) (s : Strat Term SrcFrag) (req : Nat) : String × Bool :=
  let sub (s : Strat Term SrcFrag) (r : Nat) := (p.stratAux s r).1
  let list (ss : Array (Strat Term SrcFrag)) := ", ".intercalate (ss.map (sub · unboundedPrec)).toList
  let paren (prec : Nat) (t : String) (sp : Bool) := if req < prec then ("(" ++ t ++ ")", false) else (t, sp)
  let such (cs : Array SrcFrag) := if cs.isEmpty then "" else " such that " ++ p.cond cs
  let place (k : Nat) := if k == 0 then "" else if k == 1 then "x" else "a"
  let suffix (s : Strat Term SrcFrag) (c : String) :=
    let (t, sp) := p.stratAux s 0
    (t ++ (if sp then " " else "") ++ c, false)
  match s with
  | .fail => ("fail", true)
  | .idle => ("idle", true)
  | .app l top σ ss =>
    let t := match l with
      | none => "all"
      | some l => l
        ++ (if σ.isEmpty then "" else "[" ++ ", ".intercalate (σ.map fun (x, t) => s!"{p.str x} <- {p.str t}").toList ++ "]")
        ++ (if ss.isEmpty then "" else "{" ++ list ss ++ "}")
    if top then (s!"top({t})", false) else (t, σ.isEmpty && ss.isEmpty)
  | .call n _ as => if as.isEmpty && !p.labels.contains n then (n, true) else (n ++ "(" ++ ", ".intercalate (as.map p.str).toList ++ ")", false)
  | .one s => (s!"one({sub s unboundedPrec})", false)
  | .iter s z => suffix s (if z then "*" else "+")
  | .seq ss => paren 39 (" ; ".intercalate (ss.map (sub · 39)).toList) true
  | .union ss => paren 41 (" | ".intercalate (ss.map (sub · 41)).toList) true
  | .branch k ss =>
    let a := ss.getD 0 .fail
    let b := ss.getD 1 .fail
    match k with
    | .not => (s!"not({sub a unboundedPrec})", false)
    | .test => (s!"test({sub a unboundedPrec})", false)
    | .try => (s!"try({sub a unboundedPrec})", false)
    | .bang => suffix a "!"
    | .orElse => paren 43 s!"{sub a 42} or-else {sub b 43}" true
    | .cond => paren 55 s!"{sub a 54} ? {sub b unboundedPrec} : {sub (ss.getD 2 .fail) 55}" true
  | .test k t cs => paren 21 s!"{place k}match {p.str t}{such cs}" true
  | .rew k t cs us => paren 21 (s!"{place k}matchrew {p.str t}{such cs} by "
      ++ ", ".intercalate (us.map fun (x, s) => s!"{p.str x} using {sub s 20}").toList) true

def strat (p : Printer) (s : Strat Term SrcFrag) : String := (p.stratAux s unboundedPrec).1

def stratDecl (d : StratDecl) : String :=
  s!"strat {d.name} " ++ (if d.dom.isEmpty then "" else ": " ++ String.join (d.dom.map (· ++ " ")).toList)
    ++ s!"@ {d.subj}" ++ (if d.metadata == "" then "" else s!" [metadata {d.metadata}]") ++ " ."

/-- A statement as `show` and the tracer print it. -/
def stmt (p : Printer) (s : Stmt) : String :=
  let c := !s.srcC.isEmpty
  let l := if s.label == "" then "" else s!" [{s.label}] :"
  let body := match s.kind with
    | .eq => s!"{if c then "ceq" else "eq"}{l} {p.str s.srcL} = {p.str s.srcR}"
    | .rl => s!"{if c then "crl" else "rl"}{l} {p.str s.srcL} => {p.str s.srcR}"
    | .mb => s!"{if c then "cmb" else "mb"}{l} {p.str s.srcL} : {p.g.sortName s.sort}"
  let attrs := (if s.nonexec then ["nonexec"] else []) ++ (if s.owise then ["owise"] else []) ++ s.marks
    ++ (if s.metadata != "" then [s!"metadata {s.metadata}"] else [])
    ++ (match s.print with
      | none => []
      | some is => ["print" ++ String.join (is.map fun i => " " ++ match i with
          | .inl t => quoteStr t | .inr v => p.str v).toList])
  body ++ (if c then " if " ++ p.cond s.srcC else "")
    ++ (if attrs.isEmpty then "" else " [" ++ " ".intercalate attrs ++ "]") ++ " ."

end Printer
end Maude

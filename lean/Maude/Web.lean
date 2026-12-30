/-
  Entry points for the browser build: the page hands over a document and
  asks for one module, view or command at a time.

  The state after every item is kept, so that after an edit only the items
  from the first changed line onward are carried out again.
-/
import Maude.Repl
import Maude.J

namespace Maude.Web

/-- What a module's engine remembers between commands. -/
structure EngState where
  e : Eng
  memo : Std.HashMap Term Term
  nextRule : Array Nat
  counter : Std.HashMap OpId Nat

def EngState.save (e : Eng) : IO EngState :=
  return { e, memo := ← e.memo.get, nextRule := ← e.nextRule.get, counter := ← e.counter.get }

def EngState.restore (s : EngState) : IO Unit := do
  s.e.memo.set s.memo
  s.e.nextRule.set s.nextRule
  s.e.counter.set s.counter

/-- The whole interpreter between two items. -/
structure State where
  world : World := {}
  db : DB := {}
  codes : Std.HashMap String Nat := {}
  engs : List EngState := []
  reader : LexState × Array Tok × Nat := ({}, #[], 0)

structure Snap where
  key : String
  /-- number of lines read so far -/
  stop : Nat
  state : State
  json : String

/-- One recorded rewrite: kind, statement, what was rewritten, the bindings
    of the variables, the result. -/
abbrev Step : Type := String × String × String × Array String × String

structure Recorder where
  on : Bool := false
  steps : Array Step := #[]
  /-- how many of the steps are rules, and are not -/
  rules : Nat := 0
  others : Nat := 0
  last : String := ""

structure S where
  repl : Option Repl := none
  base : State := {}
  lines : Array String := #[]
  snaps : Array Snap := #[]
  reader : Option Reader := none
  next : Nat := 0
  done : Bool := false

instance : Inhabited S := ⟨{}⟩
instance : Inhabited Recorder := ⟨{}⟩

initialize webRef : IO.Ref S ← IO.mkRef {}
initialize recorder : IO.Ref Recorder ← IO.mkRef {}
/-- What was printed: warnings and errors are marked with `true`. -/
initialize printed : IO.Ref (Array (Bool × ByteArray)) ← IO.mkRef #[]

def maxRules : Nat := 60
def maxOthers : Nat := 120
def maxStates : Nat := 40
def maxNodes : Nat := 120
def maxPaths : Nat := 12

/-- Text for the page.  Inside the interpreter a character is a byte. -/
def text (s : String) : J :=
  .s (if s.all fun c => c.toNat < 128 then s else
      if s.any fun c => c.toNat ≥ 256 then s else (String.fromUTF8? (toBytes s)).getD s)

def clip (s : String) : String := if s.length > 4000 then s.take 4000 ++ " ..." else s

def record (p : Printer) (ev : Event) (t : Term) (σ : Subst) (u : Term) : IO Unit := do
  let r ← recorder.get
  if !r.on then return
  let (kind, q) := match ev with
    | .eq q => ("eq", some q) | .rl q => ("rl", some q) | .mb q => ("mb", some q)
    | .builtinEq => ("eq", none) | .builtinRl => ("rl", none)
  let isRule := kind == "rl"
  if isRule then recorder.modify fun r => { r with rules := r.rules + 1, last := (q.map (·.label)).getD "" }
  else recorder.modify fun r => { r with others := r.others + 1 }
  if (if isRule then r.rules ≥ maxRules else r.others ≥ maxOthers) then return
  let stmt := match q with | some q => p.stmt q | none => ""
  let bind := match q with
    | some q => (Array.range q.vars.size).filterMap fun i =>
        let v := σ.getD i unbound
        if isUnbound v then none else some s!"{p.str q.vars[i]!} --> {clip (p.str v)}"
    | none => #[]
  let to := if kind == "mb" then p.g.sortName u.sort else clip (p.str u)
  recorder.modify fun r => { r with steps := r.steps.push (kind, stmt, clip (p.str t), bind, to) }

def stream (err : Bool) : IO.FS.Stream where
  flush := pure ()
  read _ := return .empty
  getLine := return ""
  isTty := return false
  write b := printed.modify (·.push (err, b))
  putStr s := printed.modify (·.push (err, if s.all (·.toNat < 256) then toBytes s else s.toUTF8))

def takePrinted : IO (Array (Bool × String)) := do
  let mut r : Array (Bool × ByteArray) := #[]
  for (e, b) in ← printed.modifyGet fun a => (a, #[]) do
    match r.back? with
    | some (e', b') => if e == e' && !e then r := r.pop.push (e, b' ++ b) else r := r.push (e, b)
    | none => r := r.push (e, b)
  return r.map fun (e, b) => (e, (String.fromUTF8? b).getD (fromBytes b))

def save (r : Repl) (src : Reader) : IO State := do
  let world ← r.w.get
  let engs ← world.engs.toList.mapM fun (_, e) => EngState.save e
  return { world, db := ← db.get, codes := ← nameCodes.get, engs, reader := ← src.st.get }

def restore (r : Repl) (s : State) : IO Unit := do
  r.w.set s.world
  db.set s.db
  nameCodes.set s.codes
  for e in s.engs do e.restore

initialize libFiles : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- A library file, for `load`.  The prelude is one too. -/
@[export maude_add_file]
def addFile (name content : String) : IO Unit := libFiles.modify (·.insert name content)

@[export maude_init]
def init : IO Unit := do
  let _ ← IO.setStdout (stream false)
  let _ ← IO.setStderr (stream true)
  wrapLines.set false
  let r : Repl := { w := ← IO.mkRef { flags := { timing := false } }, lib := #[], files := ← libFiles.get,
                    interactive := true, strict := true, quit := pure () }
  let some p ← r.findFile "." "prelude" | fail "cannot find the prelude"
  let src ← r.openFile p
  r.run src true
  let _ ← takePrinted
  webRef.set { repl := some r, base := ← save r (← Reader.make (return none) "." "") }

/-- Commands that go on from something that is changed in place. -/
def goesOn (key : String) : Bool :=
  ["cont", "continue", "srew", "srewrite", "dsrew", "dsrewrite"].contains key

/-- Load a document; returns how many leading items are still valid. -/
@[export maude_set_source]
def setSource (src : String) : IO UInt32 := do
  let s ← webRef.get
  let some r := s.repl | fail "not started"
  let lines := ((fromBytes src.toUTF8).splitOn "\n").toArray
  let mut same := 0
  while same < lines.size && same < s.lines.size && lines[same]! == s.lines[same]! do same := same + 1
  -- the last item may have ended only because the text did
  let whole := lines.size == s.lines.size && same == lines.size
  let mut keep := s.snaps.takeWhile fun k => k.stop ≤ same && (whole || k.stop < s.lines.size)
  if keep.size < s.snaps.size then
    while keep.back?.any fun k => goesOn k.key do keep := keep.pop
  let st := (keep.back?.map (·.state)).getD s.base
  restore r st
  let n ← IO.mkRef st.reader.1.line
  let reader : Reader := {
    line := do let i ← n.modifyGet fun i => (i, i+1); return lines[i]?
    file := "document", st := ← IO.mkRef st.reader }
  webRef.set { s with lines, snaps := keep, reader := some reader, next := 0, done := false }
  return keep.size.toUInt32

/-! ### What the page shows besides the printed text -/

def stepJ : Step → J
  | (k, q, t, σ, u) => .o [("k", .s k), ("q", text q), ("f", text t), ("s", .a (σ.toList.map text)), ("t", text u)]

/-- A module's own declarations. -/
def moduleJ (name : String) : IO J := do
  let some m := (← db.get).mods.get? name | return .null
  let texts (a : Array String) : J := .a (a.toList.map text)
  let attrs (a : Attrs) : String := " ".intercalate <|
    (if a.assoc then ["assoc"] else []) ++ (if a.comm then ["comm"] else []) ++ (if a.idem then ["idem"] else [])
    ++ (if a.iter then ["iter"] else [])
    ++ (if a.idToks.isEmpty then [] else ["id: " ++ " ".intercalate a.idToks.toList])
    ++ (if a.memo then ["memo"] else []) ++ (if a.strat.isSome then ["strat"] else [])
    ++ (if a.frozen.isSome then ["frozen"] else [])
  let op (o : OpDecl) : J := .o [("n", text (Repl.declName o.name)), ("d", texts o.dom), ("r", text o.rng),
    ("c", .b o.attrs.ctor), ("a", text (attrs o.attrs))]
  let count (k : StmtKind) := J.n (m.stmts.filter (·.kind == k)).size
  return .o [("name", text m.name), ("key", .s m.key),
    ("params", texts (m.params.map fun (x, t) => s!"{x} :: {t.str}")),
    ("imports", texts ((m.imports.extract m.nAuto m.imports.size).map fun (k, e) => s!"{k} {e.str}")),
    ("sorts", texts m.sorts), ("subsorts", texts (m.subsorts.map fun (a, b) => s!"{a} < {b}")),
    ("ops", .a (m.ops.toList.map op)), ("eqs", count .eq), ("mbs", count .mb), ("rls", count .rl),
    ("strats", texts (m.strats.map Printer.stratDecl))]

/-- Numbers of the states in lines `Solution K (state N)`. -/
def solutionStates (out : String) : List Nat :=
  (out.splitOn "\nSolution ").drop 1 |>.filterMap fun l =>
    ((l.splitOn "(state ")[1]?.bind fun x => (x.splitOn ")")[0]?).bind String.toNat?

/-- The state graph of a search: its first states, and all on the way to
    the first solutions. -/
def graphJ (r : Repl) (out : String) : IO J := do
  let some (f, _, g) := (← r.w.get).graph | return .null
  let p ← r.printer f
  let found := solutionStates out
  let paths := ((found.take maxPaths).filter (· < g.size)).map (Repl.pathTo g)
  let mut keep : Std.HashSet Nat := {}
  for i in [0:min g.size maxNodes] do keep := keep.insert i
  for q in paths do for i in q do keep := keep.insert i
  let nodes := (List.range g.size).filter keep.contains |>.map fun i =>
    let nd := g[i]!
    let arcs := nd.arcs.toList.map fun (j, qs) => J.a [.n j, text (", ".intercalate (qs.map (·.label)).toList)]
    J.o [("i", .n i), ("t", text (clip (p.str nd.t))), ("p", .n nd.parent),
         ("l", text ((nd.rule.map (·.label)).getD "")), ("a", .a arcs)]
  return .o [("size", .n g.size), ("nodes", .a nodes), ("found", .a (found.map .n)),
             ("paths", .a (paths.map fun q => .a (q.map .n)))]

/-- The states that `rewrite` went through, found by doing it again one
    rule at a time.  Nothing if there are too many, or if the way ends in
    another state. -/
def statesJ (r : Repl) : IO J := do
  let w ← r.w.get
  let .rew e f final none := w.saved | return .null
  let some start := w.start | return .null
  if !w.flags.clearRules then return .null
  let was ← EngState.save e
  let cost ← e.cost
  e.resetRules
  let p ← r.printer f
  let mut t ← e.reduce start
  let mut out := #[("", t)]
  recorder.modify ({ · with on := true, last := "" })
  while t != final && out.size ≤ maxStates do
    t ← e.rewrite t (some 1)
    out := out.push ((← recorder.get).last, t)
  was.restore
  e.setCost cost
  if t != final then return .null
  return .a (out.toList.map fun (l, t) => .a [text l, text (clip (p.str t))])

/-- Result of the next item as JSON, or the empty string at the end. -/
@[export maude_step]
def stepJson : IO String := do
  let s ← webRef.get
  let some r := s.repl | fail "not started"
  let some src := s.reader | return ""
  if h : s.next < s.snaps.size then
    webRef.set { s with next := s.next + 1 }
    return s.snaps[s.next].json
  if s.done then return ""
  -- searching applies many rules that lead nowhere: only its graph is shown
  let first? ← src.next
  if first?.isSome then src.st.modify fun (l, ts, i) => (l, ts, i - 1)
  let steps := ["red", "reduce", "rew", "rewrite", "frew", "frewrite"].contains ((first?.map (·.s)).getD "")
  recorder.set { on := steps }
  r.w.modify ({ · with record := if steps then some record else none })
  let tok? ← try r.step src catch e => do IO.eprintln s!"Warning: {e}"; pure (some default)
  let some tok := tok? | webRef.set { s with done := true }; return ""
  let rec' ← recorder.get
  recorder.modify ({ · with on := false })
  let out ← takePrinted
  let plain := String.join (out.toList.filterMap fun (e, t) => if e then none else some t)
  let key := tok.s
  let failed := out.any fun (e, t) => e && !t.startsWith "Advisory"
  let mut extra : List (String × J) := []
  if moduleStarts.contains key && !failed then extra := [("module", ← moduleJ (← db.get).current)]
  if ["search", "cont", "continue"].contains key && plain.startsWith "search " || (plain.startsWith "\n" && key.startsWith "cont") then
    extra := extra ++ [("graph", ← graphJ r plain)]
  if ["rew", "rewrite"].contains key && !failed then extra := extra ++ [("states", ← statesJ r)]
  recorder.set {}
  let _ ← takePrinted
  r.w.modify ({ · with record := none })
  let stop := (← src.st.get).1.line
  let json := (J.o ([("key", text key), ("line", .n tok.line), ("stop", .n stop),
      ("out", .a (out.toList.map fun (e, t) => .a [.b e, .s t])),
      ("steps", .a (rec'.steps.toList.map stepJ)), ("rules", .n rec'.rules), ("others", .n rec'.others)] ++ extra)).render
  webRef.set { s with snaps := s.snaps.push { key, stop, state := ← save r src, json }, next := s.next + 1 }
  return json

end Maude.Web

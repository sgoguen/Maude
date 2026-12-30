/-
  Commands and the read-eval-print loop.
-/
import Maude.Strat

namespace Maude

/-- Where tokens come from. -/
structure Reader where
  line : IO (Option String)
  st : IO.Ref (LexState × Array Tok × Nat)
  /-- directory of the file, for `load` -/
  dir : System.FilePath := "."
  file : String := "<standard input>"

namespace Reader

/-- Next token; reads a line only when it has to. -/
partial def next (r : Reader) : IO (Option Tok) := do
  let (ls, ts, i) ← r.st.get
  if i < ts.size then
    r.st.set (ls, ts, i+1)
    return ts[i]!
  match ← r.line with
  | none => return none
  | some l =>
    let (ts, ls) := lexLine ls l
    for t in ts do internTok t
    r.st.set (ls, ts, 0)
    r.next

def make (line : IO (Option String)) (dir : System.FilePath) (file : String) : IO Reader :=
  return { line, dir, file, st := ← IO.mkRef ({}, #[], 0) }

def ofBytes (b : ByteArray) (p : System.FilePath) : IO Reader := do
  let lines := ((fromBytes b).splitOn "\n").toArray
  let n ← IO.mkRef 0
  make (do let i ← n.modifyGet fun i => (i, i+1); return lines[i]?) (p.parent.getD ".") p.toString

def ofFile (p : System.FilePath) : IO Reader := do ofBytes (← IO.FS.readBinFile p) p

end Reader

inductive Saved where
  | none
  | rew (e : Eng) (f : Flat) (t : Term) (frew : Option Nat)
  /-- continue by running again and skipping what was shown -/
  | again (run : Nat → Option Nat → IO Unit) (shown : Nat)

structure Flags where
  timing : Bool := true
  stats : Bool := true
  command : Bool := true
  breakdown : Bool := false
  trace : Bool := false
  clearRules : Bool := true
  print : PrintOpts := {}
  /-- `print` attributes of statements -/
  attr : Bool := false
  attrNewline : Bool := true
  attrSelect : Bool := false
  traceRewrite : Bool := true
  traceBody : Bool := true
  traceSubst : Bool := true
  traceEq : Bool := true
  traceRl : Bool := true
  traceSd : Bool := true
  traceMb : Bool := true
  traceBuiltin : Bool := true
  traceSelect : Bool := false
  deriving Inhabited

structure World where
  flags : Flags := {}
  engs : Std.HashMap String Eng := {}
  saved : Saved := .none
  tables : Std.HashMap String STable := {}
  graph : Option (Flat × Eng × Graph) := none
  /-- the state graph of a search with a strategy -/
  space : Option (Flat × Exec × IO.Ref SearchState) := none
  loaded : Array String := #[]
  attrIds : List String := []
  traceIds : List String := []
  /-- where the last `rewrite` started -/
  start : Option Term := none
  /-- told of every rewrite, besides tracing (used by the web editor) -/
  record : Option (Printer → Event → Term → Subst → Term → IO Unit) := none

structure Repl where
  w : IO.Ref World
  lib : Array System.FilePath
  /-- files that are held in memory, and looked for first -/
  files : Std.HashMap String String := {}
  /-- print `>` prompts -/
  interactive : Bool := false
  /-- report input that ends in the middle of a command or module -/
  strict : Bool := false
  /-- what `quit` does -/
  quit : IO Unit := do say "Bye.\n"; (← IO.getStdout).flush; IO.Process.exit 0

def moduleEnds : List String :=
  ["endfm", "endm", "endfth", "endth", "endom", "endoth", "endsm", "endsth", "jbo"]
def moduleStarts : List String := ["fmod", "mod", "fth", "th", "omod", "oth", "smod", "sth"]

namespace Repl

def flags (r : Repl) : IO Flags := return (← r.w.get).flags

def printer (r : Repl) (f : Flat) : IO Printer :=
  return { g := f.sig, opts := (← r.flags).print, vars := f.gram.vars, labels := f.labels }

/-- Values of variables, one per line. -/
def subst (p : Printer) (vs : Array Term) (σ : Subst) : String :=
  if vs.isEmpty then "empty substitution\n" else
  String.join ((List.range vs.size).map fun i =>
    s!"{p.str vs[i]!} --> {if isUnbound σ[i]! then "(unbound)" else p.str σ[i]!}\n")

/-- Report a rewrite: `print` attributes and tracing. -/
def event (r : Repl) (p : Printer) (ev : Event) (t : Term) (σ : Subst) (u : Term) : IO Unit := do
  let w ← r.w.get
  let fl := w.flags
  let name := match t.head? with | some o => (p.g.op o).name | none => ""
  let q := match ev with | .eq q | .rl q | .mb q => some q | _ => none
  if fl.attr then
    if let some q := q then
      if let some is := q.print then
        if !fl.attrSelect || (q.label != "" && w.attrIds.contains q.label) || w.attrIds.contains name then
          say (String.join (is.map fun i => match i with
            | .inl s => s
            | .inr v => match q.vars.findIdx? (· == v) with
              | some i => p.str σ[i]!
              | none => p.str v).toList ++ (if fl.attrNewline then "\n" else ""))
  if !fl.trace then return
  if fl.traceSelect && !(w.traceIds.contains name || (q.any fun q => q.label != "" && w.traceIds.contains q.label)) then return
  let body (kind : String) (q : Stmt) : String :=
    if fl.traceBody then s!"*********** {kind}\n{p.stmt q}\n" ++ (if fl.traceSubst then subst p q.vars σ else "")
    else if q.label == "" then s!"(unlabeled {kind})\n" else q.label ++ "\n"
  let change := if fl.traceRewrite then s!"{p.str t}\n--->\n{p.str u}\n" else ""
  match ev with
  | .eq q => if fl.traceEq then say (body "equation" q ++ change)
  | .rl q => if fl.traceRl then say (body "rule" q ++ change)
  | .mb q => if fl.traceMb then
      say (body "membership axiom" q ++ s!"{p.g.sortName t.sort}: {p.str t} becomes {p.g.sortName u.sort}\n")
  | .builtinEq => if fl.traceEq && fl.traceBuiltin then
      say ((if fl.traceBody then "*********** equation\n" else "") ++ s!"(built-in equation for symbol {name})\n" ++ change)
  | .builtinRl => if fl.traceRl && fl.traceBuiltin then
      say ((if fl.traceBody then "*********** rule\n" else "") ++ s!"(built-in rule for symbol {name})\n" ++ change)

def tableFor (r : Repl) (n : String) (f : Flat) : IO STable := do
  if let some t := (← r.w.get).tables.get? n then return t
  let t ← STable.make f
  r.w.modify fun w => { w with tables := w.tables.insert n t }
  return t

def engFor (r : Repl) (n : String) (f : Flat) : IO Eng := do
  currentTable.set (some (← r.tableFor n f))
  let fl ← r.flags
  let p : Printer := { g := f.sig, opts := fl.print, vars := f.gram.vars }
  let hook := match (← r.w.get).record with
    | some h => some fun ev t σ u => do
        if fl.trace || fl.attr then r.event p ev t σ u
        h p ev t σ u
    | none => if fl.trace || fl.attr then some (r.event p) else none
  match (← r.w.get).engs.get? n with
  | some e => return { e with hook }
  | none =>
    let e ← mkEng f
    r.w.modify fun w => { w with engs := w.engs.insert n e }
    return { e with hook }

/-- Split off `in M :`; returns the module and the rest. -/
def inModule (ts : Array String) : IO (String × Array String) := do
  if ts[0]? == some "in" then
    if let some c := ts.findIdx? (· == ":") then
      let (e, _) ← parseModExpr #[] (ts.extract 1 c) 0
      let n ← evalMod (← resolveExpr e)
      db.modify fun d => { d with current := n }
      return (n, ts.extract (c+1) ts.size)
  let n := (← db.get).current
  if n == "" then fail "no module"
  return (n, ts)

/-- Bracketed numbers `[n]` or `[n, d]` in front of a command. -/
def limits (ts : Array String) : (Option Nat × Option Nat) × Array String :=
  if ts[0]? != some "[" then ((none, none), ts) else
  match ts[1]?.bind String.toNat?, ts[2]? with
  | some n, some "]" => ((some n, none), ts.extract 3 ts.size)
  | some n, some "," => match ts[3]?.bind String.toNat?, ts[4]? with
    | some d, some "]" => ((some n, some d), ts.extract 5 ts.size)
    | _, _ => ((none, none), ts)
  | none, _ => match ts[1]?, ts[2]?.bind String.toNat?, ts[3]? with
    | some ",", some d, some "]" => ((none, some d), ts.extract 4 ts.size)
    | _, _, _ => ((none, none), ts)
  | _, _ => ((none, none), ts)

def limitStr : Option Nat × Option Nat → String
  | (none, none) => ""
  | (some n, none) => s!"[{n}] "
  | (some n, some d) => s!"[{n}, {d}] "
  | (none, some d) => s!"[, {d}] "

def parseIn (f : Flat) (ts : Array String) : IO Term := do
  if ts.isEmpty then fail "no term"
  let codes ← codesNow
  let tab := f.gram.table codes ts
  let gr := f.gram.withOtf ts
  match termAt tab 0 ts.size <|> (if gr.otf.isEmpty then none else termAt (gr.table codes ts) 0 ts.size) with
  | some it => return it.t
  | none =>
    let n := furthest tab
    fail s!"no parse for term\n{" ".intercalate ts.toList}\n(stuck at \"{ts.getD n "the end"}\")"

def timing (ms n : Nat) : String :=
  s!" in {ms}ms cpu ({ms}ms real) ({if ms == 0 then "~" else toString (n * 1000 / ms)} rewrites/second)"

def stats (r : Repl) (e : Eng) (start : Nat) (states : Option Nat := none) (skip : Nat × Nat × Nat := (0,0,0)) : IO Unit := do
  let fl ← r.flags
  if !fl.stats then return
  let eq := (← e.cnt.eq.get) - skip.1
  let rl := (← e.cnt.rl.get) - skip.2.1
  let mb := (← e.cnt.mb.get) - skip.2.2
  let n := eq + rl + mb
  let now ← IO.monoMsNow
  let t := if fl.timing then timing (now - start) n else ""
  let st := match states with | some s => s!"states: {s}  " | none => ""
  say s!"{st}rewrites: {n}{t}\n"
  if fl.breakdown then
    say s!"mb applications: {mb}  equational rewrites: {eq}  rule rewrites: {rl}  variant narrowing steps: 0  narrowing steps: 0\n"

def echo (r : Repl) (s : String) : IO Unit := do
  if (← r.flags).command then
    if !r.interactive then say "==========================================\n"
    say (s ++ "\n")

def result (r : Repl) (f : Flat) (t : Term) : IO Unit := do
  let p ← r.printer f
  say s!"result {f.sig.sortName t.sort}: {p.str t}\n"

def reduceCmd (r : Repl) (ts : Array String) : IO Unit := do
  let (m, ts) ← inModule ts
  let f ← flatten m
  let t := f.sig.tidy (← parseIn f ts)
  let e ← r.engFor m f
  let p ← r.printer f
  r.echo s!"reduce in {m} : {p.str t} ."
  e.clear
  if (← r.flags).clearRules then e.resetRules
  let start ← IO.monoMsNow
  let u ← e.start t
  r.stats e start
  r.result f u

def runRew (r : Repl) (e : Eng) (f : Flat) (t : Term) (gas : Option Nat) (lim : Option Nat) : IO Unit := do
  e.clear
  e.unrew.set {}
  let start ← IO.monoMsNow
  let u ← match gas with
    | some g => e.frewrite t lim g
    | none => e.rewrite t lim
  r.stats e start
  r.result f u
  r.w.modify fun w => { w with saved := .rew e f u gas, start := some t }

def rewriteCmd (r : Repl) (frew : Bool) (ts : Array String) : IO Unit := do
  let (lim, ts) := limits ts
  let (m, ts) ← inModule ts
  let f ← flatten m
  let t := f.sig.tidy (← parseIn f ts)
  let e ← r.engFor m f
  let p ← r.printer f
  r.echo s!"{if frew then "frewrite" else "rewrite"} {limitStr lim}in {m} : {p.str t} ."
  if (← r.flags).clearRules then e.resetRules
  r.runRew e f (f.sig.normalize (fun _ => 0) t) (if frew then some (lim.2.getD 1) else none) lim.1

/-- Variables, pattern and condition of a `search` or `match` command. -/
def pattern (g : Sig) (l : Term) (cs : Array SrcFrag) :
    Array Term × Term × Array Frag × Array SrcFrag := Id.run do
  let nf := g.normalize (fun _ => 0)
  let mut vs := rawVars (nf l) #[]
  for c in cs do
    match c with
    | .assign a _ => vs := rawVars (nf a) vs
    | .rew _ b => vs := rawVars (nf b) vs
    | _ => pure ()
  let vs' := vs
  let norm := g.normalize (slotIn vs')
  let src := cs.map fun c => match c with
    | .eq a b => SrcFrag.eq (norm a) (norm b)
    | .assign a b => .assign (norm a) (norm b)
    | .rew a b => .rew (norm a) (norm b)
    | .sort t s => .sort (norm t) s
  let frags := src.map fun f => match f with
    | .eq a b => Frag.eq (Sig.compileRhs a).1 (Sig.compileRhs b).1
    | .assign a b => .assign (g.compilePat {} false a) (Sig.compileRhs b).1
    | .rew a b => .rew (Sig.compileRhs a).1 (g.compilePat {} false b)
    | .sort t s => .sort (Sig.compileRhs t).1 s
  return (vs', norm l, frags, src)

/-- Split `l SEP r such that c`. -/
def parsePair (f : Flat) (seps : List String) (ts : Array String) :
    IO (Term × String × Term × Array SrcFrag) := do
  let codes ← codesNow
  let read (gr : Grammar) := let tab := gr.table codes ts; (tab.getD 0 #[]).findSome? fun it =>
    match ts[it.stop]? with
    | none => none
    | some sep => if !seps.contains sep then none else
      (tab.getD (it.stop+1) #[]).findSome? fun jt =>
        if jt.kind != it.kind then none
        else if jt.stop == ts.size then some (it.t, sep, jt.t, #[])
        else
          let c := if ts[jt.stop]? == some "s.t." then some (jt.stop+1)
            else if ts[jt.stop]? == some "such" && ts[jt.stop+1]? == some "that" then some (jt.stop+2) else none
          c.bind fun c => (parseConds gr ts tab c ts.size).map fun cs => (it.t, sep, jt.t, cs)
  let gr := f.gram.withOtf ts
  match read f.gram <|> (if gr.otf.isEmpty then none else read gr) with
  | some x => return x
  | none => fail s!"no parse for command\n{" ".intercalate ts.toList}"

/-- What is needed to run a search again when it is continued. -/
structure SearchJob where
  f : Flat
  e : Eng
  init : Term
  ty : SearchType
  depth : Option Nat
  pat : Pat
  vs : Array Term
  frags : Array Frag

/-- Run a search from the start, showing solutions after the first `skip`. -/
partial def runSearch (r : Repl) (j : SearchJob) (skip : Nat) (lim : Option Nat) : IO Unit := do
  let e := j.e
  let p ← r.printer j.f
  e.clear
  e.unrew.set {}
  let start ← IO.monoMsNow
  let graph ← IO.mkRef (#[] : Graph)
  let found ← IO.mkRef 0
  let base ← IO.mkRef (0, 0, 0)
  let stopAt := lim.map (· + skip)
  let count : IO (Nat × Nat × Nat) := return (← e.cnt.eq.get, ← e.cnt.rl.get, ← e.cnt.mb.get)
  if stopAt != some 0 then
    search e j.init j.ty j.depth j.pat j.vs.size j.frags graph fun n σ => do
      found.modify (· + 1)
      let k ← found.get
      if k ≤ skip then
        if k == skip then base.set (← count)
        return false
      say s!"\nSolution {k} (state {n})\n"
      r.stats e start (some (← graph.get).size) (← base.get)
      say (subst p j.vs σ)
      return some k == stopAt
  let k ← found.get
  let g ← graph.get
  if some k != stopAt then
    say s!"\n{if k == 0 then "No solution." else "No more solutions."}\n"
    r.stats e start (some g.size) (← base.get)
    r.w.modify fun w => { w with saved := .none, graph := some (j.f, e, g), space := none }
  else
    r.w.modify fun w => { w with saved := .again (r.runSearch j) k, graph := some (j.f, e, g), space := none }

/-- Read `ts` from `pos` on as a strategy. -/
def stratAt (f : Flat) (ts : Array String) (pos : Nat) : IO (Option RStrat) := do
  let codes ← codesNow
  let read (gr : Grammar) : Option RStrat :=
    let p : StratGrammar := { gr, strats := f.strats, labels := f.labels, ts, tab := gr.table codes ts }
    ((p.at_ pos 127).find? fun (_, _, e) => e == ts.size).map (·.1)
  let gr := f.gram.withOtf ts
  return read f.gram <|> (if gr.otf.isEmpty then none else read gr)

/-- Split `... using s`. -/
def splitUsing (f : Flat) (ts : Array String) : IO (Option (Array String × RStrat)) := do
  for i in [0:ts.size] do
    if ts[i]! == "using" then
      if let some s ← stratAt f ts (i+1) then return some (ts.extract 0 i, s)
  return none

/-- `srewrite` and `dsrewrite`: show the next solutions. -/
partial def runStrat (r : Repl) (f : Flat) (x : Exec) (fair : Bool) (queue : IO.Ref (List Proc × List Proc))
    (shown : Nat) (lim : Option Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let mut n := shown
  let mut left := lim
  while left != some 0 do
    left := left.map (· - 1)
    match ← x.nextSolution fair queue with
    | some t =>
      n := n + 1
      say s!"\nSolution {n}\n"
      r.stats x.e start
      r.result f t
    | none =>
      say s!"\n{if n == 0 then "No solution." else "No more solutions."}\n"
      r.stats x.e start
      r.w.modify ({ · with saved := .none, graph := none, space := none })
      return
  let shown := n
  r.w.modify ({ · with saved := .again (fun _ lim => do x.e.clear; r.runStrat f x fair queue shown lim) 0
                       graph := none, space := none })

def srewCmd (r : Repl) (fair : Bool) (ts : Array String) : IO Unit := do
  let (lim, ts) := limits ts
  let (m, ts) ← inModule ts
  let f ← flatten m
  let some (ts', s) ← splitUsing f ts | fail s!"no parse for command\n{" ".intercalate ts.toList}"
  let t ← parseIn f ts'
  let tbl ← r.tableFor m f
  let c ← tbl.compile #[] s
  let e ← r.engFor m f
  let p ← r.printer f
  r.echo s!"{if fair then "" else "d"}srewrite {limitStr lim}in {m} : {p.str (f.sig.tidy t)} using {p.strat s} ."
  e.clear
  if (← r.flags).clearRules then e.resetRules
  let t ← e.reduce (f.sig.normalize (fun _ => 0) t)
  let x ← Exec.make e tbl false
  let w ← r.w.get
  let trace (d : StratDecl) (def_ : SDef) (as : Array Term) (t : Term) (σ : Subst) : IO Unit := do
    let fl := w.flags
    if fl.traceSelect && !w.traceIds.contains d.name then return
    if !fl.traceBody then say s!"strategy call: {d.name}\n" else
    say (s!"*********** strategy call\n{def_.shown}\n"
      ++ (if as.isEmpty then "" else s!"call term --> {d.name}({", ".intercalate (as.map p.str).toList})\n")
      ++ s!"subject --> {p.str t}\n" ++ (if fl.traceSubst then subst p def_.vars σ else ""))
  let x := { x with trace := if w.flags.trace && w.flags.traceSd then some trace else none }
  let q ← IO.mkRef ([← x.begin t c], [])
  r.runStrat f x fair q 0 lim.1

/-- `search ... using`: as `runSearch`, over the states that the strategy allows. -/
partial def runSpace (r : Repl) (j : SearchJob) (tbl : STable) (s : CS) (opaques : List String)
    (skip : Nat) (lim : Option Nat) : IO Unit := do
  let e := j.e
  let p ← r.printer j.f
  e.clear
  let start ← IO.monoMsNow
  let x ← Exec.make e tbl true opaques
  let t ← e.reduce j.init
  let _ ← x.begin t s (t != j.init)
  let st ← IO.mkRef ({} : SearchState)
  let found ← IO.mkRef 0
  let base ← IO.mkRef (0, 0, 0)
  let stopAt := lim.map (· + skip)
  if stopAt != some 0 then
    x.searchStates st j.ty j.depth fun n => do
      let t ← x.term (← x.complete n)
      let stop ← e.matchP j.pat t (Array.replicate j.vs.size unbound) fun σ => do
        e.solve (← IO.mkRef {}) j.frags 0 σ fun σ => do
          found.modify (· + 1)
          let k ← found.get
          if k ≤ skip then
            if k == skip then base.set (← e.cnt.eq.get, ← e.cnt.rl.get, ← e.cnt.mb.get)
            return none
          say s!"\nSolution {k} (state {n})\n"
          r.stats e start (some (← x.nrStates)) (← base.get)
          say (subst p j.vs σ)
          return if some k == stopAt then some () else none
      return stop.isSome
  let k ← found.get
  let more := some k == stopAt
  if !more then
    say s!"\n{if k == 0 then "No solution." else "No more solutions."}\n"
    r.stats e start (some (← x.nrStates)) (← base.get)
  r.w.modify ({ · with saved := if more then .again (r.runSpace j tbl s opaques) k else .none
                       graph := none, space := some (j.f, x, st) })

def searchCmd (r : Repl) (ts : Array String) : IO Unit := do
  let (lim, ts) := limits ts
  let (m, ts) ← inModule ts
  let f ← flatten m
  let types : List SearchType := [.one, .plus, .star, .bang, .hash]
  -- `such that a, b opaque` at the end
  let (rest, opaques) := match ts.back?, (List.range ts.size).reverse.find? (fun i => ts[i]! == "s.t." || ts[i]! == "that") with
    | some "opaque", some i =>
      (ts.extract 0 (if ts[i]! == "that" then i - 1 else i), (ts.extract (i+1) (ts.size-1)).toList.filter (· != ","))
    | _, _ => (ts, [])
  let u ← if ts.contains "using" then splitUsing f rest else pure none
  let ts := match u with | some (ts, _) => ts | none => ts
  let (init, sep, pat, cs) ← parsePair f (types.map SearchType.str) ts
  let ty := (types.find? fun t => t.str == sep).get!
  let (vs, pat, frags, src) := pattern f.sig pat cs
  let shown := f.sig.tidy init
  let init := f.sig.normalize (fun _ => 0) init
  let e ← r.engFor m f
  let p ← r.printer f
  let c := if src.isEmpty then "" else " such that " ++ p.cond src
  let cs? ← u.mapM fun (_, s) => do return (s, ← (← r.tableFor m f).compile #[] s)
  let c := c ++ match u with
    | some (_, s) => s!" using {p.strat s}" ++ (if opaques.isEmpty then "" else s!" such that {", ".intercalate opaques} opaque")
    | none => ""
  r.echo s!"search {limitStr lim}in {m} : {p.str shown} {sep} {p.str pat}{c} ."
  if (← r.flags).clearRules then e.resetRules
  if let some (_, s) := cs? then
    r.runSpace { f, e, init, ty, depth := lim.2, pat := f.sig.compilePat {} false pat, vs, frags } (← r.tableFor m f) s opaques 0 lim.1
    return
  r.runSearch { f, e, init, ty, depth := lim.2, pat := f.sig.compilePat {} false pat, vs, frags } 0 lim.1

partial def runMatch (r : Repl) (x : Bool) (j : SearchJob) (skip : Nat) (lim : Option Nat) : IO Unit := do
  let e := j.e
  let p ← r.printer j.f
  let g := j.f.sig
  e.clear
  let start ← IO.monoMsNow
  let found ← IO.mkRef 0
  let stopAt := lim.map (· + skip)
  let decision (k : Nat) : IO Unit := do
    if k == 0 && (← r.flags).timing then
      let ms := (← IO.monoMsNow) - start
      say s!"Decision time: {ms}ms cpu ({ms}ms real)\n"
  -- extension only makes sense for operators that have it
  let hasExt := x && match j.init.head? with | some o => (g.op o).assoc || (g.op o).iter | none => false
  if stopAt != some 0 then
    let _ ← e.matchTop hasExt j.pat j.init (Array.replicate j.vs.size unbound) fun σ ext => do
      e.solve (← IO.mkRef {}) j.frags 0 σ fun σ => do
        let k ← found.get
        found.set (k + 1)
        if k + 1 ≤ skip then return none
        decision k
        say s!"\nMatcher {k+1}\n"
        if hasExt then
          match ext, j.init with
          | .whole, _ => say "Matched portion = (whole)\n"
          | .au lo hi, .app o ss _ _ _ => say s!"Matched portion = {p.str (g.mkFlat o (ss.extract lo hi) true)}\n"
          | .acu rest, .app o ss _ _ _ =>
            say s!"Matched portion = {p.str (g.mkFlat o ((Eng.removeAll ss rest).getD ss) true)}\n"
          | .iter n, .iter o m a _ _ _ => say s!"Matched portion = {p.str (g.mkIter o (m - n) a true)}\n"
          | _, _ => pure ()
        say (subst p j.vs σ)
        return if some (k + 1) == stopAt then some () else none
  let k ← found.get
  if some k != stopAt then
    if k == 0 then
      decision 0
      say "No match.\n"
    r.w.modify fun w => { w with saved := .none }
  else r.w.modify fun w => { w with saved := .again (r.runMatch x j) k }

def matchCmd (r : Repl) (x : Bool) (ts : Array String) : IO Unit := do
  let (lim, ts) := limits ts
  let (m, ts) ← inModule ts
  let f ← flatten m
  let (pat, _, sub, cs) ← parsePair f ["<=?"] ts
  let (vs, pat, frags, src) := pattern f.sig pat cs
  let shown := f.sig.tidy sub
  let init := f.sig.normalize (fun _ => 0) sub
  let e ← r.engFor m f
  let p ← r.printer f
  let c := if src.isEmpty then "" else " such that " ++ p.cond src
  r.echo s!"{if x then "x" else ""}match {limitStr lim}in {m} : {p.str pat} <=? {p.str shown}{c} ."
  r.runMatch x { f, e, init, ty := .one, depth := none, pat := f.sig.compilePat {} false pat, vs, frags } 0 lim.1

def parseCmd (r : Repl) (ts : Array String) : IO Unit := do
  let (m, ts) ← inModule ts
  let f ← flatten m
  let t := f.sig.tidy (← parseIn f ts)
  let p ← r.printer f
  say s!"{f.sig.sortName t.sort}: {p.str t}\n"

def contCmd (r : Repl) (ts : Array String) : IO Unit := do
  let n := ts[0]?.bind String.toNat?
  match (← r.w.get).saved with
  | .none => fail "can't continue"
  | .rew e f t gas => r.runRew e f t gas n
  | .again run k => run k n

def pathTo (g : Graph) (n : Nat) : List Nat := Id.run do
  let mut r := [n]
  let mut n := n
  while n != 0 do
    n := g[n]!.parent
    r := n :: r
  return r

/-- `show path` after a search with a strategy. -/
def showSpacePath (r : Repl) (f : Flat) (x : Exec) (st : IO.Ref SearchState) (labels rules : Bool) (n : Nat) : IO Unit := do
  if n ≥ (← x.nrStates) || n ≥ (← st.get).flags.size || !(← x.valid st n) then fail "bad state number."
  let p ← r.printer f
  let mut steps := [n]
  let mut first := n
  repeat
    let some q := (← st.get).parents[first]! | break
    steps := q :: steps
    first := q
  if labels && steps.length == 1 then say "Empty path.\n"
  for i in steps do
    if let some q := (← st.get).parents[i]! then
      let arcs := (← x.sub (← x.gs.get).seen[q]!).arcs
      let tr := ((arcs.find? (·.1 == i)).bind (·.2[0]?)).getD .solution
      let (name, text) := match tr with
        | .rule q => (q.label, p.stmt q)
        | .strat d => (d.name, Printer.stratDecl d)
        | .solution => ("", "")
      say (if labels then (if name == "" then "(unlabeled rule)" else name) ++ "\n"
        else if rules then s!"===[ {text} ]===>\n" else if name == "" then "------>\n" else s!"--- {name} --->\n")
    if !labels then
      let t ← x.term (← x.complete i)
      say s!"state {i}, {f.sig.sortName t.sort}: {p.str t}\n"

def showSpace (r : Repl) (f : Flat) (x : Exec) (st : IO.Ref SearchState) : IO Unit := do
  let p ← r.printer f
  let valid (n : Nat) : IO Bool := do return n < (← st.get).flags.size && (← x.valid st n)
  for i in [0:← x.nrStates] do
    if !(← valid i) then continue
    if i > 0 then say "\n"
    let s ← x.sub (← x.gs.get).seen[i]!
    let t ← x.term s.complete
    say s!"state {i}, {f.sig.sortName t.sort}: {p.str t}\n"
    if s.stack != 0 then say s!"next strategy: {p.strat (← x.stacks.get).1[s.stack]!.1.src}\n"
    let mut k := 0
    for (m, trs) in s.arcs.toList.mergeSort fun a b => a.1 ≤ b.1 do
      let m := ((← x.sub (← x.gs.get).seen[m]!).nr).getD m
      if !(← valid m) then continue
      let text := trs.map fun tr => match tr with
        | .rule q => s!" ({p.stmt q})"
        | .strat d => s!" ({Printer.stratDecl d})"
        | .solution => ""
      say s!"arc {k} ===> state {m}{String.join text.toList}\n"
      k := k + 1

def showPath (r : Repl) (labels rules : Bool) (n : Nat) : IO Unit := do
  if let some (f, x, st) := (← r.w.get).space then return ← r.showSpacePath f x st labels rules n
  let some (f, _, g) := (← r.w.get).graph | fail "no state graph."
  if n ≥ g.size then fail "bad state number."
  let p ← r.printer f
  let steps := pathTo g n
  if labels then
    if steps.length == 1 then say "Empty path.\n"
    for i in steps.drop 1 do
      let l := (g[i]!.rule.map (·.label)).getD ""
      say ((if l == "" then "(unlabeled rule)" else l) ++ "\n")
  else
    for i in steps do
      let nd := g[i]!
      if i != 0 then
        if let some q := nd.rule then
          say (if rules then s!"===[ {p.stmt q} ]===>\n" else if q.label == "" then "------>\n" else s!"--- {q.label} --->\n")
      say s!"state {i}, {f.sig.sortName nd.t.sort}: {p.str nd.t}\n"

def showGraph (r : Repl) : IO Unit := do
  if let some (f, x, st) := (← r.w.get).space then return ← r.showSpace f x st
  let some (f, _, g) := (← r.w.get).graph | fail "no state graph."
  let p ← r.printer f
  for i in [0:g.size] do
    let nd := g[i]!
    if i > 0 then say "\n"
    say s!"state {i}, {f.sig.sortName nd.t.sort}: {p.str nd.t}\n"
    let arcs := nd.arcs.toList.mergeSort fun a b => a.1 ≤ b.1
    let mut k := 0
    for (m, qs) in arcs do
      say (s!"arc {k} ===> state {m}" ++ String.join (qs.map fun q => s!" ({p.stmt q})").toList ++ "\n")
      k := k + 1

/-! ### Showing modules -/

def showSorts (r : Repl) (f : Flat) : IO Unit := do
  let _ := r
  let g := f.sig
  for m in f.mods do
    for s in m.sorts do
      let some i := g.sortIds.get? s | continue
      let k := g.sortsOfKind (g.kindOf i) |>.toList.drop 1
      let up := (k.filter fun j => j < i && g.leq i j).reverse.map fun j => g.sorts[j]!.name
      let dn := (k.filter fun j => i < j && g.leq j i).reverse.map fun j => g.sorts[j]!.name
      let n := up.length + dn.length
      let w := " ".intercalate
      say (s!"sort {s} ." ++ (if n == 0 then "" else
        s!"\tsubsort{if n > 1 then "s" else ""}" ++ (if dn.isEmpty then "" else " " ++ w dn ++ " <") ++ " " ++ s
          ++ (if up.isEmpty then "" else " < " ++ w up) ++ " .") ++ "\n")

/-- Operator name as it is written in a declaration. -/
def showKinds (r : Repl) (f : Flat) : IO Unit := do
  let _ := r
  let g := f.sig
  for k in [0:g.sorts.size] do
    if g.kindOf k != k then continue
    let ss := (List.range g.sorts.size).filter fun s => s != k && g.kindOf s == k
    if ss.isEmpty then continue
    let maxi := ss.filter fun s => !ss.any fun u => u != s && g.leq s u
    let free := !g.ops.any fun o => o.decls.any fun d => d.rng == k
    say s!"[{",".intercalate (maxi.map g.sortName)}]{if free then " (error free)" else ""}:\n"
    let mut i := 1
    for s in ss do
      say s!"\t{i}\t{g.sortName s}\n"
      i := i + 1
    say "\n"

def declName (n : String) : String := n.replace "`" ""

def attrStr (p : Printer) (o : OpInfo) (d : Decl) (hooks : String) : String := Id.run do
  let mut a : List String := []
  let add (a : List String) (c : Bool) (s : String) := if c then a ++ [s] else a
  a := add a d.ctor "ctor"
  a := add a o.assoc "assoc"
  a := add a o.comm "comm"
  if let some e := o.idTerm then
    let t := p.term e unboundedPrec unboundedPrec none unboundedPrec none true
    let s := (t.run {}).2.out
    a := a ++ [(if !o.leftId then "right " else if !o.rightId then "left " else "") ++ "id: " ++ s]
  a := add a o.idem "idem"
  a := add a o.iter "iter"
  let nums (s : Array Nat) := "(" ++ " ".intercalate (s.map toString).toList ++ ")"
  if let some s := o.strat then a := a ++ ["strat " ++ nums s]
  a := add a o.memo "memo"
  if !o.frozen.isEmpty then a := a ++ ["frozen " ++ nums ((o.frozen.filter (· < o.arity)).map (· + 1))]
  if !o.gather.isEmpty then
    let g := o.gather.map fun x => if x == anyPrec then "&" else if x == o.prec then "E" else "e"
    a := a ++ [s!"prec {o.prec} gather ({" ".intercalate g.toList})"]
  if !o.format.isEmpty then a := a ++ ["format (" ++ " ".intercalate o.format.toList ++ ")"]
  if hooks != "" then a := a ++ ["special (" ++ hooks ++ ")"]
  return if a.isEmpty then "" else " [" ++ " ".intercalate a ++ "]"

/-- `show module` (only what the module itself declares) and `show all`. -/
def showModule (r : Repl) (n : String) (all : Bool) (only : Option String := none) : IO Unit := do
  -- one part of a module, or everything
  let put (part text : String) : IO Unit := match only with
    | none => say ("  " ++ text)
    | some o => if o == part then say text else pure ()
  let f ← flatten n
  let g := f.sig
  let p ← r.printer f
  let codes ← codesNow
  let own := f.mods.back!
  let ms := if all then f.mods else #[own]
  let ps := own.params.map fun (x, t) => s!"{x} :: {t.str}"
  if only.isNone then say s!"{own.key} {own.name}{if ps.isEmpty then "" else "{" ++ ", ".intercalate ps.toList ++ "}"} is\n"
  if !all then
    for (md, e) in own.imports.extract own.nAuto own.imports.size do put "imports" s!"{md} {e.str} .\n"
  let sorts := ms.foldl (fun a m => m.sorts.foldl (fun a s => if a.contains s then a else a.push s) a) #[]
  if !sorts.isEmpty then
    put "sorts" s!"sort{if sorts.size > 1 then "s" else ""} {" ".intercalate sorts.toList} .\n"
  for s in f.mods.foldl (fun a m => a ++ m.sorts) #[] do
    let subs := ms.foldl (fun a m => a ++ (m.subsorts.filter (·.2 == s)).map (·.1)) #[]
    if !subs.isEmpty then
      put "subsorts" s!"subsort{if subs.size > 1 then "s" else ""} {" ".intercalate subs.toList} < {s} .\n"
  -- polymorphic operators come first
  for m in ms do
    for d in m.ops do
      if let some ps := d.attrs.poly then
        let i := ((g.opsByName.getD d.name #[]).map g.op).back?.getD default
        let a := attrStr p { i with decls := #[] } { dom := #[], rng := 0, ctor := d.attrs.ctor } (if d.attrs.special == .none then "" else "...")
        let ps := (ps.qsort fun a b => a != 0 && (b == 0 || a < b)).map toString
        put "ops" s!"op {declName d.name} :{String.join (d.dom.map (" " ++ ·)).toList} -> {d.rng} [poly ({" ".intercalate ps.toList}){if a == "" then "" else " " ++ (a.drop 2).dropRight 1}] .\n"
  let mine : Std.HashSet String := own.ops.foldl (fun h d => h.insert d.name) {}
  for o in g.ops do
    if !o.poly.isEmpty || (o.special matches .sortTest _) then continue
    if !all && !mine.contains o.name then continue
    let n := if o.comm then o.decls.size else o.decls.size
    let mut shown : Array Decl := #[]
    for i in [0:n] do
      let d := o.decls[i]!
      -- skip the mirror images added for commutative operators
      if o.comm && shown.any (fun e => e.dom == d.dom.reverse && e.rng == d.rng) then continue
      if !all && !(own.ops.any fun x => x.name == o.name && x.dom.map (g.sort? ·) == d.dom.map some && g.sort? x.rng == some d.rng) then continue
      shown := shown.push d
      put "ops" s!"op {declName o.name} :{String.join (d.dom.map fun s => " " ++ g.sortName s).toList} -> {g.sortName d.rng}{attrStr p o d (if o.special == .none then "" else "...")} .\n"
  if !all then
    for (x, s) in own.vars do
      put "vars" s!"var {x} : {(g.sort? s).map g.sortName |>.getD s} .\n"
  for k in [StmtKind.mb, .eq, .rl] do
    for m in (if all then #[own] ++ f.mods.pop else ms) do
      for s in m.stmts do
        if s.kind == k then
          match g.compileStmt codes s with
          | .ok q => put (match k with | .mb => "mbs" | .eq => "eqs" | .rl => "rls") s!"{p.stmt { q with nonexec := s.nonexec }}\n"
          | .error e => IO.eprintln s!"Warning: {e}"
  for m in (if all then f.mods else ms) do
    for d in m.strats do put "strats" s!"{Printer.stratDecl d}\n"
  for m in (if all then #[own] ++ f.mods.pop else ms) do
    for d in m.defs do
      match STable.showDef p codes d with
      | .ok s => put "sds" s!"{s}\n"
      | .error e => IO.eprintln s!"Warning: {e}"
  if only.isNone then say s!"{match own.key with | "fmod" => "endfm" | "mod" => "endm" | "fth" => "endfth" | "th" => "endth" | "smod" => "endsm" | k => "end" ++ k}\n"

/-! ### The loop -/

def setCmd (r : Repl) (ts : Array String) : IO Unit := do
  let on := ts.back? == some "on"
  let fl (f : Flags → Flags) : IO Unit := r.w.modify fun w => { w with flags := f w.flags }
  let pr (f : PrintOpts → PrintOpts) : IO Unit := fl fun x => { x with print := f x.print }
  match ts.toList with
  | ["show", "timing", _] => fl ({ · with timing := on })
  | ["show", "stats", _] => fl ({ · with stats := on })
  | ["show", "command", _] => fl ({ · with command := on })
  | ["show", "breakdown", _] => fl ({ · with breakdown := on })
  | ["trace", _] => fl ({ · with trace := on })
  | ["trace", "rewrite", _] => fl ({ · with traceRewrite := on })
  | ["trace", "body", _] => fl ({ · with traceBody := on })
  | ["trace", "substitution", _] => fl ({ · with traceSubst := on })
  | ["trace", "eq", _] | ["trace", "eqs", _] => fl ({ · with traceEq := on })
  | ["trace", "sd", _] | ["trace", "sds", _] => fl ({ · with traceSd := on })
  | ["trace", "rl", _] | ["trace", "rls", _] => fl ({ · with traceRl := on })
  | ["trace", "mb", _] | ["trace", "mbs", _] => fl ({ · with traceMb := on })
  | ["trace", "builtin", _] => fl ({ · with traceBuiltin := on })
  | ["trace", "select", _] => fl ({ · with traceSelect := on })
  | ["clear", "rules", _] => fl ({ · with clearRules := on })
  | "print" :: rest => match rest with
    | ["attribute", _] | ["attr", _] => fl ({ · with attr := on })
    | ["attribute", "newline", _] | ["attr", "newline", _] => fl ({ · with attrNewline := on })
    | ["attribute", "select", _] | ["attr", "select", _] => fl ({ · with attrSelect := on })
    | ["mixfix", _] => pr ({ · with mixfix := on })
    | ["with", "parentheses", _] | ["with", "parens", _] => pr ({ · with parens := on })
    | ["flat", _] => pr ({ · with flat := on })
    | ["with", "aliases", _] => pr ({ · with aliases := on })
    | ["format", _] => pr ({ · with format := on })
    | ["number", _] => pr ({ · with number := on })
    | ["rat", _] | ["rational", _] => pr ({ · with rat := on })
    | ["constants", "with", "sorts", _] => pr ({ · with disambig := on })
    | _ => pure ()
  | [k, m, _] =>
    let mode := match k with
      | "include" | "inc" => "including" | "protect" | "pr" => "protecting" | "extend" | "ex" => "extending" | _ => ""
    if mode != "" then db.modify fun d =>
      let a := d.auto.filter (·.2 != m)
      { d with auto := if on then a.push (mode, m) else a }
  | _ => pure ()

def showCmd (r : Repl) (ts : Array String) : IO Unit := do
  let mod (rest : List String) : IO String := do
    if rest.isEmpty then
      let c := (← db.get).current
      if c == "" then fail "no module"
      return c
    let (e, _) ← parseModExpr #[] rest.toArray 0
    evalMod (← resolveExpr e)
  match ts.toList with
  | "path" :: "labels" :: n :: _ => r.showPath true true (n.toNat?.getD 0)
  | "path" :: "label" :: n :: _ => r.showPath true true (n.toNat?.getD 0)
  | "path" :: "states" :: n :: _ | "path" :: "state" :: n :: _ => r.showPath false false (n.toNat?.getD 0)
  | "path" :: n :: _ => r.showPath false true (n.toNat?.getD 0)
  | "search" :: "graph" :: _ => r.showGraph
  | "modules" :: _ => for n in (← db.get).order do say s!"{((← db.get).mods.get? n).map (·.key) |>.getD "fmod"} {n}\n"
  | "views" :: _ => for (n, _) in (← db.get).views do say s!"view {n}\n"
  | "sorts" :: rest => r.showSorts (← flatten (← mod rest))
  | w@("ops" :: rest) | w@("eqs" :: rest) | w@("mbs" :: rest) | w@("rls" :: rest) | w@("strats" :: rest) | w@("sds" :: rest)
  | w@("vars" :: rest) => r.showModule (← mod rest) (w.head? != some "vars") w.head?
  | "kinds" :: rest => r.showKinds (← flatten (← mod rest))
  | "mod" :: rest | "module" :: rest => r.showModule (← mod rest) false
  | "all" :: rest | "desugared" :: rest => r.showModule (← mod rest) true
  | w => fail s!"show {" ".intercalate w}: not supported"

/-- Commands that this version knows about but does not carry out. -/
def unsupported : List String :=
  ["unify", "irredundant", "variant", "get", "narrow", "vu-narrow", "fvu-narrow", "xg-narrow", "smt-search", "check",
   "erewrite", "erew", "loop", "filtered", "test", "generate", "translate"]

def command (r : Repl) (key : String) (ts : Array String) : IO Unit := do
  match key with
  | "red" | "reduce" => r.reduceCmd ts
  | "rew" | "rewrite" => r.rewriteCmd false ts
  | "frew" | "frewrite" => r.rewriteCmd true ts
  | "search" => r.searchCmd ts
  | "srew" | "srewrite" => r.srewCmd true ts
  | "dsrew" | "dsrewrite" => r.srewCmd false ts
  | "match" => r.matchCmd false ts
  | "xmatch" => r.matchCmd true ts
  | "parse" => r.parseCmd ts
  | "cont" | "continue" => r.contCmd ts
  | "select" =>
    let (e, _) ← parseModExpr #[] ts 0
    let n ← evalMod (← resolveExpr e)
    db.modify fun d => { d with current := n }
  | "set" => r.setCmd ts
  | "show" => r.showCmd ts
  | "print" | "trace" =>
    let upd (ids : List String) : List String := match ts.toList.filter (fun t => t != "attribute" && t != "attr") with
      | "select" :: ns => ids ++ ns
      | "deselect" :: ns => ids.filter fun i => !ns.contains i
      | _ => ids
    r.w.modify fun w => if key == "print" then { w with attrIds := upd w.attrIds } else { w with traceIds := upd w.traceIds }
  | "do" | "break" | "debug" | "resume" | "abort" | "step" | "where" => pure ()
  | k =>
    if unsupported.contains k then fail s!"command {k} is not part of this version"
    else fail s!"unknown command {k}"

def endings : List System.FilePath := [".maude", ".fm", ".obj", ""]

/-- Find a file: next to the current one, in the working directory, in the library. -/
def findFile (r : Repl) (dir : System.FilePath) (name : String) : IO (Option System.FilePath) := do
  for e in endings do
    if r.files.contains (name ++ e.toString) then return some (name ++ e.toString)
  for d in [dir, ("." : System.FilePath)] ++ r.lib.toList do
    for e in endings do
      let p := if name.startsWith "/" then System.FilePath.mk (name ++ e.toString) else d / (name ++ e.toString)
      if ← p.pathExists then
        if !(← p.isDir) then return some p
  return none

def openFile (r : Repl) (p : System.FilePath) : IO Reader :=
  match r.files.get? p.toString with
  | some s => Reader.ofBytes s.toUTF8 p
  | none => Reader.ofFile p

mutual

/-- Read and carry out everything from `src`.  With `lazy`, modules are only
    stored, and processed when they are needed. -/
partial def run (r : Repl) (src : Reader) (lazy : Bool := false) : IO Unit := do
  repeat
    if r.interactive && src.file == "<standard input>" then
      let out ← IO.getStdout
      out.putStr "Maude> "
      out.flush
    if (← r.step src lazy).isNone then break

/-- Read and carry out one module, view or command.  Returns its first token,
    or nothing at the end of the input. -/
partial def step (r : Repl) (src : Reader) (lazy : Bool := false) : IO (Option Tok) := do
  let guarded (line : Nat) (act : IO Unit) : IO Unit := do
    try act catch e =>
      (← IO.getStdout).flush
      IO.eprintln s!"Warning: {src.file}, line {line}: {e}"
  -- tokens up to one that satisfies `stop`
  let collect (first : Array Tok) (stop : Tok → Tok → Bool) : IO (Array Tok) := do
    let mut ts := first
    repeat
      match ← src.next with
      | none => break
      | some t =>
        let last := ts.back?.getD default
        ts := ts.push t
        if stop last t then break
    return ts
  let some t := ← src.next | return none
  let k := t.s
  if k == "." then return some t
  if moduleStarts.contains k then
    let ts ← collect #[t] fun l t => moduleEnds.contains t.s && (l.s.endsWith "." || l.s == "is")
    let name := (ts[1]?.map (·.s)).getD ""
    if r.strict && !(ts.back?.any fun t => moduleEnds.contains t.s) then
      guarded t.line (fail s!"module {name} does not end: `{("end" ++ k).replace "mod" "m"}` is missing")
      return some t
    let old := (← db.get).mods.contains name || (← db.get).pending.contains name
    if old && !lazy then
      dropDerived
      r.w.modify fun w => { w with engs := {}, tables := {}, saved := .none }
      IO.eprintln s!"Advisory: redefining module {name}."
    db.modify fun d => { d with order := if d.order.contains name then d.order else d.order.push name, current := name
                                mods := d.mods.erase name, pending := d.pending.insert name (ts, d.auto) }
    if k == "omod" || k == "oth" then
      IO.eprintln s!"Warning: {src.file}, line {t.line}: object-oriented modules are not part of this version"
      db.modify fun d => { d with pending := d.pending.erase name }
    else if !lazy then guarded t.line do let _ ← getMod name
  else if k == "view" then
    let ts ← collect #[t] fun _ t => t.s == "endv"
    let name := (ts[1]?.map (·.s)).getD ""
    if (← db.get).views.contains name then
      dropDerived
      r.w.modify fun w => { w with engs := {}, tables := {} }
    db.modify fun d => { d with views := d.views.erase name, pendingViews := d.pendingViews.insert name ts }
    if !lazy then guarded t.line do let _ ← getView name
  else if k == "q" || k == "quit" then
    r.quit
    return none
  else if k == "eof" then return none
  else if k == "load" || k == "sload" || k == "in" then
    let ts ← if t.eol then pure #[t] else collect #[t] fun _ t => t.eol
    let name := String.join (strs (ts.extract 1 ts.size)).toList
    let name := if name.startsWith "\"" then (name.drop 1).dropRight 1 else name
    match ← r.findFile src.dir name with
    | some p =>
      if k == "sload" && (← r.w.get).loaded.contains p.toString then pure () else
      r.w.modify fun w => { w with loaded := w.loaded.push p.toString }
      r.run (← r.openFile p)
    | none => guarded t.line (fail s!"unable to locate file: {name}")
  else if ["pwd", "ls", "cd", "pushd", "popd"].contains k then
    if !t.eol then let _ ← collect #[] fun _ t => t.eol
    if k == "pwd" then say ((← IO.currentDir).toString ++ "\n")
  else if k == "(" then
    -- input for a Full Maude style loop: skipped
    let mut depth := 1
    while depth > 0 do
      match ← src.next with
      | none => depth := 0
      | some t => if t.s == "(" then depth := depth + 1 else if t.s == ")" then depth := depth - 1
    IO.eprintln s!"Warning: {src.file}, line {t.line}: no loop state"
  else
    let ts ← collect #[] fun _ t => t.s == "." && t.eol
    if r.strict && ts.back?.map (·.s) != some "." then
      guarded t.line (fail "this command does not end: a space and a period are missing")
      return some t
    let ts := if ts.back?.map (·.s) == some "." then ts.pop else ts
    guarded t.line (r.command k (strs ts))
    (← IO.getStdout).flush
  return some t

end

end Repl
end Maude

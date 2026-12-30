/-
  Strategy expressions: compilation and execution.

  Execution follows `src/StrategyLanguage` of the C++ implementation: a
  queue of processes, each owned by a task that waits for its results.  A
  process runs in small steps, so that solutions come out in the same order
  and with the same numbers of rewrites.  For `search ... using` and for
  model checking the processes are spread over the states of a graph
  (`src/Higher/strategyTransitionGraph.cc`).
-/
import Maude.ModelCheck

namespace Maude

/-! ### Compilation -/

mutual
/-- A compiled expression.  Variables are slots of the context: the variables
    of the definition, followed by those of enclosing `matchrew`s. -/
inductive CS where
  | mk (id : Nat) (src : RStrat) (node : SNode)

inductive SNode where
  | fail | idle
  | all (top : Bool)
  | app (label : String) (top : Bool) (sub : Array (Term × Rhs)) (ss : Array CS)
  | call (sid : Nat) (args : Array Rhs)
  | one (s : CS)
  | star (s : CS)
  | plus (s star : CS)
  | seq (ss : Array CS)
  | union (ss : Array CS)
  | branch (k : Branch) (ss : Array CS)
  | test (place : Nat) (p : Pat) (cs : Array Frag) (nVars : Nat)
  /-- pattern, the same as a right side, and slots with their strategies -/
  | rew (place : Nat) (p : Pat) (r : Rhs) (cs : Array Frag) (nVars : Nat) (subs : Array (Nat × CS))
end

instance : Inhabited SNode := ⟨.fail⟩
instance : Inhabited CS := ⟨.mk 0 .fail .fail⟩

def CS.id : CS → Nat | .mk i _ _ => i
def CS.src : CS → RStrat | .mk _ s _ => s
def CS.node : CS → SNode | .mk _ _ n => n

structure SDef where
  vars : Array Term
  args : Array Pat
  conds : Array Frag
  body : CS
  /-- slots that the body uses -/
  used : Array Nat
  /-- as written, for tracing -/
  shown : String
  deriving Inhabited

/-- The strategies of a module. -/
structure STable where
  f : Flat
  defs : IO.Ref (Array (Array SDef))
  next : IO.Ref Nat

namespace STable

def fresh (t : STable) : IO Nat := t.next.modifyGet fun n => (n, n + 1)

def checkBound (scope : Array Term) (t : Term) (what : String) : IO Unit :=
  for v in t.vars #[] do
    if !scope.contains v then
      if let .var _ n _ _ := v then fail s!"unbound variable {n} in {what}."

/-- Compile a pattern with a condition; the scope grows by their variables. -/
def pattern (g : Sig) (scope : Array Term) (ps : Array Term) (cs : Array SrcFrag) (what : String) :
    IO (Array Term × Array Term × Array Frag) := do
  let nf := g.normalize (fun _ => 0)
  let mut vs := ps.foldl (fun vs p => rawVars (nf p) vs) scope
  for c in cs do
    match c with
    | .eq a b => checkBound vs a what; checkBound vs b what
    | .assign a b => checkBound vs b what; vs := rawVars (nf a) vs
    | .rew a b => checkBound vs a what; vs := rawVars (nf b) vs
    | .sort t _ => checkBound vs t what
  let vs' := vs
  let norm := g.normalize (slotIn vs')
  let frags := cs.map fun f => match f with
    | .eq a b => Frag.eq (Sig.compileRhs (norm a)).1 (Sig.compileRhs (norm b)).1
    | .assign a b => .assign (g.compilePat {} false (norm a)) (Sig.compileRhs (norm b)).1
    | .rew a b => .rew (Sig.compileRhs (norm a)).1 (g.compilePat {} false (norm b))
    | .sort t s => .sort (Sig.compileRhs (norm t)).1 s
  return (vs', ps.map norm, frags)

partial def compile (t : STable) (scope : Array Term) (s : RStrat) : IO CS := do
  let g := t.f.sig
  let value (u : Term) (what : String) : IO Rhs := do
    checkBound scope u what
    return (Sig.compileRhs (g.normalize (slotIn scope) u)).1
  let node : SNode ← match s with
    | .fail => pure .fail
    | .idle => pure .idle
    | .app none top _ _ => pure (.all top)
    | .app (some l) top σ ss =>
      let σ ← σ.mapM fun (x, u) => return (x, ← value u "application strategy substitution")
      pure (.app l top σ (← ss.mapM (t.compile scope)))
    | .call n dom as =>
      let ks (d : Array String) := d.map fun s => (g.sort? s).map g.kindOf
      let some i := t.f.strats.findIdx? fun d => d.name == n && ks d.dom == ks dom | fail s!"no strategy {n}"
      pure (.call i (← as.mapM (value · "strategy call argument")))
    | .one s => pure (.one (← t.compile scope s))
    | .iter s true => pure (.star (← t.compile scope s))
    | .iter s false =>
      let c ← t.compile scope s
      pure (.plus c (.mk (← t.fresh) (.iter s true) (.star c)))
    | .seq ss => pure (.seq (← ss.mapM (t.compile scope)))
    | .union ss => pure (.union (← ss.mapM (t.compile scope)))
    | .branch k ss => pure (.branch k (← ss.mapM (t.compile scope)))
    | .test k p cs =>
      let (vs, ps, frags) ← pattern g scope #[p] cs "the condition of a test strategy"
      pure (.test k (g.compilePat {} false ps[0]!) frags vs.size)
    | .rew k p cs subs =>
      let (vs, ps, frags) ← pattern g scope #[p] cs "the condition of a matchrew strategy"
      let pvs := ps[0]!.vars #[]
      let subs ← subs.mapM fun (x, s) => do
        if !(x matches .var ..) then fail "subpattern is not a variable in matchrew strategy."
        if !pvs.contains x then fail "a variable is not a subterm of the main pattern in matchrew strategy."
        return (slotIn vs x, ← t.compile vs s)
      pure (.rew k (g.compilePat {} false ps[0]!) (Sig.compileRhs ps[0]!).1 frags vs.size subs)
  return .mk (← t.fresh) s node

partial def exprVars (s : RStrat) (acc : Array Term) : Array Term :=
  let frags (cs : Array SrcFrag) (acc : Array Term) := cs.foldl (init := acc) fun acc c => match c with
    | .eq a b | .assign a b | .rew a b => b.vars (a.vars acc)
    | .sort t _ => t.vars acc
  match s with
  | .app _ _ σ ss => ss.foldl (fun acc s => exprVars s acc) (σ.foldl (fun acc (_, u) => u.vars acc) acc)
  | .call _ _ as => as.foldl (fun acc a => a.vars acc) acc
  | .one s | .iter s _ => exprVars s acc
  | .seq ss | .union ss | .branch _ ss => ss.foldl (fun acc s => exprVars s acc) acc
  | .test _ p cs => frags cs (p.vars acc)
  | .rew _ p cs us => us.foldl (fun acc (_, s) => exprVars s acc) (frags cs (p.vars acc))
  | _ => acc

/-- All terms of a strategy. -/
partial def termsOf (s : PStrat) : Array PTerm :=
  let frags (cs : Array PFrag) : Array PTerm := cs.flatMap fun c => match c with
    | .eq a b | .assign a b | .rew a b => #[a, b]
    | .sort t _ => #[t]
  match s with
  | .app _ _ σ ss => σ.flatMap (fun (a, b) => #[a, b]) ++ ss.flatMap termsOf
  | .call _ _ as => as
  | .one s | .iter s _ => termsOf s
  | .seq ss | .union ss | .branch _ ss => ss.flatMap termsOf
  | .test _ p cs => #[p] ++ frags cs
  | .rew _ p cs us => #[p] ++ frags cs ++ us.flatMap fun (x, s) => #[x] ++ termsOf s
  | _ => #[]

def rawStrat (g : Sig) (codes : Std.HashMap String Nat) (s : PStrat) : Except String RStrat := do
  let term (t : PTerm) : Except String Term := g.normalize (fun _ => 0) <$> g.toTerm codes t
  -- report bad terms first, then map
  for t in termsOf s do let _ ← term t
  let term! (t : PTerm) : Term := match term t with | .ok t => t | .error _ => default
  return s.map term! (fun c => match c with
    | .eq a b => .eq (term! a) (term! b) | .assign a b => .assign (term! a) (term! b)
    | .rew a b => .rew (term! a) (term! b) | .sort t s => .sort (term! t) ((g.sort? s).getD 0))

/-- Text of a definition. -/
def showDef (p : Printer) (codes : Std.HashMap String Nat) (d : PDef) : Except String String := do
  let g := p.g
  let nf := g.normalize (fun _ => 0)
  let as ← d.args.mapM fun a => nf <$> g.toTerm codes a
  let body ← rawStrat g codes d.body
  let cs ← d.conds.mapM (frag g codes)
  let head := if as.isEmpty then d.name else d.name ++ "(" ++ ", ".intercalate (as.map p.str).toList ++ ")"
  let l := if d.label == "" then "" else s!"[{d.label}] : "
  return s!"{if cs.isEmpty then "sd" else "csd"} {l}{head} := {p.strat body}"
    ++ (if cs.isEmpty then "" else " if " ++ p.cond cs)
    ++ (let as := (if d.nonexec then ["nonexec"] else []) ++ (if d.metadata == "" then [] else [s!"metadata {d.metadata}"])
        if as.isEmpty then "" else " [" ++ " ".intercalate as ++ "]") ++ " ."
where
  frag (g : Sig) (codes : Std.HashMap String Nat) (c : PFrag) : Except String SrcFrag := do
    let term (t : PTerm) : Except String Term := return g.normalize (fun _ => 0) (← g.toTerm codes t)
    match c with
    | .eq a b => return .eq (← term a) (← term b)
    | .assign a b => return .assign (← term a) (← term b)
    | .rew a b => return .rew (← term a) (← term b)
    | .sort t s => return .sort (← term t) (← g.sort! s)

/-- Compile all strategy definitions of a flat module. -/
def make (f : Flat) : IO STable := do
  let g := f.sig
  let codes ← codesNow
  let t : STable := { f, defs := ← IO.mkRef (Array.replicate f.strats.size #[]), next := ← IO.mkRef 0 }
  let ks (d : Array String) := d.map fun s => (g.sort? s).map g.kindOf
  let p : Printer := { g, opts := {}, vars := f.gram.vars, labels := f.labels }
  for m in #[f.mods.back!] ++ f.mods.pop do
    for d in m.defs do
      if d.nonexec then continue
      let some i := f.strats.findIdx? fun s => s.name == d.name && ks s.dom == ks d.dom | continue
      try
        let args ← liftE (d.args.mapM (g.toTerm codes))
        let cs ← liftE (d.conds.mapM (showDef.frag g codes))
        let (vars, as, conds) ← pattern g #[] args cs "strategy definition"
        let raw ← liftE (rawStrat g codes d.body)
        let body ← t.compile vars raw
        let uses := exprVars raw #[]
        let used := (Array.range vars.size).filter fun i => uses.contains vars[i]!
        let shown := match showDef p codes d with | .ok s => s | .error e => e
        t.defs.modify (·.modify i (·.push { vars, args := as.map (g.compilePat {} false), conds, body, used, shown }))
      catch e => IO.eprintln s!"Warning: in module {m.name}: {e}"
  return t

end STable

/-! ### Positions -/

/-- Where something was matched: positions from the top, the current one and
    the part of its arguments that was left out. -/
structure Place where
  pos : Array (Term × Nat × Nat)
  n : Nat
  ext : Ext
  deriving Inhabited

namespace Eng

def rebuild (e : Eng) (p : Place) (v : Term) : Term := Id.run do
  let mut u := e.plug p.pos[p.n]!.1 p.ext v
  let mut i := p.n
  while i != 0 do
    let (_, q, a) := p.pos[i]!
    u := e.replaceArg p.pos[q]!.1 a u
    i := q
  return u

/-- Visit the positions of a term breadth first. -/
def eachPosition {α : Type} (e : Eng) (t : Term) (deep frozen : Bool)
    (k : Array (Term × Nat × Nat) → Nat → IO (Option α)) : IO (Option α) := do
  let mut pos : Array (Term × Nat × Nat) := #[(t, 0, 0)]
  let mut n := 0
  while n < pos.size do
    if let some r ← k pos n then return some r
    if deep then
      for (a, i) in e.subterms pos[n]!.1 frozen do pos := pos.push (a, n, i)
    n := n + 1
  return none

/-- Matches of a pattern with a condition; `place` as in `Strat.test`. -/
def matches_ {α : Type} (e : Eng) (t : Term) (place : Nat) (p : Pat) (cs : Array Frag) (σ : Subst)
    (k : Subst → Place → IO (Option α)) : IO (Option α) :=
  e.eachPosition t (place == 2) true fun pos n =>
    e.matchTop (place != 0) p pos[n]!.1 σ fun σ ext => do
      e.solve (← IO.mkRef {}) cs 0 σ fun σ => k σ { pos, n, ext }

/-- Ways to apply the rules with a label; conditions are left alone. -/
def labelled {α : Type} (e : Eng) (t : Term) (label : String) (top : Bool) (init : Array (Term × Term))
    (k : Stmt → Subst → Place → IO (Option α)) : IO (Option α) :=
  e.eachPosition t (!top) false fun pos n => do
    let s := pos[n]!.1
    let some o := s.head? | return none
    if o ≥ e.rls.size then return none
    let rs := (e.rls[o]! ++ e.rlsX[o]!).filter (·.label == label)
    let rs := if e.rlsX[o]!.isEmpty then rs else rs.qsort (·.uid < ·.uid)
    for q in rs do
      let σ := q.vars.map fun v => match init.find? (·.1 == v) with | some (_, u) => u | none => unbound
      if (List.range (q.vars.size - q.nBound)).any fun i => isUnbound σ[q.nBound + i]! then continue
      if let some r ← e.matchTop (!top) q.lhs s σ fun σ ext => k q σ { pos, n, ext } then return some r
    return none

/-- One-step rewrites with any rule, at the top only. -/
def topRewrites {α : Type} (e : Eng) (t : Term) (k : Stmt → Term → IO (Option α)) : IO (Option α) := do
  let some o := t.head? | return none
  if o ≥ e.rls.size then return none
  for q in e.rls[o]! do
    let r ← e.matchTop false q.lhs t (Array.replicate q.vars.size unbound) fun σ _ => do
      let vars ← IO.mkRef {}
      e.solve vars q.conds 0 σ fun σ => do
        if let some h := e.hook then h (.rl q) t σ (e.inst σ q.rhs)
        count e.cnt.rl
        k q (← e.reduce (← e.evalNew q.rhs σ vars))
    if r.isSome then return r
  return none

end Eng

/-! ### Execution -/

/-- A rule that is being applied while its condition is solved. -/
structure Applying where
  rule : Stmt
  place : Place
  ss : Array CS
  deriving Inhabited

/-- What a transition between states stands for. -/
inductive Trans where
  | solution
  | rule (q : Stmt)
  | strat (d : StratDecl)
  deriving Inhabited

def Trans.same : Trans → Trans → Bool
  | solution, solution => true
  | rule p, rule q => p.uid == q.uid
  | strat a, strat b => a.name == b.name && a.dom == b.dom
  | _, _ => false

/-- A `matchrew` for one match. -/
structure Rewriting where
  r : Rhs
  subs : Array (Nat × CS)
  σ : Subst
  place : Place
  deriving Inhabited

inductive TaskKind where
  | root
  /-- start, and the stack to come back to when iterating -/
  | branch (start checkpoint : Nat) (k : Branch) (ss : Array CS)
  | call (isOpaque : Option StratDecl)
  | one
  | rewrite (a : Applying) (frag strat : Nat) (σ : Subst)
  /-- one of the subterms of a `subterm` task -/
  | child (parent i : Nat)
  | subterm (r : Rewriting)
  /-- subterms one after the other, for state graphs -/
  | biased (r : Rewriting) (i : Nat)
  deriving Inhabited

structure Task where
  kind : TaskKind
  owner : Option Nat
  /-- what remains to be done with a result -/
  pending : Nat := 0
  ctx : Subst := #[]
  /-- are steps of this task steps of the state graph? -/
  graph : Bool := false
  enclosing : Option Nat := none
  slaves : Nat := 0
  dead : Bool := false
  success : Bool := false
  seen : Std.HashSet (Nat × Nat) := {}
  results : Array (Array Term) := #[]
  terms : Array Term := #[]
  info : Option Nat := none
  deriving Inhabited

inductive ProcKind where
  | dec (dag pending : Nat)
  | all (items : Stream (Stmt × Term)) (i pending : Nat)
  | app (items : Stream (Stmt × Subst × Place)) (i pending : Nat) (ss : Array CS)
  | cond (items : Stream Subst) (i pending : Nat) (a : Applying) (frag strat : Nat)
  | call (items : Stream (SDef × Subst)) (i dag pending sid : Nat) (args : Array Term) (tail : Bool)
  | rew (items : Stream (Subst × Place)) (i pending : Nat) (r : Rhs) (subs : Array (Nat × CS))
  | rest (task last : Nat) (limits idx : Array Nat) (cur : Int)
  deriving Inhabited

structure Proc where
  owner : Nat
  kind : ProcKind
  deriving Inhabited

/-- A state of the graph, or a part of the work for states that several of
    them share. -/
structure Sub where
  hasSol : Bool := false
  queue : Array Proc := #[]
  next : Array Nat := #[]
  arcs : Array (Nat × Array Trans) := #[]
  /-- other substates whose successors belong here, and how many of these
      have been copied -/
  deps : Array (Nat × Nat) := #[]
  nr : Option Nat := none
  dag : Nat := 0
  stack : Nat := 0
  complete : Nat := 0
  deriving Inhabited

def Sub.finished (s : Sub) : Bool := s.queue.isEmpty && s.deps.isEmpty

/-- What prevents a task from doing the same work twice. -/
structure Info where
  parent : Nat
  root : Option Nat
  seen : Std.HashMap (Nat × Nat) Nat := {}
  calls : Std.HashMap (Array Term) Nat := {}
  deriving Inhabited

structure GState where
  subs : Array Sub := #[]
  seen : Array Nat := #[]
  infos : Array Info := #[]
  cur : Nat := 0
  nrNext : Int := 0
  deriving Inhabited

structure Exec where
  e : Eng
  tbl : STable
  dags : IO.Ref (Array Term × Std.HashMap Term Nat)
  /-- stacks of expressions as numbers; 0 is the empty stack -/
  stacks : IO.Ref (Array (CS × Nat) × Std.HashMap (Nat × Nat) Nat)
  tasks : IO.Ref (Array Task)
  /-- processes made by the process that is running -/
  out : IO.Ref (Array Proc)
  sol : IO.Ref (Option Nat)
  gs : IO.Ref GState
  opaques : List String := []
  selfLoops : Bool := false
  /-- report a call: strategy, definition, arguments, subject and values -/
  trace : Option (StratDecl → SDef → Array Term → Term → Subst → IO Unit) := none

namespace Exec

def insert (x : Exec) (t : Term) : IO Nat := x.dags.modifyGet fun (a, m) =>
  match m.get? t with
  | some i => (i, a, m)
  | none => (a.size, a.push t, m.insert t a.size)

def term (x : Exec) (i : Nat) : IO Term := return (← x.dags.get).1[i]!

def push (x : Exec) (st : Nat) (s : CS) : IO Nat := x.stacks.modifyGet fun (a, m) =>
  let key := (st, match s.node with | .call sid #[] => 2 * sid + 1 | _ => 2 * s.id)
  match m.get? key with
  | some i => (i, a, m)
  | none => (a.size, a.push (s, st), m.insert key a.size)

def task (x : Exec) (t : Nat) : IO Task := return (← x.tasks.get)[t]!
def upd (x : Exec) (t : Nat) (f : Task → Task) : IO Unit := x.tasks.modify (·.modify t f)

def newTask (x : Exec) (t : Task) : IO Nat := do
  if let some o := t.owner then x.upd o fun o => { o with slaves := o.slaves + 1 }
  x.tasks.modifyGet fun a => (a.size, a.push t)

/-- A task next to others of `owner`; the context is that of the owner. -/
def child (x : Exec) (owner : Nat) (kind : TaskKind) (pending : Nat) (ctx : Option Subst := none) : IO Nat := do
  let o ← x.task owner
  x.newTask { kind, owner := some owner, pending, ctx := ctx.getD o.ctx, graph := o.graph, enclosing := o.enclosing }

def proc (x : Exec) (owner : Nat) (kind : ProcKind) : IO Unit := do
  x.upd owner fun o => { o with slaves := o.slaves + 1 }
  x.out.modify (·.push { owner, kind })

def dec (x : Exec) (owner dag pending : Nat) : IO Unit := x.proc owner (.dec dag pending)

/-- Has the owner of a process, or a task above it, been given up? -/
partial def isDead (x : Exec) (t : Nat) : IO Bool := do
  let k ← x.task t
  if k.dead then return true
  match k.owner with
  | some o => x.isDead o
  | none => return false

def kill (x : Exec) (t : Nat) : IO Unit := x.upd t fun k => { kind := .root, owner := k.owner, dead := true }

/-- Next item of a stream; its cost is counted now. -/
def item {α : Type} (x : Exec) (s : Stream α) (i : Nat) : IO (Option α) := do
  match s.items[i]? with
  | some (a, c) => x.e.charge c; return some a
  | none => x.e.charge s.tail; return none

/-- Put rewritten subterms back into the subject of a `matchrew`. -/
def putBack (x : Exec) (r : Rewriting) (ts : Array Term) : IO Nat := do
  let σ := (List.range r.subs.size).foldl (fun σ i => σ.set! r.subs[i]!.1 ts[i]!) r.σ
  x.insert (← x.e.reduce (x.e.rebuild r.place (x.e.inst σ r.r)))

def sub (x : Exec) (i : Nat) : IO Sub := return (← x.gs.get).subs[i]!
def updSub (x : Exec) (i : Nat) (f : Sub → Sub) : IO Unit := x.gs.modify fun g => { g with subs := g.subs.modify i f }
def cur (x : Exec) : IO Nat := return (← x.gs.get).cur
def newSub (x : Exec) (s : Sub) : IO Nat := x.gs.modifyGet fun g => (g.subs.size, { g with subs := g.subs.push s })
def addNext (x : Exec) (n : Int) : IO Unit := x.gs.modify fun g => { g with nrNext := g.nrNext + n }

/-- Record of a task, made when it is needed. -/
def infoOf (x : Exec) (t : Nat) : IO Nat := do
  if let some i := (← x.task t).info then return i
  let i ← x.gs.modifyGet fun g =>
    let n := g.infos.size
    let r : Info := { parent := n, root := some t, calls := ({} : Std.HashMap (Array Term) Nat).insert #[] n }
    (n, { g with infos := g.infos.push r })
  x.upd t ({ · with info := some i })
  return i

def info (x : Exec) (i : Nat) : IO Info := return (← x.gs.get).infos[i]!
def link (x : Exec) (i : Nat) (key : Nat × Nat) (s : Nat) : IO Unit :=
  x.gs.modify fun g => { g with infos := g.infos.modify i fun r => { r with seen := r.seen.insert key s } }

def addArc (s : Sub) (to : Nat) (ts : Array Trans) : Sub × Bool :=
  match s.arcs.findIdx? (·.1 == to) with
  | none => ({ s with arcs := s.arcs.push (to, ts) }, !ts.isEmpty)
  | some i =>
    let old := s.arcs[i]!.2
    let new := ts.filter fun t => !old.any t.same
    ({ s with arcs := s.arcs.set! i (to, old ++ new) }, !new.isEmpty)

/-- Copy the new successors found by dependency `d` of substate `i`. -/
def importDep (x : Exec) (i d : Nat) : IO Nat := do
  let s ← x.sub i
  let (o, done) := s.deps[d]!
  let from_ ← x.sub o
  let mut s := s
  let mut new := 0
  for k in [done:from_.next.size] do
    let to := from_.next[k]!
    let (s', c) := addArc s to ((from_.arcs.find? (·.1 == to)).map (·.2) |>.getD #[])
    s := s'
    if c then
      s := { s with next := s.next.push to }
      new := new + 1
  s := { s with hasSol := s.hasSol || from_.hasSol
                deps := if from_.finished then s.deps.eraseIdx! d else s.deps.set! d (o, from_.next.size) }
  let s' := s
  x.updSub i fun _ => s'
  return new

def addDep (x : Exec) (i o : Nat) : IO Nat := do
  x.updSub i fun s => { s with deps := s.deps.push (o, 0) }
  x.importDep i ((← x.sub i).deps.size - 1)

def importAll (x : Exec) (i : Nat) : IO Nat := do
  let mut n := 0
  let mut d := 0
  while d < (← x.sub i).deps.size do
    let before := (← x.sub i).deps.size
    n := n + (← x.importDep i d)
    if (← x.sub i).deps.size == before then d := d + 1
  return n

/-- Returns whether the first dependency was finished. -/
def importFirst (x : Exec) (i : Nat) : IO Bool := do
  let (o, done) := (← x.sub i).deps[0]!
  let from_ ← x.sub o
  let expected := from_.next.size - done
  let actual ← x.importDep i 0
  x.addNext (actual - expected : Int)
  return from_.finished

/-- The loop that stands for a solution, where the path can stay for ever. -/
def selfLoop (x : Exec) (i dag : Nat) : IO Unit := do
  if !x.selfLoops then return
  let s ← x.sub i
  let to ← if s.nr.isNone || !(s.finished && s.next.isEmpty) then
      let nr := (← x.gs.get).seen.size
      let n ← x.newSub { hasSol := true, next := #[nr], arcs := #[(nr, #[.solution])], nr := some nr, dag, complete := dag }
      x.gs.modify fun g => { g with seen := g.seen.push n }
      x.link (← x.infoOf 0) (dag, 0) n
      pure nr
    else pure (s.nr.getD 0)
  x.updSub i fun s => { (addArc s to #[.solution]).1 with next := s.next.push to }
  x.addNext 1

mutual

/-- A member of `owner` is finished. -/
partial def left (x : Exec) (owner : Nat) : IO Unit := do
  x.upd owner fun o => { o with slaves := o.slaves - 1 }
  x.exhausted owner

partial def exhausted (x : Exec) (t : Nat) : IO Unit := do
  let k ← x.task t
  if k.slaves != 0 || k.dead then return
  match k.kind with
  | .root => return
  | .branch start _ b ss =>
    if !k.success then
      match b with
      | .not | .try | .bang => x.resume t start k.pending
      | .orElse => x.resume t start (← x.push k.pending ss[1]!)
      | .cond => x.resume t start (← x.push k.pending ss[2]!)
      | .test => pure ()
  | _ => pure ()
  x.kill t
  if let some o := k.owner then x.left o

/-- A member of `owner` ends with a result. -/
partial def succeeded (x : Exec) (owner dag : Nat) : IO Unit := do
  x.upd owner fun o => { o with slaves := o.slaves - 1 }
  if ← x.success owner dag then x.exhausted owner
  else
    let k ← x.task owner
    x.kill owner
    if let some o := k.owner then x.left o

/-- Hand a result to the owner of task `t`, to go on with `pending`. -/
partial def resume (x : Exec) (t dag pending : Nat) : IO Unit := do
  let k ← x.task t
  let some o := k.owner | return
  if k.graph then
    if !(← x.checkpoint o dag pending) then return
  x.dec o dag pending

/-- Give a result to a task; `false` if the task has ended with it. -/
partial def success (x : Exec) (t dag : Nat) : IO Bool := do
  let k ← x.task t
  match k.kind with
  | .root => x.sol.set (some dag); return true
  | .branch start cp b ss =>
    x.upd t ({ · with success := true })
    match b with
    | .not => return false
    | .test => x.resume t start k.pending; return false
    | .try | .orElse => x.resume t dag k.pending; return true
    | .cond => x.resume t dag (← x.push k.pending ss[1]!); return true
    | .bang =>
      let o := k.owner.getD 0
      let again ← if k.graph then x.checkpoint o dag cp else do
        let w ← x.task o
        if w.seen.contains (dag, cp) then pure false else
          x.upd o fun w => { w with seen := w.seen.insert (dag, cp) }
          pure true
      if again then x.startBranch o dag cp b ss k.pending
      return true
  | .call none => x.resume t dag k.pending; return true
  | .call (some d) => x.commit (k.owner.getD 0) dag k.pending (.strat d); return true
  | .one => x.dec (k.owner.getD 0) dag k.pending; return false
  | .rewrite a frag strat σ =>
    let .rew _ p := a.rule.conds[frag]! | return true
    let u ← x.term dag
    let s ← x.e.collect fun k => x.e.matchP p u σ k
    if !s.items.isEmpty then x.proc (k.owner.getD 0) (.cond s 0 k.pending a (frag+1) (strat+1))
    return true
  | .child p i =>
    let u ← x.term dag
    x.upd p fun q => { q with results := q.results.modify i (·.push u) }
    let q ← x.task p
    if !q.results.any (·.isEmpty) then
      let .subterm r := q.kind | return true
      if q.results.size == 1 then x.resume p (← x.putBack r #[u]) q.pending
      else
        let limits := q.results.map (·.size - 1)
        let n := if limits.size == i + 1 then i else limits.size
        x.proc p (.rest p i limits (Array.replicate limits.size 0) (n - 1))
    return true
  | .subterm _ => return true
  | .biased r i =>
    let u ← x.term dag
    x.upd t fun k => { k with terms := k.terms.set! i u }
    let terms := (← x.task t).terms
    if i + 1 == r.subs.size then x.resume t (← x.putBack r terms) k.pending
    else x.startBiased (k.owner.getD 0) r (i+1) terms k.pending
    return true

partial def startBranch (x : Exec) (owner dag cp : Nat) (b : Branch) (ss : Array CS) (pending : Nat) : IO Unit := do
  let t ← x.child owner (.branch dag cp b ss) pending
  x.dec t dag (← x.push 0 ss[0]!)
  if b == .not || b == .test then x.upd t ({ · with graph := false })

partial def startBiased (x : Exec) (owner : Nat) (r : Rewriting) (i : Nat) (terms : Array Term) (pending : Nat) : IO Unit := do
  let t ← x.child owner (.biased r i) pending (some r.σ)
  x.upd t ({ · with terms, enclosing := some t })
  x.dec t (← x.insert terms[i]!) (← x.push 0 r.subs[i]!.2)

/-- Start a call; `key` identifies the values that the body depends on. -/
partial def startCall (x : Exec) (owner dag sid : Nat) (body : CS) (pending : Nat) (ctx : Subst) (key : Array Term) : IO Unit := do
  let d := x.tbl.f.strats[sid]!
  let t ← x.child owner (.call none) pending (some ctx)
  let k ← x.task t
  let next ← x.push 0 body
  let isOpaque := k.graph && x.opaques.contains d.name
  let mut go := !k.graph || pending != 0 || isOpaque
  if !go then
    let p := (← x.info (← x.infoOf owner)).parent
    let i ← match (← x.info p).calls.get? key with
      | some i => pure i
      | none => x.gs.modifyGet fun g => (g.infos.size, { g with infos :=
          (g.infos.modify p fun r => { r with calls := r.calls.insert key g.infos.size }).push { parent := p, root := none } })
    x.upd t ({ · with info := some i })
    go ← x.checkpoint t dag next
  if go then x.dec t dag next
  if isOpaque then x.upd t ({ · with graph := false, kind := .call (some d) })
  let k ← x.task t
  if k.slaves == 0 && !k.dead then
    x.kill t
    x.upd owner fun o => { o with slaves := o.slaves - 1 }

/-- Go on with the condition of a rule from fragment `frag`. -/
partial def fragments (x : Exec) (owner : Nat) (a : Applying) (frag strat : Nat) (σ : Subst) (pending : Nat) : IO Unit := do
  let e := x.e
  let mut σ := σ
  for i in [frag:a.rule.conds.size] do
    match a.rule.conds[i]! with
    | .rew l _ =>
      let u ← e.evalNew l σ (← IO.mkRef {})
      let t ← x.child owner (.rewrite a i strat σ) pending
      x.upd t ({ · with graph := false })
      x.dec t (← x.insert u) (← x.push 0 a.ss[strat]!)
      return
    | .assign p r =>
      let u ← e.evalNew r σ (← IO.mkRef {})
      let σ' := σ
      let s ← e.collect fun k => e.matchP p u σ' k
      if !s.items.isEmpty then x.proc owner (.cond s 0 pending a (i+1) strat)
      return
    | c =>
      match ← e.solve (← IO.mkRef {}) #[c] 0 σ (fun σ => return some σ) with
      | some σ' => σ := σ'
      | none => return
  let q := a.rule
  if let some h := e.hook then h (.rl q) a.place.pos[a.place.n]!.1 σ (e.inst σ q.rhs)
  Eng.count e.cnt.rl
  let v ← e.evalNew q.rhs σ (← IO.mkRef {})
  x.reached owner (← x.insert (← e.reduce (e.rebuild a.place v))) pending (.rule q)

/-- A step of the system has been made. -/
partial def reached (x : Exec) (owner dag pending : Nat) (t : Trans) : IO Unit := do
  let k ← x.task owner
  if k.graph then x.commit owner dag pending t else x.dec owner dag pending

/-- Carry out one step of an expression; the result is what the process has
    to do afterwards, if it goes on. -/
partial def decompose (x : Exec) (owner dag : Nat) (s : CS) (pending : Nat) : IO (Option Nat) := do
  let e := x.e
  let k ← x.task owner
  match s.node with
  | .fail => return none
  | .idle => return some pending
  | .all top =>
    let u ← x.term dag
    let st ← e.collect fun k => if top then e.topRewrites u fun q v => k (q, v) else e.successors u fun q v => k (q, v)
    x.proc owner (.all st 0 pending)
    return none
  | .app l top σ ss =>
    let u ← x.term dag
    let init ← σ.mapM fun (v, r) => return (v, ← e.evalNew r k.ctx (← IO.mkRef {}))
    let st ← e.collect fun k => e.labelled u l top init fun q σ p => k (q, σ, p)
    x.proc owner (.app st 0 pending ss)
    return none
  | .one a =>
    if k.graph then return some (← x.push pending a)
    let t ← x.child owner .one pending
    x.dec t dag (← x.push 0 a)
    return none
  | .star a =>
    x.dec owner dag pending
    x.iterate k owner dag (← x.push (← x.push pending s) a)
  | .plus a star => x.iterate k owner dag (← x.push (← x.push pending star) a)
  | .seq ss => return some (← ss.foldrM (fun a p => x.push p a) pending)
  | .union ss =>
    for a in ss.pop do x.dec owner dag (← x.push pending a)
    return some (← x.push pending ss.back!)
  | .branch b ss =>
    let cp ← x.push pending s
    x.startBranch owner dag cp b ss pending
    return none
  | .test place p cs n =>
    let σ := k.ctx ++ Array.replicate (n - k.ctx.size) unbound
    match ← e.matches_ (← x.term dag) place p cs σ fun _ _ => return some () with
    | some () => return some pending
    | none => return none
  | .rew place p r cs n subs =>
    let σ := k.ctx ++ Array.replicate (n - k.ctx.size) unbound
    let u ← x.term dag
    let st ← e.collect fun k => e.matches_ u place p cs σ fun σ p => k (σ, p)
    x.proc owner (.rew st 0 pending r subs)
    return none
  | .call sid args =>
    let defs := (← x.tbl.defs.get)[sid]!
    if defs.isEmpty then
      IO.eprintln s!"Advisory: undefined strategy {x.tbl.f.strats[sid]!.name}."
      return none
    let tail := pending == 0 && (k.graph || k.kind matches .call _)
    if args.isEmpty && defs.size == 1 && defs[0]!.conds.isEmpty then
      let d := defs[0]!
      if let some h := x.trace then h x.tbl.f.strats[sid]! d #[] (← x.term dag) #[]
      if tail && !(k.graph && x.opaques.contains x.tbl.f.strats[sid]!.name) then
        let p ← x.push pending d.body
        if k.graph then
          if !(← x.checkpoint owner dag p) then return none
        return some p
      x.startCall owner dag sid d.body pending #[] #[]
      return none
    let as ← args.mapM fun r => do e.evalNew r k.ctx (← IO.mkRef {})
    let st ← e.collect fun k => do
      for d in defs do
        let r ← e.matchArgs d.args as 0 (Array.replicate d.vars.size unbound) fun σ => do
          e.solve (← IO.mkRef {}) d.conds 0 σ fun σ => k (d, σ)
        if r.isSome then return r
      return none
    x.proc owner (.call st 0 dag pending sid as tail)
    return none

partial def iterate (x : Exec) (k : Task) (owner dag pending : Nat) : IO (Option Nat) := do
  if k.graph then
    if !(← x.checkpoint owner dag pending) then return none
  return some pending

/-- Run a process; returns what is left of it. -/
partial def run (x : Exec) (p : Proc) : IO (Option Proc) := do
  let o := p.owner
  match p.kind with
  | .dec dag pending =>
    let k ← x.task o
    if !k.graph then
      if k.seen.contains (dag, pending) then x.left o; return none
      x.upd o fun k => { k with seen := k.seen.insert (dag, pending) }
    if pending == 0 then x.succeeded o dag; return none
    let (s, rest) := (← x.stacks.get).1[pending]!
    match ← x.decompose o dag s rest with
    | some r => return some { p with kind := .dec dag r }
    | none => x.left o; return none
  | .all st i pending =>
    match ← x.item st i with
    | some (q, u) =>
      x.reached o (← x.insert u) pending (.rule q)
      return some { p with kind := .all st (i+1) pending }
    | none => x.left o; return none
  | .app st i pending ss =>
    match ← x.item st i with
    | some (q, σ, place) =>
      if (q.conds.filter (· matches .rew ..)).size == ss.size then
        x.fragments o { rule := q, place, ss } 0 0 σ pending
      return some { p with kind := .app st (i+1) pending ss }
    | none => x.left o; return none
  | .cond st i pending a frag strat =>
    match ← x.item st i with
    | some σ =>
      x.fragments o a frag strat σ pending
      return some { p with kind := .cond st (i+1) pending a frag strat }
    | none => x.left o; return none
  | .rew st i pending r subs =>
    match ← x.item st i with
    | some (σ, place) =>
      let w : Rewriting := { r, subs, σ, place }
      let terms := subs.map fun (v, _) => σ[v]!
      if (← x.task o).graph then x.startBiased o w 0 terms pending
      else
        let t ← x.child o (.subterm w) pending (some σ)
        x.upd t ({ · with results := subs.map fun _ => #[] })
        for j in [0:subs.size] do
          let c ← x.child t (.child t j) 0
          x.dec c (← x.insert terms[j]!) (← x.push 0 subs[j]!.2)
      return some { p with kind := .rew st (i+1) pending r subs }
    | none => x.left o; return none
  | .call st i dag pending sid as tail =>
    match ← x.item st i with
    | some (d, σ) =>
      if let some h := x.trace then h x.tbl.f.strats[sid]! d as (← x.term dag) σ
      let k ← x.task o
      let key := d.used.map (σ[·]!)
      let up : Option (Nat × Bool) ← match k.owner with
        | some w => pure (some (w, (← x.task w).graph))
        | none => pure none
      match up with
      | some (w, false) =>
        if tail && !k.graph then x.startCall w dag sid d.body k.pending σ key
        else x.startCall o dag sid d.body pending σ key
      | _ => x.startCall o dag sid d.body pending σ key
      return some { p with kind := .call st (i+1) dag pending sid as tail }
    | none => x.left o; return none
  | .rest t last limits idx cur =>
    let k ← x.task t
    let .subterm r := k.kind | return none
    let us := (Array.range limits.size).map fun j =>
      k.results[j]![if j == last then limits[j]! else idx[j]!]!
    x.resume t (← x.putBack r us) k.pending
    let n := if limits.size == last + 1 then last else limits.size
    let top : Int := n - 1
    let c := cur.toNat
    let (idx, cur) := if idx[c]! < limits[c]! then (idx.set! c (idx[c]! + 1), top)
      else (idx.set! c 0, if cur - 1 == last then cur - 2 else cur - 1)
    if cur < 0 then x.left o; return none
    return some { p with kind := .rest t last limits idx cur }

-- State graphs

/-- Take the first process of a substate and run it. -/
partial def step (x : Exec) (i : Nat) : IO Unit := do
  let q := (← x.sub i).queue
  let some p := q[0]? | return
  x.updSub i ({ · with queue := q.eraseIdx! 0 })
  let saved ← x.out.modifyGet fun o => (o, #[])
  let left ← x.run p
  let new ← x.out.modifyGet fun o => (o, saved)
  if (← x.cur) == i then
    let q ← ((← x.sub i).queue ++ new ++ left.toArray).filterM fun p => return !(← x.isDead p.owner)
    x.updSub i ({ · with queue := q })

/-- A new state, or an old one, has been reached by a step. -/
partial def commit (x : Exec) (owner dag stack : Nat) (t : Trans) : IO Unit := do
  let i ← x.infoOf owner
  let me ← x.cur
  let arrive (to : Nat) : IO Unit := do
    x.updSub me fun s => { (addArc s to #[t]).1 with next := s.next.push to }
    x.addNext 1
  match (← x.info i).seen.get? (dag, stack) with
  | some s =>
    match (← x.sub s).nr with
    | some nr => arrive nr
    | none => x.addNext (← x.addDep me s)
  | none =>
    -- the whole term, if this is a step in a part of it
    let mut whole := dag
    let mut enc := (← x.task owner).enclosing
    repeat
      let some b := enc | break
      let k ← x.task b
      let .biased r j := k.kind | break
      let u ← x.term whole
      x.upd b fun k => { k with terms := k.terms.set! j u }
      whole ← x.putBack r (← x.task b).terms
      enc ← match k.owner with | some o => pure (← x.task o).enclosing | none => pure none
    let nr := (← x.gs.get).seen.size
    x.upd owner fun o => { o with slaves := o.slaves + 1 }
    let s ← x.newSub { queue := #[{ owner, kind := .dec dag stack }], nr := some nr, dag, stack, complete := whole }
    x.gs.modify fun g => { g with seen := g.seen.push s }
    let mut to := nr
    if stack == 0 && owner != 0 then
      x.gs.modify ({ · with cur := s })
      x.descend
      let c := (← x.gs.get).seen[nr]!
      if (← x.sub c).nr != some nr then
        x.gs.modify fun g => { g with seen := g.seen.pop }
        let c ← x.cur
        to := ((← x.sub c).nr).getD 0
        x.addNext (-((← x.sub c).next.size : Int))
      else
        let c ← x.cur
        let k ← x.sub c
        if (← x.sol.get).isSome && !k.hasSol then
          x.updSub c ({ · with hasSol := true })
          x.selfLoop c whole
          x.sol.set none
        else if k.finished && k.next.isEmpty then
          x.gs.modify fun g => { g with seen := g.seen.extract 0 nr, cur := me }
          return
      x.gs.modify ({ · with cur := me })
    if !(← x.info i).seen.contains (dag, stack) then x.link i (dag, stack) (← x.gs.get).seen[to]!
    arrive to

/-- Simple steps are made at once, since they may lead to a known state. -/
partial def descend (x : Exec) : IO Unit := do
  let i ← x.cur
  repeat
    if (← x.cur) != i || (← x.sol.get).isSome then break
    let some p := (← x.sub i).queue[0]? | break
    let .dec _ pending := p.kind | break
    let node := (← x.stacks.get).1[pending]!.1.node
    let simple := if pending == 0 then p.owner != 0 else
      match node with | .test .. | .fail | .idle => true | _ => false
    if !simple then break
    x.step i

/-- Has this point been reached before?  If so, the known results are used
    and the process that asks must end. -/
partial def checkpoint (x : Exec) (owner dag stack : Nat) : IO Bool := do
  let i ← x.infoOf owner
  let up := (← x.info i).parent
  let i := if stack == 0 then up else i
  let me ← x.cur
  let s ← x.sub me
  let blank := s.next.isEmpty && s.deps.isEmpty && s.queue.isEmpty && (← x.out.get).isEmpty
  match (← x.info i).seen.get? (dag, stack) with
  | some o =>
    if o == me then return false
    match (← x.sub o).nr, s.nr with
    | some there, some here =>
      if blank then
        let a := (← x.gs.get).seen[there]!
        x.updSub me ({ · with queue := #[] })
        let _ ← x.addDep me a
        x.gs.modify fun g => { g with seen := g.seen.set! here a, cur := a }
        x.addNext (← x.sub a).next.size
      else x.addNext (← x.addDep me o)
    | _, _ => x.addNext (← x.addDep me o)
    return false
  | none =>
    if blank then
      if s.nr.isSome then x.updSub me ({ · with dag, stack })
      x.link i (dag, stack) me
      if stack == 0 then
        let _ ← x.success ((← x.info i).root.getD 0) dag
        return false
      return true
    let root := (← x.info i).root.getD owner
    let owner := if stack == 0 then root else owner
    x.upd owner fun o => { o with slaves := o.slaves + 1 }
    let o ← x.newSub { queue := #[{ owner, kind := .dec dag stack }] }
    x.link i (dag, stack) o
    let _ ← x.addDep me o
    return false

end

/-- Substates that depend on each other share their other dependencies. -/
def solveCycle (x : Exec) (cycle : Array Nat) : IO Unit := do
  let mut all : Array (Nat × Nat) := #[]
  for c in cycle do
    for d in (← x.sub c).deps.extract 1 (← x.sub c).deps.size do
      if !all.contains d then all := all.push d
  for c in cycle do
    for d in all do
      if !(← x.sub c).deps.contains d then x.updSub c fun s => { s with deps := s.deps.push d }
  for c in cycle do x.updSub c fun s => { s with deps := s.deps.eraseIdx! 0 }

/-- The successor with the given index of a state, if there is one. -/
partial def nextState (x : Exec) (nr idx : Nat) : IO (Option Nat) := do
  let i := (← x.gs.get).seen[nr]!
  let s ← x.sub i
  if idx < s.next.size then return s.next[idx]?
  x.gs.modify ({ · with cur := i, nrNext := s.next.size })
  x.addNext (← x.importAll i)
  let missing : IO Bool := return (← x.gs.get).nrNext ≤ idx
  let mut stack : Array Nat := #[]
  while ← missing do
    x.sol.set none
    repeat
      let c ← x.cur
      if (← x.sub c).queue.isEmpty || !(← missing) then break
      x.step c
      let c ← x.cur
      if (← x.sol.get).isSome && !(← x.sub c).hasSol then
        x.updSub c ({ · with hasSol := true })
        x.selfLoop c (← x.sub (← x.gs.get).seen[nr]!).complete
    while (← x.sub (← x.cur)).finished && !stack.isEmpty do
      let c := stack.back!
      x.gs.modify ({ · with cur := c })
      stack := stack.pop
      let _ ← x.importFirst c
    if (← missing) && (← x.sub (← x.cur)).queue.isEmpty then
      let c ← x.cur
      let deps := (← x.sub c).deps
      if deps.isEmpty then return none
      let next := deps[0]!.1
      match stack.findIdx? (· == next) with
      | some l => x.solveCycle (stack.extract l stack.size); stack := stack.extract 0 l
      | none => stack := stack.push c
      x.gs.modify ({ · with cur := next })
      x.addNext (← x.importAll next)
    if !(← missing) then
      for k in (List.range stack.size).reverse do
        let c := stack[k]!
        if ← x.importFirst c then
          x.gs.modify ({ · with cur := c })
          stack := stack.pop
  return (← x.sub (← x.gs.get).seen[nr]!).next[idx]?
def make (e : Eng) (tbl : STable) (graph : Bool) (opaques : List String := []) (selfLoops : Bool := false) : IO Exec := do
  return { e, tbl, dags := ← IO.mkRef (#[], {}), stacks := ← IO.mkRef (#[(default, 0)], {})
           tasks := ← IO.mkRef #[{ kind := .root, owner := none, graph }]
           out := ← IO.mkRef #[], sol := ← IO.mkRef none, gs := ← IO.mkRef {}, opaques, selfLoops }

/-- Start from a reduced term; the state graph gets its first state. -/
def begin (x : Exec) (t : Term) (s : CS) (fresh : Bool := false) : IO Proc := do
  -- C++ Maude enters the first term before it is reduced, and so does not
  -- recognize it when it comes back
  if fresh then x.dags.modify fun (a, m) => (a.push t, m)
  let dag ← if fresh then pure 0 else x.insert t
  let stack ← x.push 0 s
  x.upd 0 ({ · with slaves := 1 })
  let p : Proc := { owner := 0, kind := .dec dag stack }
  if (← x.task 0).graph then
    let i ← x.newSub { queue := #[p], nr := some 0, dag, stack, complete := dag }
    x.gs.modify ({ · with seen := #[i] })
    x.link (← x.infoOf 0) (dag, stack) i
  return p

/-- Next solution of `srewrite` (`fair`) or `dsrewrite`. -/
partial def nextSolution (x : Exec) (fair : Bool) (queue : IO.Ref (List Proc × List Proc)) : IO (Option Term) := do
  -- a queue as front and reversed back
  match ← queue.get with
  | ([], []) => return none
  | ([], b) => queue.set (b.reverse, []); x.nextSolution fair queue
  | (p :: f, b) =>
    if ← x.isDead p.owner then queue.set (f, b); return ← x.nextSolution fair queue
    x.out.set #[]
    x.sol.set none
    let left ← x.run p
    let new := (← x.out.get).toList ++ left.toList
    x.out.set #[]
    queue.set (if fair then (f, new.reverse ++ b) else (new ++ f, b))
    match ← x.sol.get with
    | some d => return some (← x.term d)
    | none => x.nextSolution fair queue

end Exec

/-! ### State spaces for the model checker -/

/-- Strategies of the module that is in use; set by the command loop. -/
initialize currentTable : IO.Ref (Option STable) ← IO.mkRef none

def strategySpace (e : Eng) (t : Term) (name : String) (opaques : List String) (full fresh : Bool) : IO (Option Space) := do
  let some tbl ← currentTable.get | return none
  let cands := tbl.f.strats.filter (·.name == name)
  if cands.isEmpty then
    IO.eprintln s!"Warning: no strategy named {name} in scope."
    return none
  let some d := cands.find? (·.dom.isEmpty)
    | IO.eprintln "Warning: the strategy given to modelCheck must not have parameters."
      return none
  if full then
    -- the other treatment of `matchrew` could miss counterexamples
    IO.eprintln "Warning: full-matchrew is not part of this version."
    return none
  let s ← tbl.compile #[] (.call d.name #[] #[])
  let x ← Exec.make e tbl true opaques true
  let _ ← x.begin t s fresh
  let state (i : Nat) : IO Sub := do x.sub (← x.gs.get).seen[i]!
  return some { next := x.nextState
                term := fun i => do x.term (← state i).complete
                label := fun i j => do
                  let ts := (((← state i).arcs.find? (·.1 == j)).map (·.2)).getD #[]
                  if ts.any (· matches .solution) then return .solution
                  match ts[0]? with
                  | some (Trans.rule q) => return if q.label == "" then .unlabeled else .rule q.label
                  | some (Trans.strat d) => return .strat d.name
                  | _ => return .solution }

initialize strategySpaceHook.set strategySpace

/-! ### Search under a strategy -/

inductive Flag where
  | pending | failed | loop | solution
  deriving Inhabited, BEq

structure SearchState where
  parents : Array (Option Nat) := #[none]
  flags : Array Flag := #[.pending]
  /-- terms of solutions already shown -/
  shown : Std.HashSet Nat := {}
  deriving Inhabited

namespace Exec

def isSol (x : Exec) (nr : Nat) : IO Bool := return (← x.sub (← x.gs.get).seen[nr]!).hasSol
def nrStates (x : Exec) : IO Nat := return (← x.gs.get).seen.size
def complete (x : Exec) (nr : Nat) : IO Nat := return (← x.sub (← x.gs.get).seen[nr]!).complete

/-- Can the strategy still succeed from this state? -/
partial def explore (x : Exec) (st : IO.Ref SearchState) (nr : Nat) : IO Flag := do
  let set (f : Flag) : IO Unit := st.modify fun s => { s with flags := s.flags.set! nr f }
  set .loop
  let mut flag := Flag.failed
  let mut i := 0
  while flag != .solution do
    let some n ← x.nextState nr i | break
    i := i + 1
    if n ≥ (← st.get).flags.size then
      st.modify fun s => { s with flags := s.flags.push .pending, parents := s.parents.push none }
    if ← x.isSol nr then flag := .solution
    else
      if (← st.get).flags[n]! == .pending then let _ ← x.explore st n
      match (← st.get).flags[n]! with
      | .solution => flag := .solution
      | .loop => flag := .loop
      | _ => pure ()
  if ← x.isSol nr then flag := .solution
  set flag
  return flag

/-- A state counts if the strategy can go on from it and it was not merged
    with another one. -/
def valid (x : Exec) (st : IO.Ref SearchState) (nr : Nat) : IO Bool := do
  return (← st.get).flags[nr]! != .failed && (← x.sub (← x.gs.get).seen[nr]!).nr == some nr

/-- Visit the states that a search is about, in order, until `k` stops. -/
partial def searchStates (x : Exec) (st : IO.Ref SearchState) (ty : SearchType) (depth : Option Nat)
    (k : Nat → IO Bool) : IO Unit := do
  let new (nr : Nat) : IO Bool := do
    let d ← x.complete nr
    if (← st.get).shown.contains d then return false
    st.modify fun s => { s with shown := s.shown.insert d }
    return true
  if ty == .star then
    if (← x.explore st 0) != .failed then
      let _ ← new 0
      if ← k 0 then return
  let depth := if ty == .one then some 1 else depth
  let full := ty == .bang || ty == .hash
  let mut cur := 0
  let mut level := 0
  let mut firstDeeper := 1
  while cur < (← x.nrStates) do
    if cur == firstDeeper then
      level := level + 1
      firstDeeper := ← x.nrStates
    if let some d := depth then
      if (if full then level > d else level == d) then break
    if (← st.get).flags.size ≤ cur then
      st.modify fun s => { s with flags := s.flags.push .pending, parents := s.parents.push none }
    if (← st.get).flags[cur]! == .pending then let _ ← x.explore st cur
    if !(← x.valid st cur) then
      cur := cur + 1
      continue
    let mut i := 0
    let mut first : Option Nat := none
    let mut returned := false
    repeat
      let some n ← x.nextState cur i | break
      i := i + 1
      if n ≥ (← st.get).flags.size then
        let c := cur
        st.modify fun s => { s with flags := s.flags.push .pending, parents := s.parents.push (some c) }
      if (← st.get).flags[n]! == .pending then let _ ← x.explore st n
      if !(← x.valid st n) then continue
      if (← st.get).parents[n]!.isNone then
        let c := cur
        st.modify fun s => { s with parents := s.parents.set! n (some c) }
      if ty == .bang then
        if ← x.isSol cur then break
      else if ty == .hash then
        if !returned then
          let d ← x.complete n
          match first with
          | none => first := some d
          | some f => if f != d then
              returned := true
              if ← new n then
                if ← k cur then return
      else if ← new n then
        if ← k n then return
    if ty == .bang && (← x.isSol cur) then
      if ← new cur then
        if ← k cur then return
    cur := cur + 1

end Exec
end Maude

/-
  From lists of declarations to a flat signature, and from symbolic
  statements to compiled ones.
-/
import Maude.Syntax

namespace Maude

/-- Name of the sort that stands for a kind, or the sort itself. -/
def bareSort (s : String) : String :=
  if s.startsWith "[" && s.endsWith "]" then (s.drop 1).dropRight 1 else s

/-- Sort or kind with the given name. -/
def Sig.sort? (g : Sig) (s : String) : Option SortId :=
  if s.startsWith "[" then
    let b := bareSort s
    match g.sortIds.get? b with
    | some i => some (g.kindOf i)
    | none => (g.sortIds.get? ((b.splitOn ",").headD "")).map g.kindOf
  else g.sortIds.get? s

def Sig.sort! (g : Sig) (s : String) : Except String SortId :=
  match g.sort? s with
  | some i => .ok i
  | none => .error s!"undeclared sort {s}"

/-- Order the sorts: kinds one after the other, each starting with the kind
    itself and going from larger to smaller sorts. -/
def buildSorts (names : Array String) (subs : Array (String × String)) : Except String Sig := do
  let n := names.size
  let mut ids : Std.HashMap String Nat := {}
  for i in [0:n] do ids := ids.insert names[i]! i
  let find (s : String) : Except String Nat := match ids.get? s with
    | some i => .ok i
    | none => .error s!"undeclared sort {s}"
  let mut below : Array (Array Nat) := Array.replicate n #[]
  let mut above : Array (Array Nat) := Array.replicate n #[]
  for (a, b) in subs do
    let a ← find a
    let b ← find b
    below := below.modify b (·.push a)
    above := above.modify a (·.push b)
  let mut seen : Array Bool := Array.replicate n false
  let mut sorts : Array SortInfo := #[]
  let mut kindSize : Array Nat := #[]
  let mut glob : Array Nat := Array.replicate n 0
  for i in [0:n] do
    if seen[i]! then continue
    let (seen', maxs) := explore below above n i (seen, #[])
    seen := seen'
    -- larger sorts first
    let mut order := maxs
    let mut left := above.map Array.size
    let mut p := 0
    while p < order.size do
      for s in below[order[p]!]! do
        left := left.modify s (· - 1)
        if left[s]! == 0 then order := order.push s
      p := p + 1
    let k := sorts.size
    if order.isEmpty then throw s!"the sorts around {names[i]!} form a cycle"
    sorts := sorts.push { name := "[" ++ names[order[0]!]! ++ "]", kind := k, pos := 0 }
    kindSize := kindSize.push (order.size + 1)
    for j in [0:order.size] do
      glob := glob.set! order[j]! (k + j + 1)
      sorts := sorts.push { name := names[order[j]!]!, kind := k, pos := j + 1 }
      kindSize := kindSize.push 0
  if sorts.size != n + (sorts.filter (·.pos == 0)).size then throw "the sort graph has a cycle"
  let m := sorts.size
  let mut leq : ByteArray := ⟨Array.replicate (m * m) 0⟩
  for i in [0:m] do
    leq := leq.set! (i * m + i) 1
    leq := leq.set! (i * m + sorts[i]!.kind) 1
  -- sorts come after the sorts above them
  let mut byGlob : Array Nat := Array.replicate m n
  for i in [0:n] do byGlob := byGlob.set! glob[i]! i
  for i in [0:m] do
    let s := byGlob[i]!
    if s < n then
      for a in above[s]! do
        let a := glob[a]!
        let k := sorts[i]!.kind
        for b in [k:k + kindSize[k]!] do
          if leq.get! (a * m + b) == 1 then leq := leq.set! (i * m + b) 1
  let mut sortIds : Std.HashMap String SortId := {}
  for i in [0:m] do sortIds := sortIds.insert sorts[i]!.name i
  return { sorts, kindSize, leqTab := leq, sortIds }
where
  /-- Visit a connected component; collects the maximal sorts. -/
  explore (below above : Array (Array Nat)) (fuel i : Nat) (st : Array Bool × Array Nat) : Array Bool × Array Nat :=
    if st.1[i]! then st else
    match fuel with
    | 0 => st
    | fuel + 1 =>
      let st := (st.1.set! i true, st.2)
      let st := below[i]!.foldl (fun st j => explore below above fuel j st) st
      let st := if above[i]!.isEmpty then (st.1, st.2.push i) else st
      above[i]!.foldl (fun st j => explore below above fuel j st) st

/-- Does some result of the operator fit its own argument `i`? -/
def mayAssoc (g : Sig) (o : OpInfo) (i : Nat) : Option Bool :=
  if o.domKind[i]! != o.rngKind then none else
  some (o.decls.any fun d => o.decls.any fun e => g.leq e.rng d.dom[i]!)

/-- Syntax, precedence and gathering pattern. -/
def finishSyntax (g : Sig) (o : OpInfo) (prec : Option Nat) (gather : Array String) : OpInfo := Id.run do
  let ps := splitName o.name
  let holes := (ps.filter (· == .hole)).size
  if holes != o.arity || (ps.size == 1 && o.arity == 0) || ps.isEmpty || (o.arity > 0 && holes == 0) then
    -- prefix syntax only
    if !(o.arity == 0 && ps.size > 1) then return { o with pieces := #[] }
  let left := ps[0]! == .hole
  let right := ps[ps.size-1]! == .hole
  let prec := match prec with
    | some p => p
    | none => if left || right then (if o.arity == 1 then 15 else 41) else 0
  let gather := if gather.size == o.arity then
      gather.map fun s => if s == "&" then anyPrec else if s == "e" then prec - 1 else prec
    else if o.arity == 0 then #[]
    else if o.assoc && left && right && prec > 0 then #[prec - 1, prec]
    else Id.run do
      let mut r := #[]
      for i in [0:ps.size] do
        if ps[i]! == .hole then
          r := r.push (if i == 0 || ps[i-1]! == .hole || i + 1 == ps.size || ps[i+1]! == .hole then prec else anyPrec)
      if left && right && prec > 0 then
        match mayAssoc g o 0, mayAssoc g o (o.arity - 1) with
        | some true, some false => r := r.set! (o.arity - 1) (prec - 1)
        | some false, some true => r := r.set! 0 (prec - 1)
        | _, _ => pure ()
      return r
  return { o with pieces := ps, prec, gather }

/-- Add operators to a signature that has its sorts. -/
def buildOps (g : Sig) (decls : Array OpDecl) : Except String Sig := do
  let mut ops : Array OpInfo := #[]
  let mut attrs : Array Attrs := #[]
  let mut index : Std.HashMap (String × List Nat) OpId := {}
  let mut polys : Array (OpDecl × Array Nat) := #[]
  let mut flat : Array (OpDecl × Array SortId × SortId) := #[]
  for d in decls do
    match d.attrs.poly with
    | some p => polys := polys.push (d, p)
    | none => flat := flat.push (d, ← d.dom.mapM g.sort!, ← g.sort! d.rng)
  -- one instance of each polymorphic operator for each kind
  for (d, p) in polys do
    for k in [0:g.sorts.size] do
      if g.isKind k then
        let at_ (i : Nat) (s : String) := if p.contains i then .ok k else g.sort! s
        let mut dom := #[]
        for i in [0:d.dom.size] do dom := dom.push (← at_ (i+1) d.dom[i]!)
        flat := flat.push (d, dom, ← at_ 0 d.rng)
  for (d, dom, rng) in flat do
    let key := (d.name, (dom.map g.kindOf).toList ++ [g.kindOf rng])
    let decl : Decl := { dom, rng, ctor := d.attrs.ctor }
    let a := d.attrs
    match index.get? key with
    | none =>
      index := index.insert key ops.size
      attrs := attrs.push a
      ops := ops.push { name := d.name, arity := dom.size, decls := #[decl], domKind := dom.map g.kindOf, rngKind := g.kindOf rng, poly := a.poly.getD #[] }
    | some i =>
      ops := ops.modify i fun o => if o.decls.any (fun e => e.dom == dom && e.rng == rng) then o else { o with decls := o.decls.push decl }
      if !a.ditto then attrs := attrs.modify i fun b =>
        { a with
          assoc := a.assoc || b.assoc, comm := a.comm || b.comm, idem := a.idem || b.idem, iter := a.iter || b.iter
          memo := a.memo || b.memo, ctor := a.ctor || b.ctor
          leftId := a.leftId || b.leftId, rightId := a.rightId || b.rightId, idTerm := a.idTerm <|> b.idTerm
          idToks := if a.idToks.isEmpty then b.idToks else a.idToks
          prec := b.prec <|> a.prec, gather := if b.gather.isEmpty then a.gather else b.gather
          strat := a.strat <|> b.strat, frozen := a.frozen <|> b.frozen
          format := if b.format.isEmpty then a.format else b.format
          special := if a.special == .none then b.special else a.special }
  -- sort tests
  if let some b := g.sortIds.get? "Bool" then
    for s in [0:g.sorts.size] do
      if !g.isKind s then
        ops := ops.push { name := "_::" ++ g.sorts[s]!.name, arity := 1, decls := #[{ dom := #[g.kindOf s], rng := b }],
                          domKind := #[g.kindOf s], rngKind := g.kindOf b, special := .sortTest s }
        attrs := attrs.push {}
  let mut byName : Std.HashMap String (Array OpId) := {}
  for i in [0:ops.size] do byName := byName.insert ops[i]!.name ((byName.getD ops[i]!.name #[]).push i)
  let mut g := { g with opsByName := byName }
  for i in [0:ops.size] do
    let o := ops[i]!
    let a := attrs[i]!
    let same := (byName.getD o.name #[]).filter (· != i)
    let std (s : Array Nat) := s == (Array.range o.arity).map (· + 1) ++ #[0]
    let mut o := { o with
      assoc := a.assoc, comm := a.comm, idem := a.idem, iter := a.iter && o.arity == 1, memo := a.memo
      leftId := a.leftId || (a.comm && a.rightId), rightId := a.rightId || (a.comm && a.leftId)
      ctor := a.ctor, strat := a.strat.filter fun s => !std s
      frozen := a.frozen.getD #[], format := a.format
      special := match o.special with | .sortTest s => .sortTest s | _ => a.special
      order := o.arity * 2^20 + i
      adHoc := !same.isEmpty
      domOverloaded := same.any fun j => ops[j]!.domKind == o.domKind
      rngOverloaded := same.any fun j => ops[j]!.rngKind == o.rngKind }
    if o.arity == 2 && !o.assoc && (o.comm || o.idem || a.leftId || a.rightId) || o.assoc then
      if o.comm || o.assoc then
        -- arguments that can change places are treated alike
        let s := o.strat.getD #[]
        let before := s.takeWhile (· == 0)
        o := { o with strat := if s.isEmpty then none else if before.size == s.size then some #[0]
          else if before.isEmpty then none else some #[0, 1, 2, 0] }
    -- the model checker evaluates its arguments itself
    if o.special matches .modelCheck then o := { o with strat := some #[0] }
    match o.special with
    | .sortTest s => o := { o with pieces := #[.hole, .tok "::", .tok g.sorts[s]!.name], prec := 41, gather := #[41] }
    | _ => o := finishSyntax g o a.prec a.gather
    if o.comm then
      -- a commutative operator's declarations apply both ways round
      let mut ds := o.decls
      for d in o.decls do
        let dom := d.dom.reverse
        let known := ds.any (fun e => e.dom == dom && e.rng == d.rng)
        if !known then ds := ds.push { d with dom := dom }
      o := { o with decls := ds }
    if o.arity == 1 || o.arity == 2 then
      let (g', o') := (g, o)
      let k1 := o.domKind[0]!
      let k2 := o.domKind.getD 1 0
      let size := g.kindSize[k1]! * (if o.arity == 2 then g.kindSize[k2]! else 1)
      if size ≤ 40000 then
        o := { o with sortTab := Thunk.mk fun _ => Id.run do
          let mut r := #[]
          for a in g'.sortsOfKind k1 do
            if o'.arity == 1 then r := r.push (g'.computeSort o' #[a])
            else
              for b in g'.sortsOfKind k2 do r := r.push (g'.computeSort o' #[a, b])
          return r }
    g := { g with ops := g.ops.push o }
    match o.special with
    | .sysTrue => g := { g with trueOp := some i }
    | .sysFalse => g := { g with falseOp := some i }
    | .succ => g := { g with succOp := some i }
    | .minus => g := { g with minusOp := some i }
    | .division => g := { g with divOp := some i }
    | .strings => g := { g with strOp := some i }
    | .floats => g := { g with fltOp := some i }
    | .qids "" => g := { g with qidOp := some i }
    | _ => pure ()
  if let some s := g.succOp then
    let zeros := (byName.getD "0" #[]).filter fun z => (g.op z).arity == 0 && (g.op z).rngKind == (g.op s).rngKind
    g := { g with zeroOp := zeros[0]? }
  return g

namespace Sig

/-- The operator that a symbolic reference stands for. -/
def findOp (g : Sig) (name : String) (dom : Array String) (rng : String) : Except String OpId := do
  let cs := g.opsByName.getD name #[]
  if cs.size == 1 && (g.op cs[0]!).arity == dom.size then return cs[0]!
  let ks := dom.map fun s => (g.sort? s).map g.kindOf
  let r := (g.sort? rng).map g.kindOf
  let ok (o : OpId) : Bool :=
    let i := g.op o
    i.arity == dom.size && some i.rngKind == r && (List.range dom.size).all fun j => ks[j]! == some i.domKind[j]!
  let ok' (o : OpId) : Bool :=
    let i := g.op o
    i.arity == dom.size && (List.range dom.size).all fun j => ks[j]! == some i.domKind[j]!
  match cs.find? ok <|> cs.find? ok' with
  | some o => return o
  | none => throw s!"no operator {name} : {" ".intercalate dom.toList} -> {rng}"

/-- Symbolic term to raw term. -/
partial def toTerm (g : Sig) (codes : Std.HashMap String Nat) (t : PTerm) : Except String Term := do
  match t with
  | .var n s => return .var (codes.getD n 0) n (← g.sort! s) 0
  | .op n d r as => return rawApp (← g.findOp n d r) (← as.mapM (g.toTerm codes))
  | .iter n d r k a => return .iter (← g.findOp n d r) k (← g.toTerm codes a) 0 0 false
  | .test t s =>
    let some o := (g.opsByName.getD ("_::" ++ s) #[])[0]? | throw s!"no sort test for {s}"
    return rawApp o #[← g.toTerm codes t]
  | .str s => match g.strTerm s with | some t => return t | none => throw "no strings here"
  | .qid s => match g.qidTerm (codes.getD s 0) s with | some t => return t | none => throw "no quoted identifiers here"
  | .flt f => match g.fltTerm f with | some t => return t | none => throw "no floats here"

/-- Raw term to symbolic term. -/
partial def toP (g : Sig) (t : Term) : PTerm :=
  let sig (o : OpId) := let i := g.op o
    ((i.decls[0]!.dom.map fun s => g.sorts[s]!.name), g.sorts[i.decls[0]!.rng]!.name)
  match t with
  | .var _ n s _ => .var n g.sorts[s]!.name
  | .app o as _ _ _ => match (g.op o).special with
    | .sortTest s => .test (g.toP as[0]!) g.sorts[s]!.name
    | _ => let (d, r) := sig o; .op (g.op o).name d r (as.map g.toP)
  | .iter o n a _ _ _ => let (d, r) := sig o; .iter (g.op o).name d r n (g.toP a)
  | .str _ s _ => .str s
  | .qid _ _ s _ => .qid s
  | .flt _ f _ => .flt f

/-- Can a pattern with this head match terms with other heads? -/
def collapses (g : Sig) (t : Term) : Bool :=
  match t with
  | .app o as _ _ _ =>
    let i := g.op o
    if i.idem then true
    else match i.idTerm with
      | none => false
      | some e =>
        let canVanish (a : Term) : Bool := match a with
          | .var _ _ s _ => g.leq e.sort s
          | _ => a.hasVar && (match a.head? with | some o => (g.op o).idTerm.isSome || (g.op o).idem | none => false)
        (as.filter fun a => !canVanish a).size ≤ 1
  | _ => false

/-- Compile a statement. -/
def compileStmt (g : Sig) (codes : Std.HashMap String Nat) (s : PStmt) : Except String Stmt := do
  let l ← g.toTerm codes s.lhs
  let r ← if s.kind == .mb then pure l else g.toTerm codes s.rhs
  -- variables are numbered in the order of the normal forms
  let nf := g.normalize (fun _ => 0)
  let mut vs := rawVars (nf l) #[]
  let mut raw : Array SrcFrag := #[]
  for c in s.conds do
    let f : SrcFrag ← match c with
      | .eq a b => pure (.eq (← g.toTerm codes a) (← g.toTerm codes b))
      | .assign a b => pure (.assign (← g.toTerm codes a) (← g.toTerm codes b))
      | .rew a b => pure (.rew (← g.toTerm codes a) (← g.toTerm codes b))
      | .sort t s => pure (.sort (← g.toTerm codes t) (← g.sort! s))
    raw := raw.push f
    match f with
    | .assign a _ => vs := rawVars (nf a) vs
    | .rew _ b => vs := rawVars (nf b) vs
    | _ => pure ()
  let nBound := vs.size
  vs := rawVars (nf r) vs
  let vs' := vs
  let norm := g.normalize (slotIn vs')
  let l' := norm l
  let r' := norm r
  let (rhs, nShared) := compileRhs r'
  let conds := raw.map fun f => match f with
    | .eq a b => Frag.eq (compileRhs (norm a)).1 (compileRhs (norm b)).1
    | .assign a b => .assign (g.compilePat {} false (norm a)) (compileRhs (norm b)).1
    | .rew a b => .rew (compileRhs (norm a)).1 (g.compilePat {} false (norm b))
    | .sort t s => .sort (compileRhs (norm t)).1 s
  return { kind := s.kind, label := s.label, vars := vs
           lhs := g.compilePat (occurrences l') (s.kind != .rl && conds.isEmpty) l'
           rhs, nShared, nBound, conds, owise := s.owise, nonexec := s.nonexec || (vs.size > nBound && s.kind != .rl) || vs.size > nBound
           sort := ← if s.kind == .mb then g.sort! s.sort else pure 0
           srcL := l', srcR := r', srcC := raw
           metadata := s.metadata, marks := s.marks
           print := ← s.print.mapM fun is => is.mapM fun i => match i with
             | .inl t => pure (.inl t)
             | .inr v => return .inr (norm (← g.toTerm codes v)) }

/-- Heads of the subjects that a statement can apply to. -/
def headsOf (g : Sig) (t : Term) : Array OpId :=
  match t.head? with
  | some o =>
    if g.collapses t then
      (Array.range g.ops.size).filter fun p => (g.op p).rngKind == (g.op o).rngKind
    else #[o]
  | none => (Array.range g.ops.size).filter fun p => (g.op p).rngKind == g.kindOf t.sort

end Sig
end Maude

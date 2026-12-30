/-
  Mixfix parsing.

  For every position of a token sequence, from right to left, we compute
  all terms that start there (`Item`s: kind, precedence, end and parse
  tree).  Operators whose syntax starts with an argument extend items of
  the same position until nothing new appears, so left recursion is not a
  problem.  One table serves a whole statement: `l = r if c` is split by
  looking which items end just before a separator.
-/
import Maude.Lexer
import Maude.Numeric

namespace Maude

structure Item where
  kind : SortId
  prec : Nat
  stop : Nat
  t : Term
  deriving Inhabited

structure Grammar where
  g : Sig
  /-- declared variables -/
  vars : Std.HashMap String SortId := {}
  /-- mixfix operators that start with a token, by that token -/
  byFirst : Std.HashMap String (Array OpId) := {}
  /-- mixfix operators that start with an argument and a token -/
  bySecond : Std.HashMap String (Array OpId) := {}
  /-- mixfix operators that start with two arguments, by kind -/
  juxt : Array OpId := #[]
  /-- variables declared on the fly, with the position of the declaration:
      their names can be used alone afterwards -/
  otf : Array (String × SortId × Nat) := #[]
  deriving Inhabited

abbrev Table := Array (Array Item)

def anyPrec : Nat := 127
def prefixPrec : Nat := 95

def Grammar.make (g : Sig) (vars : Std.HashMap String SortId) : Grammar := Id.run do
  let mut gr : Grammar := { g, vars }
  for o in [0:g.ops.size] do
    let i := g.op o
    match (i.pieces[0]? : Option Piece), (i.pieces[1]? : Option Piece) with
    | some (.tok t), _ => gr := { gr with byFirst := gr.byFirst.insert t ((gr.byFirst.getD t #[]).push o) }
    | some .hole, some (.tok t) => gr := { gr with bySecond := gr.bySecond.insert t ((gr.bySecond.getD t #[]).push o) }
    | some .hole, some .hole => gr := { gr with juxt := gr.juxt.push o }
    | _, _ => pure ()
  return gr

/-- A term as parsed: sorts are not computed yet. -/
@[inline] def rawApp (o : OpId) (as : Array Term) : Term := .app o as 0 0 false

/-- End of a balanced `{...}` group that opens at `pos`. -/
partial def closeBrace (ts : Array String) (pos : Nat) (depth : Nat := 0) : Option Nat :=
  if pos ≥ ts.size then none else
  match ts[pos]! with
  | "{" => closeBrace ts (pos+1) (depth+1)
  | "}" => if depth == 1 then some (pos+1) else closeBrace ts (pos+1) (depth-1)
  | _ => closeBrace ts (pos+1) depth

/-- Sort names that start with `base` and go on with the `{...}` groups at `pos`. -/
partial def sortsFrom (ts : Array String) (base : String) (pos : Nat) : List (String × Nat) :=
  (base, pos) ::
  if ts[pos]? == some "{" then
    match closeBrace ts pos with
    | some e => sortsFrom ts (base ++ String.join (ts.extract pos e).toList) e
    | none => []
  else []

/-- Sorts and kinds written at `pos`. -/
partial def Grammar.sortsAt (gr : Grammar) (ts : Array String) (pos : Nat) : List (SortId × Nat) :=
  match ts[pos]? with
  | none => []
  | some "[" =>
    match gr.sortsAt ts (pos+1) |>.filterMap fun (s, e) => (skip s e) with
    | [] => []
    | (s, e) :: _ => [(gr.g.kindOf s, e)]
  | some t => (sortsFrom ts t (pos+1)).filterMap fun (n, e) => (gr.g.sortIds.get? n).map (·, e)
where
  skip (s : SortId) (e : Nat) : Option (SortId × Nat) :=
    match ts[e]? with
    | some "]" => some (s, e+1)
    | some "," => (gr.sortsAt ts (e+1)).findSome? fun (_, e) => skip s e
    | _ => none

/-- Name and sort part of an on-the-fly variable `X:Sort`. -/
def splitVar? (t : String) : Option (String × String) :=
  match (t.splitOn ":").reverse with
  | s :: rest@(_ :: _) =>
    let n := ":".intercalate rest.reverse
    if n == "" then none else some (n, s)
  | _ => none

/-- Sorts of an on-the-fly variable at `pos`, with the ends. -/
def Grammar.otfAt (gr : Grammar) (ts : Array String) (pos : Nat) : Option (String × List (SortId × Nat)) := do
  let t ← ts[pos]?
  if t.startsWith "'" then none
  let (n, s) ← splitVar? t
  return (n, if s == "" then
      if ts[pos+1]? == some "[" then gr.sortsAt ts (pos+1) else []
    else (sortsFrom ts s (pos+1)).filterMap fun (n, e) => (gr.g.sortIds.get? n).map (·, e))

/-- Allow bare names for the variables declared on the fly in `ts`. -/
def Grammar.withOtf (gr : Grammar) (ts : Array String) : Grammar :=
  { gr with otf := (List.range ts.size).foldl (init := #[]) fun a pos =>
      match gr.otfAt ts pos with
      | some (n, ss) => ss.foldl (fun a (s, _) => a.push (n, s, pos)) a
      | none => a }

def unescape (s : String) : String := .mk (go s.toList)
where
  go : List Char → List Char
    | [] => []
    | '\\' :: a :: b :: c :: cs =>
      if oct a && oct b && oct c then .ofNat (((a.toNat-48)*64 + (b.toNat-48)*8 + (c.toNat-48)) % 256) :: go cs
      else if oct a && oct b then .ofNat ((a.toNat-48)*8 + (b.toNat-48)) :: go (c :: cs)
      else if oct a then .ofNat (a.toNat-48) :: go (b :: c :: cs)
      else esc a :: go (b :: c :: cs)
    | '\\' :: a :: cs => (if oct a then .ofNat (a.toNat-48) else esc a) :: go cs
    | c :: cs => c :: go cs
  oct (c : Char) : Bool := '0' ≤ c && c ≤ '7'
  esc : Char → Char
    | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | 'a' => .ofNat 7 | 'b' => .ofNat 8
    | 'f' => .ofNat 12 | 'v' => .ofNat 11 | c => c

/-- Contents of a token that is one string literal. -/
def stringLit? (t : String) : Option String :=
  match t.toList with
  | '"' :: cs => match lexString cs [] with
    | some (s, []) => some (unescape (.mk s.dropLast))
    | _ => none
  | _ => none

namespace Grammar

/-- Literals: numbers, floats, strings, quoted identifiers. -/
def literals (gr : Grammar) (codes : Std.HashMap String Nat) (t : String) : Array Term := Id.run do
  let g := gr.g
  let mut r := #[]
  let nat (n : Nat) : Option Term := do
    let z ← g.zeroOp
    if n == 0 then some (rawApp z #[]) else some (.iter (← g.succOp) n (rawApp z #[]) 0 0 false)
  let int (s : String) : Option Term := do
    if s.startsWith "-" then
      let n ← (s.drop 1).toNat?
      if n == 0 then none else some (rawApp (← g.minusOp) #[← nat n])
    else nat (← s.toNat?)
  let c := t.get 0
  if g.succOp.isSome && (c.isDigit || c == '-') then
    match t.splitOn "/" with
    | [a] => if a != "0" && !a.contains '_' then if let some n := int a then r := r.push n
    | [a, b] =>
      if let some d := g.divOp then
        if !a.contains '_' && !b.contains '_' then
          if let (some n, some m) := (int a, b.toNat?.bind nat) then
            if b.toNat! != 0 then r := r.push (rawApp d #[n, m])
    | _ => pure ()
  if g.fltOp.isSome && looksLikeFloat t then
    if let some f := stringToFloat? t then
      if let some t := g.fltTerm f then r := r.push t
  if g.strOp.isSome && c == '"' then
    if let some s := stringLit? t then
      if let some t := g.strTerm s then r := r.push t
  if g.qidOp.isSome && c == '\'' && t.length > 1 then
    let n := t.drop 1
    if let some t := g.qidTerm (codes.getD n 0) n then r := r.push t
  return r

def termKind (gr : Grammar) (t : Term) : SortId :=
  match t with
  | .var _ _ s _ => gr.g.kindOf s
  | _ => match t.head? with
    | some o => (gr.g.op o).rngKind
    | none => 0

/-- Match the remaining pieces of an operator's syntax. -/
partial def restOf (gr : Grammar) (ts : Array String) (tab : Table) (o : OpId) (info : OpInfo)
    (i a pos : Nat) (args : Array Term) (acc : Array (Nat × Array Term)) : Array (Nat × Array Term) :=
  match info.pieces[i]? with
  | none => acc.push (pos, args)
  | some (.tok t) => if ts[pos]? == some t then gr.restOf ts tab o info (i+1) a (pos+1) args acc else acc
  | some .hole =>
    if pos ≥ ts.size then acc else
    tab[pos]!.foldl (init := acc) fun acc it =>
      if it.kind == info.domKind[a]! && it.prec ≤ info.gather[a]! then
        gr.restOf ts tab o info (i+1) (a+1) it.stop (args.push it.t) acc
      else acc

/-- Arguments of the prefix form `f(...)`; `pos` is after a `(` or `,`. -/
partial def prefixArgs (gr : Grammar) (ts : Array String) (tab : Table) (info : OpInfo)
    (pos : Nat) (args : Array Term) (acc : Array (Nat × Array Term)) : Array (Nat × Array Term) :=
  if pos ≥ ts.size then acc else
  let k := info.domKind[if info.assoc then 0 else args.size]!
  tab[pos]!.foldl (init := acc) fun acc it =>
    if it.kind != k || it.prec > prefixPrec then acc else
    let args := args.push it.t
    let more := info.assoc || args.size < info.arity
    match ts[it.stop]? with
    | some "," => if more then gr.prefixArgs ts tab info (it.stop+1) args acc else acc
    | some ")" => if args.size == info.arity || (info.assoc && args.size ≥ 2) then acc.push (it.stop+1, args) else acc
    | _ => acc

/-- All terms that start at `pos`, given the table for later positions. -/
partial def itemsAt (gr : Grammar) (codes : Std.HashMap String Nat) (ts : Array String) (tab : Table)
    (pos : Nat) : Array Item := Id.run do
  let g := gr.g
  let mut its : Array Item := #[]
  let mut seen : Std.HashSet Nat := {}
  let width := ts.size + 1
  let key (it : Item) : Nat := (it.kind * width + it.stop) * 256 + it.prec
  let t := ts[pos]!
  let mut new : Array Item := #[]
  -- variables
  if let some s := gr.vars.get? t then
    new := new.push { kind := g.kindOf s, prec := 0, stop := pos+1, t := .var (codes.getD t 0) t s 0 }
  for (n, s, p) in gr.otf do
    if n == t && p < pos then
      new := new.push { kind := g.kindOf s, prec := 0, stop := pos+1, t := .var (codes.getD t 0) t s 0 }
  if let some (n, ss) := gr.otfAt ts pos then
    for (s, e) in ss do
      new := new.push { kind := g.kindOf s, prec := 0, stop := e, t := .var (codes.getD n 0) n s 0 }
  -- constants and prefix forms
  for o in g.opsByName.getD t #[] do
    let info := g.op o
    if info.arity == 0 then
      if info.pieces.isEmpty then new := new.push { kind := info.rngKind, prec := 0, stop := pos+1, t := rawApp o #[] }
    else if ts[pos+1]? == some "(" then
      for (e, as) in gr.prefixArgs ts tab info (pos+2) #[] #[] do
        let u := if info.iter then Term.iter o 1 as[0]! 0 0 false else rawApp o as
        new := new.push { kind := info.rngKind, prec := 0, stop := e, t := u }
  -- literals
  for u in gr.literals codes t do
    new := new.push { kind := gr.termKind u, prec := 0, stop := pos+1, t := u }
  -- f^n(t)
  if ts[pos+1]? == some "(" then
    if let some i := t.revPosOf '^' then
      let n := t.extract (t.next i) t.endPos
      let f := t.extract 0 i
      if let some n := n.toNat? then
        if n > 0 then
          for o in g.opsByName.getD f #[] do
            let info := g.op o
            if info.iter then
              for (e, as) in gr.prefixArgs ts tab info (pos+2) #[] #[] do
                new := new.push { kind := info.rngKind, prec := 0, stop := e, t := .iter o n as[0]! 0 0 false }
  -- parentheses, possibly with a sort
  if t == "(" && pos + 1 < ts.size then
    for it in tab[pos+1]! do
      if ts[it.stop]? == some ")" then
        new := new.push { it with prec := 0, stop := it.stop+1 }
        if let some d := ts[it.stop+1]? then
          if d.startsWith "." then
            let ss := if d == "." then gr.sortsAt ts (it.stop+2)
              else (sortsFrom ts (d.drop 1) (it.stop+2)).filterMap fun (n, e) => (g.sortIds.get? n).map (·, e)
            for (s, e) in ss do
              if g.kindOf s == it.kind then new := new.push { it with prec := 0, stop := e }
  -- mixfix operators that start with a token
  for o in gr.byFirst.getD t #[] do
    let info := g.op o
    for (e, as) in gr.restOf ts tab o info 1 0 (pos+1) #[] #[] do
      let u := if info.iter then Term.iter o 1 as[0]! 0 0 false else rawApp o as
      new := new.push { kind := info.rngKind, prec := info.prec, stop := e, t := u }
  for it in new do
    if !seen.contains (key it) then
      seen := seen.insert (key it)
      its := its.push it
  -- operators that start with an argument
  let mut i := 0
  while i < its.size do
    let it := its[i]!
    i := i + 1
    if it.stop ≥ ts.size then continue
    let t := ts[it.stop]!
    let mut more : Array Item := #[]
    for (os, p) in [(gr.bySecond.getD t #[], 2), (gr.juxt, 1)] do
      for o in os do
        let info := g.op o
        if info.domKind[0]! == it.kind && it.prec ≤ info.gather[0]! then
          for (e, as) in gr.restOf ts tab o info p 1 (if p == 2 then it.stop+1 else it.stop) #[it.t] #[] do
            let u := if info.iter then Term.iter o 1 as[0]! 0 0 false else rawApp o as
            more := more.push { kind := info.rngKind, prec := info.prec, stop := e, t := u }
    -- sort tests
    if t == "::" && it.prec ≤ 95 then
      for (s, e) in gr.sortsAt ts (it.stop+1) do
        if g.kindOf s == it.kind then
          if let some o := (g.opsByName.getD ("_::" ++ g.sorts[s]!.name) #[])[0]? then
            more := more.push { kind := (g.op o).rngKind, prec := 0, stop := e, t := rawApp o #[it.t] }
    for n in more do
      if !seen.contains (key n) then
        seen := seen.insert (key n)
        its := its.push n
  return its

def table (gr : Grammar) (codes : Std.HashMap String Nat) (ts : Array String) : Table := Id.run do
  let mut tab : Table := Array.replicate ts.size #[]
  for i in [0:ts.size] do
    let pos := ts.size - 1 - i
    tab := tab.set! pos (gr.itemsAt codes ts tab pos)
  return tab

end Grammar

/-- Give sorts to a raw term and put it in normal form modulo axioms.
    `slots` numbers the variables. -/
partial def Sig.normalize (g : Sig) (slots : Term → Nat) (t : Term) : Term :=
  match t with
  | .var c n s _ => .var c n s (slots t)
  | .app o as _ _ _ => g.mkApp o (as.map (g.normalize slots))
  | .iter o n a _ _ _ => g.mkIter o n (g.normalize slots a)
  | t => t

/-- A term as the user wrote it, for printing: arguments of commutative
    operators are sorted and identities removed, but nested applications of
    associative operators are kept. -/
partial def Sig.tidy (g : Sig) (t : Term) : Term :=
  match t with
  | .app o as _ _ _ =>
    let info := g.op o
    let as := as.map g.tidy
    if info.assoc then
      let as := if info.comm then (as.toList.mergeSort fun a b => g.cmp a b != .gt).toArray else as
      let n := as.size
      let as' := if info.idTerm.isNone then as else (as.zipIdx.filter fun (a, i) =>
        !(isId info a && (info.comm || (info.leftId && info.rightId) || (info.leftId && i + 1 < n) || (info.rightId && i > 0)))).map (·.1)
      g.mkFlat o as'
    else g.mkApp o as
  | .iter o n a _ _ _ => g.mkIter o n (g.tidy a)
  | t => t

/-- Slot of a variable in a list. -/
def slotIn (vs : Array Term) (t : Term) : Nat := (vs.findIdx? (· == t)).getD 0

/-- Variables of a raw term, in order. -/
partial def rawVars (t : Term) (acc : Array Term) : Array Term := t.vars acc

end Maude

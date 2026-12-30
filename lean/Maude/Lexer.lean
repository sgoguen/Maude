/-
  Tokens.  Input is a sequence of bytes, kept as characters 0-255, and is
  read line by line so that the REPL can answer as soon as a command ends.
-/
import Maude.Term

namespace Maude

structure Tok where
  s : String
  line : Nat
  /-- last token on its line -/
  eol : Bool := false
  deriving Inhabited, Repr

/-- Lexer state between lines: the depth of parentheses in a block comment. -/
structure LexState where
  comment : Nat := 0
  line : Nat := 0
  deriving Inhabited

def isSpecialChar (c : Char) : Bool :=
  c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' || c == ','

def isBlank (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- Skip inside a block comment; returns the depth and the rest of the line. -/
def skipComment : List Char → Nat → Nat × List Char
  | cs, 0 => (0, cs)
  | [], n => (n, [])
  | '`' :: _ :: cs, n => skipComment cs n
  | '(' :: cs, n => skipComment cs (n + 1)
  | ')' :: cs, n + 1 => skipComment cs n
  | _ :: cs, n => skipComment cs n

/-- The rest of a string literal after its opening quote, or `none`. -/
def lexString : List Char → List Char → Option (List Char × List Char)
  | '"' :: cs, acc => some (('"' :: acc).reverse, cs)
  | '\\' :: c :: cs, acc => lexString cs (c :: '\\' :: acc)
  | c :: cs, acc => lexString cs (c :: acc)
  | [], _ => none

/-- An identifier: ordinary characters, back-quoted special characters and
    embedded strings. -/
partial def lexIdent : List Char → List Char → List Char × List Char
  | '`' :: c :: cs, acc =>
    if isSpecialChar c || c == '`' || c == '_' then lexIdent cs (c :: '`' :: acc)
    else lexIdent (c :: cs) ('`' :: acc)
  | '"' :: cs, acc => match lexString cs ['"'] with
    | some (s, cs) => lexIdent cs (s.reverse ++ acc)
    | none => lexIdent cs ('"' :: acc)
  | c :: cs, acc =>
    if isSpecialChar c || isBlank c then (acc.reverse, c :: cs) else lexIdent cs (c :: acc)
  | [], acc => (acc.reverse, [])

partial def lexLineAux (line : Nat) : List Char → Array Tok → Array Tok × Nat
  | [], acc => (acc, 0)
  | c :: cs, acc =>
    if isBlank c then lexLineAux line cs acc
    else if isSpecialChar c then lexLineAux line cs (acc.push { s := c.toString, line })
    else
      let comment := match c, cs with
        | '*', '*' :: '*' :: r | '-', '-' :: '-' :: r => some r
        | _, _ => none
      match comment with
      | some r =>
        match r.dropWhile isBlank with
        | '(' :: r =>
          let (n, r) := skipComment r 1
          if n == 0 then lexLineAux line r acc else (acc, n)
        | _ => (acc, 0)
      | none =>
        let (id, r) := lexIdent (c :: cs) []
        lexLineAux line r (acc.push { s := .mk id, line })

/-- Tokens of one line. -/
def lexLine (st : LexState) (l : String) : Array Tok × LexState :=
  let line := st.line + 1
  let (n, cs) := skipComment l.toList st.comment
  if n != 0 then (#[], { comment := n, line }) else
  let (ts, n) := lexLineAux line cs #[]
  let ts := if ts.isEmpty then ts else ts.modify (ts.size - 1) fun t => { t with eol := true }
  (ts, { comment := n, line })

/-- Give codes to names in the order in which they are read. -/
def internTok (t : Tok) : BaseIO Unit := do
  let _ ← intern t.s
  if t.s.startsWith "'" then
    let _ ← intern (t.s.drop 1)

/-- Lex a whole string (used by `tokenize` and tests). -/
def lexAll (s : String) : Array Tok := Id.run do
  let mut st : LexState := {}
  let mut r := #[]
  for l in s.splitOn "\n" do
    let (ts, st') := lexLine st l
    st := st'
    r := r ++ ts
  return r

/-- Split a back-quoted name into the pieces of its mixfix syntax. -/
def splitName (name : String) : Array Piece := Id.run do
  let mut r : Array Piece := #[]
  let mut cur : List Char := []
  let mut str := false
  let mut cs := name.toList
  let flush (r : Array Piece) (cur : List Char) : Array Piece :=
    if cur.isEmpty then r else r.push (.tok (.mk cur.reverse))
  repeat
    match cs with
    | [] => break
    | '\\' :: c :: rest =>
      if str then cur := c :: '\\' :: cur; cs := rest
      else cur := '\\' :: cur; cs := c :: rest
    | '"' :: rest => str := !str; cur := '"' :: cur; cs := rest
    | c :: rest =>
      if str then cur := c :: cur; cs := rest
      else if c == '`' then
        match rest with
        | d :: rest' =>
          if isSpecialChar d then
            r := (flush r cur).push (.tok d.toString); cur := []; cs := rest'
          else r := flush r cur; cur := []; cs := rest
        | [] => cs := rest
      else if c == '_' then r := (flush r cur).push .hole; cur := []; cs := rest
      else cur := c :: cur; cs := rest
  return flush r cur

/-- One back-quoted name for a sequence of tokens. -/
def joinName (ts : Array String) : String := Id.run do
  if ts.size == 1 && !(ts[0]!.length == 1 && isSpecialChar (ts[0]!.get 0)) then return ts[0]!
  let mut r := ""
  let mut needBQ := false
  for t in ts do
    let c := t.get 0
    if isSpecialChar c then needBQ := true
    else if c == '_' || c == '`' then needBQ := false
    if needBQ then r := r.push '`'
    r := r ++ t
    let last := t.back
    needBQ := last != '_' && !isSpecialChar last
    if isSpecialChar c then needBQ := false
  return r

end Maude

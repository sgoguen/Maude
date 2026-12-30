/-
  Built-in operations on numbers, floats, strings and quoted identifiers.

  `Builtin.apply` returns `none` when the operator has nothing to say about
  its arguments, in which case the user's equations are tried.  Strings are
  sequences of bytes, kept as characters 0-255, as in the C++ version.
-/
import Maude.Term

namespace Maude

/-! ### Floats -/

/-- Decimal digits of the integer nearest to `n/d` (ties to even). -/
def roundDiv (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- The exact value of a finite float as a fraction. -/
def floatToRat (f : Float) : Int × Nat :=
  let b := f.toBits.toNat
  let neg := b / 2^63 == 1
  let e : Nat := b / 2^52 % 2048
  let m := b % 2^52
  let (m, e) : Nat × Int := if e == 0 then (m, (-1074 : Int)) else (m + 2^52, Int.ofNat e - 1075)
  let (n, d) := if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
  let g := Nat.gcd n d
  let (n, d) := if n == 0 then (0, 1) else (n / g, d / g)
  (if neg then -(n : Int) else n, d)

/-- Nearest float to a fraction (ties to even), or rounded towards zero. -/
def ratToFloat (n : Int) (d : Nat) (towardZero : Bool := false) : Float :=
  let a := n.natAbs
  let neg := n < 0
  if a == 0 then 0.0 else
  -- choose k with 2^52 ≤ a/d * 2^(-k) < 2^53
  let k0 : Int := (Nat.log2 a : Int) - (Nat.log2 d : Int) - 52
  let scaled (k : Int) : Nat × Nat := if k ≥ 0 then (a, d * 2 ^ k.toNat) else (a * 2 ^ (-k).toNat, d)
  let k0 := let (x, y) := scaled k0; if x / y < 2^52 then k0 - 1 else k0
  let k := if k0 < -1074 then -1074 else k0
  let (x, y) := scaled k
  let m := if towardZero then x / y else roundDiv x y
  let (m, k) := if m == 2^53 then (2^52, k + 1) else (m, k)
  let sign := if neg then 2^63 else 0
  if k > 971 then .ofBits (.ofNat (sign + 2047 * 2^52)) else
  let bits := if m < 2^52 then m else (k + 1075).toNat * 2^52 + (m - 2^52)
  .ofBits (.ofNat (sign + bits))

/-- `n` significant decimal digits of a positive fraction, and the position
    of the decimal point relative to the first digit. -/
def decimalDigits (a d : Nat) (n : Nat) : String × Int := Id.run do
  -- estimate the exponent, then correct it
  let mut e : Int := ((Nat.log2 a : Int) - (Nat.log2 d : Int)) * 30103 / 100000
  let scaled (e : Int) : Nat × Nat := if e ≥ 0 then (a, d * 10 ^ e.toNat) else (a * 10 ^ (-e).toNat, d)
  repeat
    let (x, y) := scaled e
    if x < y then e := e - 1
    else if x ≥ 10 * y then e := e + 1
    else break
  let (x, y) := scaled (e - (n : Int) + 1)
  let r := roundDiv x y
  if r ≥ 10 ^ n then return (toString (r / 10), e + 2)
  return (toString r, e + 1)

def floatToString (f : Float) : String := Id.run do
  if f.isNaN then return "NaN"
  if f.isInf then return if f < 0 then "-Infinity" else "Infinity"
  if f == 0 then return "0.0"
  let (n, d) := floatToRat f
  let (ds, pt) := decimalDigits n.natAbs d 17
  let mut cs := ds.toList
  let mut tail := cs.drop 1
  while tail.length > 1 && tail.getLast? == some '0' do tail := tail.dropLast
  cs := cs.take 1 ++ ['.'] ++ tail
  let e := pt - 1
  let ex := if e == 0 then "" else if e > 0 then s!"e+{e}" else s!"e{e}"
  return (if f < 0 then "-" else "") ++ String.mk cs ++ ex

def looksLikeFloat (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with | '+' :: r | '-' :: r => r | _ => cs
  if String.mk cs == "Infinity" then true else
  let a := cs.takeWhile Char.isDigit
  let r := cs.dropWhile Char.isDigit
  let (dot, b, r) := match r with
    | '.' :: r => (true, r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    | _ => (false, [], r)
  if a.isEmpty && b.isEmpty then false else
  match r with
  | [] => dot
  | c :: r => if c != 'e' && c != 'E' then false else
    let r := match r with | '+' :: r | '-' :: r => r | _ => r
    !r.isEmpty && r.all Char.isDigit

def stringToFloat? (s : String) : Option Float := Id.run do
  if !looksLikeFloat s then return none
  let cs := s.toList
  let (neg, cs) := match cs with | '+' :: r => (false, r) | '-' :: r => (true, r) | _ => (false, cs)
  if String.mk cs == "Infinity" then return some (if neg then -1.0/0.0 else 1.0/0.0)
  let dig (l : List Char) : Nat := l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  let a := cs.takeWhile Char.isDigit
  let r := cs.dropWhile Char.isDigit
  let (b, r) := match r with
    | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    | _ => ([], r)
  let e : Int := match r with
    | _ :: '-' :: r => -(dig r : Int)
    | _ :: '+' :: r => dig r
    | _ :: r => dig r
    | [] => 0
  let m := dig (a ++ b)
  let e := e - b.length
  if m == 0 then return some (if neg then -0.0 else 0.0)
  if e > 400 then return some (if neg then -1.0/0.0 else 1.0/0.0)
  if e < -1200 - (b.length : Int) then return some 0.0
  let f := if e ≥ 0 then ratToFloat (m * 10 ^ e.toNat) 1 else ratToFloat m (10 ^ (-e).toNat)
  return some (if neg then -f else f)

/-! ### Integers -/

/-- Bitwise operation on integers in two's complement. -/
def bitOp (f : Bool → Bool → Bool) (a b : Int) : Int :=
  let n := Nat.max (Nat.log2 a.natAbs) (Nat.log2 b.natAbs) + 2
  let m := 2 ^ n
  let enc (x : Int) : Nat := (x % (m : Int)).toNat
  let r := Nat.bitwise f (enc a) (enc b)
  if r ≥ m / 2 then (r : Int) - m else r

def digitVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 55)
  else none

def parseBase? (s : List Char) (base : Nat) : Option Nat :=
  if s.isEmpty then none else
  s.foldlM (fun n c => match digitVal? c with
    | some d => if d < base then some (n * base + d) else none
    | none => none) 0

def showBase (n : Nat) (base : Nat) : String := String.mk (Nat.toDigits base n)

partial def powMod (b e m : Nat) : Nat :=
  if e == 0 then 1 % m
  else
    let h := powMod (b * b % m) (e / 2) m
    if e % 2 == 1 then h * b % m else h

namespace Builtin

def number1 (op : String) (a : Int) : Option Int :=
  match op with
  | "-" => if a > 0 then none else some (-a)
  | "~" => some (-a - 1)
  | "abs" => some a.natAbs
  | _ => none

def number2 (op : String) (a b : Int) : Option (Sum Int Bool) :=
  match op with
  | "+" => some (.inl (a + b))
  | "-" => some (.inl (a - b))
  | "*" => some (.inl (a * b))
  | "sd" => some (.inl (a - b).natAbs)
  | "quo" => if b == 0 then none else some (.inl (a.tdiv b))
  | "rem" => if b == 0 then none else some (.inl (a.tmod b))
  | "^" =>
    if b < 0 then none
    else if a == 0 || a == 1 then some (.inl (if b == 0 then 1 else a))
    else if a == -1 then some (.inl (if b % 2 == 0 then 1 else -1))
    else if b ≥ 2^40 then none else some (.inl (a ^ b.toNat))
  | "<<" => if b < 0 then none else if a == 0 then some (.inl 0) else if b ≥ 2^40 then none else some (.inl (a * 2 ^ b.toNat))
  | ">>" =>
    if b < 0 then none
    else if b > Nat.log2 a.natAbs + 1 then some (.inl (if a < 0 then -1 else 0))
    else some (.inl (Int.fdiv a (2 ^ b.toNat)))
  | "gcd" => some (.inl (Nat.gcd a.natAbs b.natAbs))
  | "lcm" => some (.inl (Nat.lcm a.natAbs b.natAbs))
  | "min" => some (.inl (min a b))
  | "max" => some (.inl (max a b))
  | "&" => some (.inl (bitOp (· && ·) a b))
  | "|" => some (.inl (bitOp (· || ·) a b))
  | "xor" => some (.inl (bitOp (· != ·) a b))
  | "<" => some (.inr (a < b))
  | "<=" => some (.inr (a ≤ b))
  | ">" => some (.inr (a > b))
  | ">=" => some (.inr (a ≥ b))
  | "divides" => if a == 0 then none else some (.inr (b % a == 0))
  | _ => none

/-- An AC operator folds all its numeric arguments in one step. -/
def numberAC (g : Sig) (o : OpId) (op : String) (as : Array Term) : Option Term := do
  let mut acc : Option Int := none
  let mut used := 0
  let mut rest := #[]
  for a in as do
    match g.intOf? a with
    | some n =>
      used := used + 1
      match acc with
      | none => acc := some n
      | some m => match number2 op m n with
        | some (.inl r) => acc := some r
        | _ => none
    | none => rest := rest.push a
  if used < 2 then none else
  let r ← g.intTerm (← acc)
  if rest.isEmpty then some r else some (g.mkApp o (rest.push r))

def fmod (a b : Float) : Float :=
  if b.isInf then a else
  let (n, d) := floatToRat a
  let (m, e) := floatToRat b
  -- a = n/d, b = m/e
  let r := (n * e).tmod (m * d)
  if r == 0 then (if a < 0 then -0.0 else 0.0) else ratToFloat r (d * e)

def float1 (op : String) (a : Float) : Option Float :=
  match op with
  | "-" => some (-a)
  | "abs" => some a.abs
  | "floor" => some a.floor
  | "ceiling" => some a.ceil
  | "sqrt" => some a.sqrt
  | "exp" => some a.exp
  | "log" => if a < 0 then none else some a.log
  | "sin" => some a.sin
  | "cos" => some a.cos
  | "tan" => some a.tan
  | "asin" => if a < -1 || a > 1 then none else some a.asin
  | "acos" => if a < -1 || a > 1 then none else some a.acos
  | "atan" => some a.atan
  | _ => none

def float2 (op : String) (a b : Float) : Option (Sum Float Bool) :=
  match op with
  | "+" => some (.inl (a + b))
  | "-" => some (.inl (a - b))
  | "*" => some (.inl (a * b))
  | "/" => if b == 0 then none else some (.inl (a / b))
  | "rem" => if b == 0 || a.isInf then none else some (.inl (fmod a b))
  | "^" =>
    if a == 0 && b < 0 then none
    else if a < 0 && a.isFinite && b != b.floor then none
    else some (.inl (Float.pow a b))
  | "atan" => some (.inl (if a.isInf && b.isInf then
      Float.atan2 (if a < 0 then -1 else 1) (if b < 0 then -1 else 1) else Float.atan2 a b))
  | "min" => some (.inl (if a < b then a else b))
  | "max" => some (.inl (if a < b then b else a))
  | "<" => some (.inr (a < b))
  | "<=" => some (.inr (a ≤ b))
  | ">" => some (.inr (a > b))
  | ">=" => some (.inr (a ≥ b))
  | _ => none

def isSpaceB (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- `strncmp`-like search for `p` in `s` from position `i`. -/
def findFrom (s p : Array Char) (i : Nat) : Option Nat :=
  if p.isEmpty then if i ≤ s.size then some i else none else
  (List.range (s.size + 1 - p.size)).find? fun j =>
    i ≤ j && (List.range p.size).all fun k => s[j+k]! == p[k]!

def rfindFrom (s p : Array Char) (i : Nat) : Option Nat :=
  if p.isEmpty then some (min i s.size) else
  if p.size > s.size then none else
  (List.range (min i (s.size - p.size) + 1)).reverse.find? fun j =>
    (List.range p.size).all fun k => s[j+k]! == p[k]!

def charPred (op : String) (c : Char) : Option Bool :=
  let n := c.toNat
  let graph := 33 ≤ n && n ≤ 126
  match op with
  | "cntrl" => some (n < 32 || n == 127)
  | "print" => some (32 ≤ n && n ≤ 126)
  | "space" => some (isSpaceB c)
  | "blank" => some (n == 32 || n == 9)
  | "graph" => some graph
  | "punct" => some (graph && !c.isAlphanum)
  | "alnum" => some c.isAlphanum
  | "alpha" => some c.isAlpha
  | "isupper" => some c.isUpper
  | "islower" => some c.isLower
  | "digit" => some c.isDigit
  | "xdigit" => some (match digitVal? c with | some d => d < 16 | none => false)
  | _ => none

def ratOfString? (s : String) (base : Nat) : Option (Int × Nat) := do
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | _ => (false, cs)
  let num := cs.takeWhile (· != '/')
  let n ← parseBase? num base
  let d ← match cs.dropWhile (· != '/') with
    | [] => some 1
    | _ :: r => parseBase? r base
  if d == 0 then none else
  some (if neg then -(n : Int) else n, d)

def stringOp (g : Sig) (op : String) (as : Array Term) : Option Term := do
  match as.toList with
  | [.str _ s _] =>
    let cs := s.toList
    match op with
    | "float" => g.fltTerm (← stringToFloat? s)
    | "length" => g.natTerm s.length
    | "ascii" => match cs with | [c] => g.natTerm c.toNat | _ => none
    | "upperCase" => g.strTerm (s.map Char.toUpper)
    | "lowerCase" => g.strTerm (s.map Char.toLower)
    | "ltrim" => g.strTerm (.mk (cs.dropWhile isSpaceB))
    | "rtrim" => g.strTerm (.mk (cs.reverse.dropWhile isSpaceB).reverse)
    | "trim" => g.strTerm (.mk ((cs.dropWhile isSpaceB).reverse.dropWhile isSpaceB).reverse)
    | _ => match cs with | [c] => g.boolTerm (← charPred op c) | _ => none
  | [.str _ s _, .str _ t _] =>
    match op with
    | "+" => g.strTerm (s ++ t)
    | "<" => g.boolTerm (s < t)
    | ">" => g.boolTerm (t < s)
    | "<=" => g.boolTerm (!(t < s))
    | ">=" => g.boolTerm (!(s < t))
    | "startsWith" => g.boolTerm (t.toList.isPrefixOf s.toList)
    | "endsWith" => g.boolTerm (t.toList.isSuffixOf s.toList)
    | _ => none
  | [.str _ s _, b] =>
    if op != "rat" then none else
    let b ← g.natOf? b
    if b < 2 || b > 36 then none else
    -- a fraction in lowest terms; reduction to it is not a separate step
    let (n, d) ← ratOfString? s b
    if d == 1 then g.intTerm n else
    if n == 0 then g.natTerm 0 else
    let o ← g.divOp
    some (g.mkRaw o #[← g.intTerm n, ← g.natTerm d])
  | [.str _ s _, a, b] =>
    let n ← g.natOf? b
    let cs := s.toList
    match op, a with
    | "substr", a => g.strTerm (.mk ((cs.drop (← g.natOf? a)).take n))
    | _, .str _ p _ =>
      let r ← match op with
        | "find" => some (findFrom cs.toArray p.toList.toArray n)
        | "rfind" => some (rfindFrom cs.toArray p.toList.toArray n)
        | _ => none
      match r with
      | some i => g.natTerm i
      | none =>
        let o ← (← g.opsByName.get? "notFound")[0]?
        some (g.mkRaw o #[] true)
    | _, _ => none
  | [.flt _ f _] => if op == "string" then g.strTerm (floatToString f) else none
  | [.flt _ f _, n] =>
    if op != "decFloat" then none else
    let n ← g.natOf? n
    let o ← (← g.opsByName.get? "<_`,_`,_>")[0]?
    let mk (s : Int) (d : String) (p : Int) : Option Term := do
      some (g.mkRaw o #[← g.intTerm s, ← g.strTerm d, ← g.intTerm p])
    if f.isNaN then none
    else if f.isInf then mk (if f < 0 then -1 else 1) "Infinity" 0
    else if f == 0 then mk 0 (.mk (List.replicate n '0')) 0
    else
      let (a, d) := floatToRat f
      if n == 0 then
        let (_, p) := decimalDigits a.natAbs d 1
        mk (if f < 0 then -1 else 1) "" p
      else
        let (ds, p) := decimalDigits a.natAbs d (min n 1074)
        mk (if f < 0 then -1 else 1) ds p
  | [t, b] =>
    if op != "string" then none else
    let b ← g.natOf? b
    if b < 2 || b > 36 then none else
    let (n, d) ← g.ratOf? t
    let s := (if n < 0 then "-" else "") ++ showBase n.natAbs b
    g.strTerm (if d == 1 then s else s ++ "/" ++ showBase d b)
  | [t] =>
    if op != "char" then none else
    let n ← g.natOf? t
    if n > 255 then none else g.strTerm (String.singleton (.ofNat n))
  | _ => none

def floatOp (g : Sig) (op : String) (as : Array Term) : Option Term := do
  match as.toList with
  | [.flt _ a _] =>
    if op == "rat" then
      if !a.isFinite then none else
      let (n, d) := floatToRat a
      g.ratTerm n d
    else
      let r ← float1 op a
      if r.isNaN then none else g.fltTerm r
  | [.flt _ a _, .flt _ b _] =>
    match ← float2 op a b with
    | .inl r => if r.isNaN then none else g.fltTerm r
    | .inr b => g.boolTerm b
  | [t] =>
    if op != "float" then none else
    let (n, d) ← g.ratOf? t
    g.fltTerm (ratToFloat n d true)
  | _ => none

def apply (g : Sig) (o : OpId) (sp : Special) (as : Array Term) : Option Term := do
  match sp with
  | .minus => g.intTerm (← number1 "-" (← g.intOf? as[0]!))
  | .number op =>
    if (g.op o).assoc then numberAC g o op as
    else if as.size == 1 then g.intTerm (← number1 op (← g.intOf? as[0]!))
    else if as.size == 2 then
      match ← number2 op (← g.intOf? as[0]!) (← g.intOf? as[1]!) with
      | .inl r => g.intTerm r
      | .inr b => g.boolTerm b
    else if as.size == 3 && op == "modExp" then
      let a ← g.natOf? as[0]!
      let b ← g.natOf? as[1]!
      let c ← g.natOf? as[2]!
      if c == 0 then none else g.natTerm (powMod (a % c) b c)
    else none
  | .division =>
    let n ← g.intOf? as[0]!
    let d ← g.natOf? as[1]!
    if d == 0 || n == 0 then none
    else if d != 1 && Nat.gcd n.natAbs d == 1 then none
    else g.ratTerm n d
  | .floatOp op => floatOp g op as
  | .stringOp op => stringOp g op as
  | _ => none

end Builtin
end Maude

import Js.Number.Decimal
import Js.Number.FloatOps
import Js.Number.StringToNumber

/-! BigInt's arithmetic (6.1.6.2), over `Int`.

A BigInt is a mathematical integer, so most of 6.1.6.2 is `Int`'s own
arithmetic and needs no definition here: `add`, `subtract`, `multiply`,
`unaryMinus`, `equal`, and `lessThan` are `+`, `-`, `*`, `-`, `==`, and
`<`. What is here is the rest: the operations that can refuse (`none` is
the `RangeError`), the bitwise ones, which are two's complement of
unbounded width and which core `Int` does not have, the two conversions
with strings, the wrap to a fixed width, and the comparison with a Number,
which is exact — on the mathematical values, never by rounding the BigInt
to a double.

Nothing here throws or allocates: turning a `none` into the error is the
evaluator's. -/

namespace Js.BigInt

open Float.Model.UnpackedFloat (Sign)

/-! ## The operations that can refuse -/

/-- BigInt::divide: the quotient truncated toward zero. A zero divisor is
the `RangeError`. -/
def divide? (x y : Int) : Option Int :=
  if y == 0 then none else some (x.tdiv y)

/-- BigInt::remainder: the sign is the dividend's. A zero divisor is the
`RangeError`. -/
def remainder? (x y : Int) : Option Int :=
  if y == 0 then none else some (x.tmod y)

/-- BigInt::exponentiate. A negative exponent is the `RangeError`; `0n ** 0n`
is `1n`. -/
def exponentiate? (base exponent : Int) : Option Int :=
  if exponent < 0 then none else some (base ^ exponent.toNat)

/-! ## Shifts -/

/-- BigInt::leftShift: `x × 2^y`, floored when `y` is negative — which is
an arithmetic right shift, so `-5n << -1n` is `-3n`. -/
def leftShift (x y : Int) : Int :=
  if y < 0 then x.fdiv (2 ^ (-y).toNat) else x * 2 ^ y.toNat

/-- BigInt::signedRightShift. There is no unsigned one: `>>>` on a BigInt
is a `TypeError`. -/
def signedRightShift (x y : Int) : Int := leftShift x (-y)

/-! ## Bitwise operations

Two's complement of unbounded width: a negative `x` is `~n` for the
natural `n = -x - 1`, with infinitely many leading ones. Each operation is
then a case split on the signs and De Morgan, down to the three `Nat`
operations. -/

/-- BigInt::bitwiseNOT: `-x - 1`. -/
def bitwiseNot (x : Int) : Int := -x - 1

/-- The natural whose complement a negative integer is. -/
private def complementOf (x : Int) : Nat := (-x - 1).toNat

/-- The integer whose two's complement is all ones above the natural `n`'s
complemented bits: `~n`. -/
private def ofComplement (n : Nat) : Int := -(n : Int) - 1

/-- `a AND NOT b` on naturals. -/
private def andNot (a b : Nat) : Nat := a - (a &&& b)

/-- BigInt::bitwiseAND. -/
def bitwiseAnd (x y : Int) : Int :=
  if x ≥ 0 then
    if y ≥ 0 then ((x.toNat &&& y.toNat : Nat) : Int)
    else (andNot x.toNat (complementOf y) : Nat)
  else
    if y ≥ 0 then (andNot y.toNat (complementOf x) : Nat)
    else ofComplement (complementOf x ||| complementOf y)

/-- BigInt::bitwiseOR. -/
def bitwiseOr (x y : Int) : Int :=
  if x ≥ 0 then
    if y ≥ 0 then ((x.toNat ||| y.toNat : Nat) : Int)
    else ofComplement (andNot (complementOf y) x.toNat)
  else
    if y ≥ 0 then ofComplement (andNot (complementOf x) y.toNat)
    else ofComplement (complementOf x &&& complementOf y)

/-- BigInt::bitwiseXOR. -/
def bitwiseXor (x y : Int) : Int :=
  if x ≥ 0 then
    if y ≥ 0 then ((x.toNat ^^^ y.toNat : Nat) : Int)
    else ofComplement (x.toNat ^^^ complementOf y)
  else
    if y ≥ 0 then ofComplement (complementOf x ^^^ y.toNat)
    else ((complementOf x ^^^ complementOf y : Nat) : Int)

/-! ## A fixed width -/

/-- `BigInt.asUintN`: the residue modulo `2^bits`. A non-negative `x`
already below `2^bits` is itself, which is decided from its bit length so
that a width like `2^53 - 1` — which ToIndex allows — never builds
`2^bits`. -/
def asUintN (bits : Nat) (x : Int) : Int :=
  if x ≥ 0 && bits > x.natAbs.log2 then x else x.emod (2 ^ bits)

/-- `BigInt.asIntN`: the residue modulo `2^bits` in `[-2^(bits-1), 2^(bits-1))`.
Zero bits leave only `0n`, and an `x` the width already holds is itself,
decided from its bit length for the reason `asUintN`'s is. -/
def asIntN (bits : Nat) (x : Int) : Int :=
  if bits == 0 then 0
  else if bits > x.natAbs.log2 + 1 then x
  else
    let m := x.emod (2 ^ bits)
    if m ≥ 2 ^ (bits - 1) then m - 2 ^ bits else m

/-! ## Strings -/

/-- BigInt::toString in a radix from 2 to 36: lowercase digits, a `-` for a
negative, and no suffix — the `n` is the literal's, not the value's. -/
def toRadixString (x : Int) (radix : Nat := 10) : String :=
  if x < 0 then "-" ++ Number.Decimal.natToStringBase radix x.natAbs
  else Number.Decimal.natToStringBase radix x.toNat

/-- A whole character list as digits below `base`, at least one of them. -/
private def allDigits? (base : Nat) (l : List Char) : Option Nat :=
  match Number.digitsPrefix base l with
  | (value, count, []) => if count == 0 then none else some value
  | _ => none

/-- StringToBigInt (7.1.14): white space at either end is dropped, and
what is left is nothing (which is `0n`), decimal digits with an optional
sign, or a `0x`, `0o`, or `0b` literal, which takes no sign. No numeric
separators, no `n` suffix, no decimal point, no exponent: each of those is
`none`, which `BigInt("…")` reports as a `SyntaxError` and `==` as
`false`. -/
def ofString? (s : String) : Option Int :=
  match Number.trimChars s.toList with
  | [] => some 0
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (allDigits? 16 rest).map Int.ofNat
  | '0' :: 'o' :: rest | '0' :: 'O' :: rest => (allDigits? 8 rest).map Int.ofNat
  | '0' :: 'b' :: rest | '0' :: 'B' :: rest => (allDigits? 2 rest).map Int.ofNat
  | '-' :: rest => (allDigits? 10 rest).map fun n => -(n : Int)
  | '+' :: rest => (allDigits? 10 rest).map Int.ofNat
  | rest => (allDigits? 10 rest).map Int.ofNat

/-! ## Against a Number

A finite double is `±m × 2^e` exactly, so a BigInt and a Number compare as
the integers `x × 2^(-e)` and `±m` when `e` is negative and `x` and
`±m × 2^e` otherwise. Rounding the BigInt to a double instead would call
`2n ** 53n + 1n` equal to `2 ** 53`. -/

/-- A mantissa with its sign. -/
private def signed : Sign → Nat → Int
  | .positive, m => m
  | .negative, m => -(m : Int)

/-- A BigInt against a Number as mathematical values: `none` for a NaN,
which is unordered with everything. -/
def compareNumber? (x : Int) (y : Float) : Option Ordering :=
  match y.toModel.unpack with
  | .notANumber => none
  | .infinity .positive => some .lt
  | .infinity .negative => some .gt
  | .zero _ => some (compare x 0)
  | .finite s m e _ =>
    if e ≥ 0 then some (compare x (signed s m * 2 ^ e.toNat))
    else some (compare (x * 2 ^ (-e).toNat) (signed s m))

/-- BigInt::equal against a Number (7.2.13 steps 12–13): the same
mathematical value. A NaN and the infinities equal no BigInt. -/
def equalsNumber (x : Int) (y : Float) : Bool := compareNumber? x y == some .eq

/-- NumberToBigInt (21.2.1.1.1): an integral Number's value, and `none` —
the `RangeError` — for a NaN, an infinity, and a Number with a fraction. -/
def ofNumber? (y : Float) : Option Int :=
  match y.toModel.unpack with
  | .zero _ => some 0
  | .finite s m e _ =>
    if e ≥ 0 then some (signed s m * 2 ^ e.toNat)
    else if m % 2 ^ (-e).toNat == 0 then some (signed s (m / 2 ^ (-e).toNat))
    else none
  | _ => none

end Js.BigInt

import Js.BigInt

/-! BigInt's arithmetic over `Int` (#168).

Each case is a value the specification's text or test262 pins. The
bitwise cases are checked against the identities two's complement
satisfies, since core `Int` has no operation to compare with. -/

open Js.BigInt

/-! ## Division, remainder, exponentiation -/

-- Truncated toward zero, and the remainder takes the dividend's sign.
#guard divide? 7 2 == some 3 && divide? (-7) 2 == some (-3) && divide? 7 (-2) == some (-3)
#guard remainder? 7 2 == some 1 && remainder? (-7) 2 == some (-1) && remainder? 7 (-2) == some 1
#guard divide? 1 0 == none && remainder? 1 0 == none
#guard exponentiate? 2 10 == some 1024 && exponentiate? 0 0 == some 1
#guard exponentiate? (-2) 3 == some (-8)
#guard exponentiate? 2 (-1) == none

/-! ## Shifts -/

#guard leftShift 5 2 == 20 && leftShift (-5) 2 == -20
-- A negative count shifts right, flooring: an arithmetic shift.
#guard leftShift 5 (-1) == 2 && leftShift (-5) (-1) == -3
#guard signedRightShift 5 1 == 2 && signedRightShift (-5) 1 == -3 && signedRightShift (-1) 100 == -1
#guard signedRightShift 5 (-2) == 20

/-! ## Bitwise -/

#guard bitwiseNot 0 == -1 && bitwiseNot (-1) == 0 && bitwiseNot 5 == -6
#guard bitwiseAnd 12 10 == 8 && bitwiseOr 12 10 == 14 && bitwiseXor 12 10 == 6
#guard bitwiseAnd (-1) 255 == 255 && bitwiseAnd 255 (-1) == 255
#guard bitwiseAnd (-6) 3 == 2 && bitwiseAnd (-6) (-4) == -8
#guard bitwiseOr (-6) 3 == -5 && bitwiseOr 3 (-6) == -5 && bitwiseOr (-6) (-4) == -2
#guard bitwiseXor 5 (-1) == -6 && bitwiseXor (-1) 5 == -6 && bitwiseXor (-6) (-4) == 6

/-- The integers a bitwise identity is checked over. -/
private def sample : List Int := [-1000000007, -256, -17, -6, -4, -1, 0, 1, 3, 5, 255, 256, 1 <<< 70]

private def pairs : List (Int × Int) := sample.flatMap fun x => sample.map fun y => (x, y)

-- De Morgan, `x ^ y = (x | y) - (x & y)`, and `x + y = (x ^ y) + 2(x & y)`.
#guard pairs.all fun (x, y) => bitwiseNot (bitwiseAnd x y) == bitwiseOr (bitwiseNot x) (bitwiseNot y)
#guard pairs.all fun (x, y) => bitwiseXor x y == bitwiseOr x y - bitwiseAnd x y
#guard pairs.all fun (x, y) => x + y == bitwiseXor x y + 2 * bitwiseAnd x y
#guard pairs.all fun (x, y) => bitwiseAnd x y == bitwiseAnd y x && bitwiseOr x y == bitwiseOr y x
#guard sample.all fun x => bitwiseAnd x x == x && bitwiseOr x 0 == x && bitwiseXor x x == 0
#guard sample.all fun x => bitwiseAnd x (-1) == x && bitwiseXor x (-1) == bitwiseNot x

/-! ## A fixed width -/

#guard asUintN 8 255 == 255 && asUintN 8 256 == 0 && asUintN 8 (-1) == 255
#guard asIntN 8 127 == 127 && asIntN 8 128 == -128 && asIntN 8 255 == -1 && asIntN 8 (-129) == 127
#guard asUintN 0 5 == 0 && asIntN 0 5 == 0 && asIntN 1 1 == -1
#guard asUintN 64 (-1) == 18446744073709551615
-- A width far past the value's own never builds `2^bits`.
#guard asUintN 9007199254740991 5 == 5 && asIntN 9007199254740991 (-5) == -5
#guard asIntN 3 4 == -4 && asIntN 4 4 == 4 && asIntN 3 (-4) == -4 && asIntN 3 (-5) == 3
#guard asUintN 2 4 == 0 && asUintN 3 4 == 4
#guard asIntN 64 9223372036854775808 == -9223372036854775808

/-! ## Strings -/

#guard toRadixString 0 == "0" && toRadixString (-255) == "-255"
#guard toRadixString 255 16 == "ff" && toRadixString (-255) 2 == "-11111111"
#guard toRadixString 35 36 == "z"
#guard toRadixString (2 ^ 64) == "18446744073709551616"

#guard ofString? "123" == some 123 && ofString? "-123" == some (-123) && ofString? "+7" == some 7
#guard ofString? "" == some 0 && ofString? "  \n " == some 0 && ofString? " 42\t" == some 42
#guard ofString? "0x1F" == some 31 && ofString? "0XfF" == some 255
#guard ofString? "0o17" == some 15 && ofString? "0b101" == some 5
#guard ofString? "9007199254740993" == some 9007199254740993
-- A prefixed literal takes no sign, and nothing takes a suffix, a
-- separator, a point, or an exponent.
#guard ofString? "-0x1" == none && ofString? "0x" == none && ofString? "-" == none
#guard ofString? "1n" == none && ofString? "1_000" == none
#guard ofString? "1.0" == none && ofString? "1e3" == none && ofString? "Infinity" == none
#guard ofString? "1 2" == none && ofString? "0b2" == none

/-! ## Against a Number -/

#guard compareNumber? 1 1.0 == some .eq && compareNumber? 1 1.5 == some .lt
#guard compareNumber? 2 1.5 == some .gt && compareNumber? (-1) (-0.5) == some .lt
#guard compareNumber? 0 (-0.0) == some .eq
#guard compareNumber? 1 (0.0 / 0.0) == none
#guard compareNumber? (10 ^ 400) (1.0 / 0.0) == some .lt
#guard compareNumber? (-(10 ^ 400)) (-1.0 / 0.0) == some .gt
-- Exact: 2^53 + 1 is not the double 2^53, though it rounds to it.
#guard compareNumber? (2 ^ 53 + 1) 9007199254740992.0 == some .gt
#guard equalsNumber (2 ^ 53) 9007199254740992.0 && !equalsNumber (2 ^ 53 + 1) 9007199254740992.0
#guard compareNumber? 0 5e-324 == some .lt && compareNumber? 1 5e-324 == some .gt

#guard ofNumber? 42.0 == some 42 && ofNumber? (-42.0) == some (-42) && ofNumber? (-0.0) == some 0
#guard ofNumber? 1e21 == some (10 ^ 21) && ofNumber? 9007199254740992.0 == some (2 ^ 53)
#guard ofNumber? 1.5 == none && ofNumber? (0.0 / 0.0) == none && ofNumber? (1.0 / 0.0) == none
#guard ofNumber? 5e-324 == none

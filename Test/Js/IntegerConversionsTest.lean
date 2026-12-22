import Js

open Js.Number.FloatOps

/-! The two abstract operations that turn a Number into an integer, pinned on
both evaluation paths against Node 26 (`x | 0` for ToInt32, and the argument a
formatter's range check sees for ToIntegerOrInfinity).

`integerOrInfinity?` answers `none` for **either** infinity, so what these
pins say about `Infinity` and `-Infinity` is only that both are out of range;
the caller that needs to tell them apart has the Number itself. -/

/-! ## ToInt32, 7.1.6 -/

example : tsToInt32 0.0 = 0 := by decide
example : tsToInt32 (-0.0) = 0 := by decide
example : tsToInt32 Js.floatNaN = 0 := by decide
example : tsToInt32 Js.floatInf = 0 := by decide
example : tsToInt32 (-Js.floatInf) = 0 := by decide
example : tsToInt32 (-1.0) = -1 := by decide
example : tsToInt32 3.7 = 3 := by decide
example : tsToInt32 (-3.7) = -3 := by decide
#guard tsToInt32 0.0 == 0
#guard tsToInt32 (-0.0) == 0
#guard tsToInt32 Js.floatNaN == 0
#guard tsToInt32 Js.floatInf == 0
#guard tsToInt32 (-Js.floatInf) == 0
#guard tsToInt32 4294967298 == 2
#guard tsToInt32 2147483648 == -2147483648
#guard tsToInt32 (-1.0) == -1
#guard tsToInt32 3.7 == 3
#guard tsToInt32 (-3.7) == -3
#guard tsToInt32 1e20 == 1661992960
#guard tsToInt32 4294967295 == -1
#guard tsToInt32 (-4294967294) == 2
#guard tsToInt32 9007199254740992 == 0
#guard tsToInt32 (-2147483649) == 2147483647

/-! ## ToIntegerOrInfinity, 7.1.5 -/

example : integerOrInfinity? Js.floatNaN = some 0 := by decide
example : integerOrInfinity? 0.0 = some 0 := by decide
example : integerOrInfinity? (-0.0) = some 0 := by decide
example : integerOrInfinity? Js.floatInf = none := by decide
example : integerOrInfinity? (-Js.floatInf) = none := by decide
example : integerOrInfinity? 2.5 = some 2 := by decide
example : integerOrInfinity? (-2.5) = some (-2) := by decide
example : integerOrInfinity? 100.0 = some 100 := by decide
#guard integerOrInfinity? Js.floatNaN == some 0
#guard integerOrInfinity? 0.0 == some 0
#guard integerOrInfinity? (-0.0) == some 0
#guard integerOrInfinity? Js.floatInf == none
#guard integerOrInfinity? (-Js.floatInf) == none
#guard integerOrInfinity? 2.5 == some 2
#guard integerOrInfinity? (-2.5) == some (-2)
#guard integerOrInfinity? 100.0 == some 100
-- The magnitude is exact at every size: this is a hundred quintillion, not a
-- saturated `UInt64`.
#guard integerOrInfinity? 1e20 == some 100000000000000000000

/-! ## ToLength, 7.1.20

ToIntegerOrInfinity clamped into `[0, 2^53 - 1]`. This is the one
conversion that tells the infinities apart: `+∞` is the limit itself and
`-∞` is `+0`, as test262's `clamps-to-integer-limit` rows for `pop`,
`push`, `splice`, and `unshift` observe through the `length` written back. -/

example : tsToLength Js.floatNaN = 0 := by decide
example : tsToLength (-0.0) = 0 := by decide
example : tsToLength (-1.0) = 0 := by decide
example : tsToLength (-Js.floatInf) = 0 := by decide
example : tsToLength 2.5 = 2 := by decide
example : tsToLength 9007199254740991.0 = 9007199254740991 := by decide
example : tsToLength 9007199254740992.0 = 9007199254740991 := by decide
example : tsToLength Js.floatInf = 9007199254740991 := by decide
#guard tsToLength Js.floatNaN == 0
#guard tsToLength (-0.0) == 0
#guard tsToLength (-1.0) == 0
#guard tsToLength (-Js.floatInf) == 0
#guard tsToLength 2.5 == 2
#guard tsToLength 9007199254740991.0 == 9007199254740991
#guard tsToLength 9007199254740992.0 == 9007199254740991
#guard tsToLength Js.floatInf == 9007199254740991

/-! ## `Math.clz32` and `Math.imul`, the two members built on ToUint32 -/

example : tsClz32 0.0 = 32 := by decide
example : tsClz32 1.0 = 31 := by decide
example : tsClz32 2147483648 = 0 := by decide
example : tsImul 2 4 = 8 := by decide
example : tsImul (-1.0) 8 = -8 := by decide

-- test262 `clz32/int32bit.js`, `nan.js`, `infinity.js`, `Math.clz32.js`
#guard tsClz32 (-0.0) == 32
#guard tsClz32 Js.floatNaN == 32
#guard tsClz32 Js.floatInf == 32
#guard tsClz32 (-Js.floatInf) == 32
#guard tsClz32 4294967295 == 0
#guard tsClz32 4294967296 == 32
#guard tsClz32 4294967297 == 31
#guard tsClz32 65535 == 16
#guard tsClz32 65536 == 15
#guard tsClz32 65537 == 15
#guard tsClz32 255 == 24
#guard tsClz32 256 == 23
#guard tsClz32 257 == 23
#guard tsClz32 (-4294967295) == 31
#guard tsClz32 (-4294967296) == 32
#guard tsClz32 (-4294967297) == 0
#guard tsClz32 (-65535) == 0
#guard tsClz32 (-255) == 0
#guard tsClz32 0.5 == 32
#guard tsClz32 1e20 == 1

-- test262 `imul/results.js`
#guard tsImul (-2.0) (-2.0) == 4
#guard tsImul 4294967295 5 == -5
#guard tsImul 4294967294 5 == -10
#guard tsImul (-0.0) 7 == 0
#guard tsImul 0.1 7 == 0
#guard tsImul 0.9 7 == 0
#guard tsImul 1.1 7 == 7
#guard tsImul 1.9 7 == 7
#guard tsImul 1073741824 7 == -1073741824
#guard tsImul 1073741824 1073741824 == 0
#guard tsImul (-1073741824) 7 == 1073741824
#guard tsImul (-1073741824) (-1073741824) == 0
#guard tsImul 2147483648 7 == -2147483648
#guard tsImul 2147483648 2147483648 == 0
#guard tsImul (-2147483648) 7 == -2147483648
#guard tsImul 2147483647 7 == 2147483641
#guard tsImul 2147483647 2147483647 == 1
#guard tsImul 65536 65536 == 0
#guard tsImul Js.floatNaN 7 == 0
#guard tsImul Js.floatInf 7 == 0
#guard tsImul (-4294967297) 3 == -3
#guard tsImul 1e20 1 == 1661992960

-- The result is `+0`, never `-0`: `==` cannot see the sign, the bits can.
example : (tsImul (-0.0) 7).toBits = 0 := by decide
example : (tsImul (-1.0) 0).toBits = 0 := by decide
#guard (tsImul (-0.0) 7).toBits == 0
#guard (tsImul (-1.0) 0).toBits == 0

/-! ## The shifts, the bitwise operators, and `~`

`Number::leftShift` through `Number::bitwiseOR` and `Number::bitwiseNOT`,
pinned against Node 26's own operators on both evaluation paths. The shift
count is ToUint32 modulo 32, so a count of 32 shifts by nothing and a
count of -1 by 31; the left operand of `>>>` is read unsigned, which is the
one place a result leaves the signed range. -/

example : tsShl 1 31 = -2147483648 := by decide
example : tsShl 1 32 = 1 := by decide
example : tsShl 1 (-1.0) = -2147483648 := by decide
example : tsSar (-1.0) 1 = -1 := by decide
example : tsSar (-5.0) 1 = -3 := by decide
example : tsShr (-1.0) 0 = 4294967295 := by decide
example : tsShr (-1.0) 31 = 1 := by decide
example : tsBitAnd 4294967295 255 = 255 := by decide
example : tsBitOr 2147483648 0 = -2147483648 := by decide
example : tsBitXor (-1.0) 255 = -256 := by decide
example : tsBitNot 0.0 = -1 := by decide
example : tsBitNot Js.floatNaN = -1 := by decide
example : tsBitNot 2147483647 = -2147483648 := by decide
-- No result is `-0`: each is an integer widened from `Int`.
example : (tsShl (-0.0) 0).toBits = 0 := by decide
example : (tsBitAnd (-0.0) (-0.0)).toBits = 0 := by decide
example : (tsSar (-0.0) 1).toBits = 0 := by decide

-- tsShl
#guard tsShl 0 0 == 0
#guard tsShl 0 Js.floatInf == 0
#guard tsShl (-0.0) (-1.0) == 0
#guard tsShl 1 32 == 1
#guard tsShl (-1.0) 31 == (-2147483648)
#guard tsShl 2 4 == 32
#guard tsShl 2 Js.floatNaN == 2
#guard tsShl 5 1.9 == 10
#guard tsShl (-5.0) 32 == (-5)
#guard tsShl 255 31 == (-2147483648)
#guard tsShl 1.9 1 == 2
#guard tsShl 1.9 4294967297 == 2
#guard tsShl (-1.9) (-1.0) == (-2147483648)
#guard tsShl 0.5 32 == 0
#guard tsShl 65535 31 == (-2147483648)
#guard tsShl 2147483647 0 == 2147483647
#guard tsShl 2147483647 Js.floatInf == 2147483647
#guard tsShl 2147483648 33 == 0
#guard tsShl (-2147483648.0) 32 == (-2147483648)
#guard tsShl (-2147483649.0) 31 == (-2147483648)
#guard tsShl 4294967295 4 == (-16)
#guard tsShl 4294967295 Js.floatNaN == (-1)
#guard tsShl 4294967296 1.9 == 0
#guard tsShl 4294967297 32 == 1
#guard tsShl 100000000000000000000 31 == 0
#guard tsShl Js.floatNaN 1 == 0
#guard tsShl Js.floatNaN 4294967297 == 0
#guard tsShl Js.floatInf (-1.0) == 0
#guard tsShl (-Js.floatInf) 32 == 0

-- tsSar
#guard tsSar 0 0 == 0
#guard tsSar 0 Js.floatInf == 0
#guard tsSar (-0.0) (-1.0) == 0
#guard tsSar 1 32 == 1
#guard tsSar (-1.0) 31 == (-1)
#guard tsSar 2 4 == 0
#guard tsSar 2 Js.floatNaN == 2
#guard tsSar 5 1.9 == 2
#guard tsSar (-5.0) 32 == (-5)
#guard tsSar 255 31 == 0
#guard tsSar 1.9 1 == 0
#guard tsSar 1.9 4294967297 == 0
#guard tsSar (-1.9) (-1.0) == (-1)
#guard tsSar 0.5 32 == 0
#guard tsSar 65535 31 == 0
#guard tsSar 2147483647 0 == 2147483647
#guard tsSar 2147483647 Js.floatInf == 2147483647
#guard tsSar 2147483648 33 == (-1073741824)
#guard tsSar (-2147483648.0) 32 == (-2147483648)
#guard tsSar (-2147483649.0) 31 == 0
#guard tsSar 4294967295 4 == (-1)
#guard tsSar 4294967295 Js.floatNaN == (-1)
#guard tsSar 4294967296 1.9 == 0
#guard tsSar 4294967297 32 == 1
#guard tsSar 100000000000000000000 31 == 0
#guard tsSar Js.floatNaN 1 == 0
#guard tsSar Js.floatNaN 4294967297 == 0
#guard tsSar Js.floatInf (-1.0) == 0
#guard tsSar (-Js.floatInf) 32 == 0

-- tsShr
#guard tsShr 0 0 == 0
#guard tsShr 0 Js.floatInf == 0
#guard tsShr (-0.0) (-1.0) == 0
#guard tsShr 1 32 == 1
#guard tsShr (-1.0) 31 == 1
#guard tsShr 2 4 == 0
#guard tsShr 2 Js.floatNaN == 2
#guard tsShr 5 1.9 == 2
#guard tsShr (-5.0) 32 == 4294967291
#guard tsShr 255 31 == 0
#guard tsShr 1.9 1 == 0
#guard tsShr 1.9 4294967297 == 0
#guard tsShr (-1.9) (-1.0) == 1
#guard tsShr 0.5 32 == 0
#guard tsShr 65535 31 == 0
#guard tsShr 2147483647 0 == 2147483647
#guard tsShr 2147483647 Js.floatInf == 2147483647
#guard tsShr 2147483648 33 == 1073741824
#guard tsShr (-2147483648.0) 32 == 2147483648
#guard tsShr (-2147483649.0) 31 == 0
#guard tsShr 4294967295 4 == 268435455
#guard tsShr 4294967295 Js.floatNaN == 4294967295
#guard tsShr 4294967296 1.9 == 0
#guard tsShr 4294967297 32 == 1
#guard tsShr 100000000000000000000 31 == 0
#guard tsShr Js.floatNaN 1 == 0
#guard tsShr Js.floatNaN 4294967297 == 0
#guard tsShr Js.floatInf (-1.0) == 0
#guard tsShr (-Js.floatInf) 32 == 0

-- tsBitAnd
#guard tsBitAnd 0 0 == 0
#guard tsBitAnd (-0.0) 255 == 0
#guard tsBitAnd 1 Js.floatNaN == 0
#guard tsBitAnd (-1.0) 1.9 == 1
#guard tsBitAnd 5 4294967295 == 5
#guard tsBitAnd (-5.0) 255 == 251
#guard tsBitAnd 1.9 (-1.0) == 1
#guard tsBitAnd (-1.9) 0 == 0
#guard tsBitAnd 0.5 2147483648 == 0
#guard tsBitAnd 65535 100000000000000000000 == 0
#guard tsBitAnd 2147483648 1 == 0
#guard tsBitAnd (-2147483648.0) Js.floatNaN == 0
#guard tsBitAnd (-2147483649.0) 1.9 == 1
#guard tsBitAnd 4294967296 4294967295 == 0
#guard tsBitAnd 4294967297 255 == 1
#guard tsBitAnd Js.floatNaN (-1.0) == 0
#guard tsBitAnd Js.floatInf 0 == 0
#guard tsBitAnd (-Js.floatInf) 2147483648 == 0

-- tsBitOr
#guard tsBitOr 0 0 == 0
#guard tsBitOr (-0.0) 255 == 255
#guard tsBitOr 1 Js.floatNaN == 1
#guard tsBitOr (-1.0) 1.9 == (-1)
#guard tsBitOr 5 4294967295 == (-1)
#guard tsBitOr (-5.0) 255 == (-1)
#guard tsBitOr 1.9 (-1.0) == (-1)
#guard tsBitOr (-1.9) 0 == (-1)
#guard tsBitOr 0.5 2147483648 == (-2147483648)
#guard tsBitOr 65535 100000000000000000000 == 1662058495
#guard tsBitOr 2147483648 1 == (-2147483647)
#guard tsBitOr (-2147483648.0) Js.floatNaN == (-2147483648)
#guard tsBitOr (-2147483649.0) 1.9 == 2147483647
#guard tsBitOr 4294967296 4294967295 == (-1)
#guard tsBitOr 4294967297 255 == 255
#guard tsBitOr Js.floatNaN (-1.0) == (-1)
#guard tsBitOr Js.floatInf 0 == 0
#guard tsBitOr (-Js.floatInf) 2147483648 == (-2147483648)

-- tsBitXor
#guard tsBitXor 0 0 == 0
#guard tsBitXor (-0.0) 255 == 255
#guard tsBitXor 1 Js.floatNaN == 1
#guard tsBitXor (-1.0) 1.9 == (-2)
#guard tsBitXor 5 4294967295 == (-6)
#guard tsBitXor (-5.0) 255 == (-252)
#guard tsBitXor 1.9 (-1.0) == (-2)
#guard tsBitXor (-1.9) 0 == (-1)
#guard tsBitXor 0.5 2147483648 == (-2147483648)
#guard tsBitXor 65535 100000000000000000000 == 1662058495
#guard tsBitXor 2147483648 1 == (-2147483647)
#guard tsBitXor (-2147483648.0) Js.floatNaN == (-2147483648)
#guard tsBitXor (-2147483649.0) 1.9 == 2147483646
#guard tsBitXor 4294967296 4294967295 == (-1)
#guard tsBitXor 4294967297 255 == 254
#guard tsBitXor Js.floatNaN (-1.0) == (-1)
#guard tsBitXor Js.floatInf 0 == 0
#guard tsBitXor (-Js.floatInf) 2147483648 == (-2147483648)

-- tsBitNot
#guard tsBitNot 0 == (-1)
#guard tsBitNot (-0.0) == (-1)
#guard tsBitNot 1 == (-2)
#guard tsBitNot (-1.0) == 0
#guard tsBitNot 2 == (-3)
#guard tsBitNot 5 == (-6)
#guard tsBitNot (-5.0) == 4
#guard tsBitNot 255 == (-256)
#guard tsBitNot 1.9 == (-2)
#guard tsBitNot (-1.9) == 0
#guard tsBitNot 0.5 == (-1)
#guard tsBitNot 65535 == (-65536)
#guard tsBitNot 2147483647 == (-2147483648)
#guard tsBitNot 2147483648 == 2147483647
#guard tsBitNot (-2147483648.0) == 2147483647
#guard tsBitNot (-2147483649.0) == (-2147483648)
#guard tsBitNot 4294967295 == 0
#guard tsBitNot 4294967296 == (-1)
#guard tsBitNot 4294967297 == (-2)
#guard tsBitNot 100000000000000000000 == (-1661992961)
#guard tsBitNot Js.floatNaN == (-1)
#guard tsBitNot Js.floatInf == (-1)
#guard tsBitNot (-Js.floatInf) == (-1)

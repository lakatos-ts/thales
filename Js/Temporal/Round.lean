/-! Temporal's units and rounding.

`TimeUnit` is the specification's table of Temporal units, largest first, and
the rounding here is RoundNumberToIncrement over exact rationals: the
value rounded is `num / den`, both integers, so no intermediate is ever a
`Float` and a half is exactly a half. -/

namespace Js.Temporal

/-- A Temporal unit, in the table's order: largest first. -/
inductive TimeUnit where
  | year | month | week | day | hour | minute | second | millisecond | microsecond | nanosecond
deriving Repr, DecidableEq, Inhabited

namespace TimeUnit

/-- Every unit, largest first. -/
def all : List TimeUnit :=
  [year, month, week, day, hour, minute, second, millisecond, microsecond, nanosecond]

/-- The unit's rank in the table: 0 for `year`, 9 for `nanosecond`. -/
def rank : TimeUnit → Nat
  | year => 0 | month => 1 | week => 2 | day => 3 | hour => 4 | minute => 5 | second => 6
  | millisecond => 7 | microsecond => 8 | nanosecond => 9

def singular : TimeUnit → String
  | year => "year" | month => "month" | week => "week" | day => "day" | hour => "hour"
  | minute => "minute" | second => "second" | millisecond => "millisecond"
  | microsecond => "microsecond" | nanosecond => "nanosecond"

def plural (u : TimeUnit) : String := u.singular ++ "s"

/-- The unit a singular or plural property name spells. -/
def ofName? (name : String) : Option TimeUnit :=
  all.find? fun u => u.singular == name || u.plural == name

/-- TemporalUnitCategory: `true` for a date unit, `false` for a time unit. -/
def isDate (u : TimeUnit) : Bool := u.rank ≤ 3

/-- IsCalendarUnit. -/
def isCalendar (u : TimeUnit) : Bool := u.rank ≤ 2

/-- LargerOfTwoTemporalUnits. -/
def larger (a b : TimeUnit) : TimeUnit := if a.rank ≤ b.rank then a else b

/-- The unit's length in nanoseconds; a calendar unit has none. -/
def nanoseconds? : TimeUnit → Option Int
  | year | month | week => none
  | day => some 86400000000000
  | hour => some 3600000000000
  | minute => some 60000000000
  | second => some 1000000000
  | millisecond => some 1000000
  | microsecond => some 1000
  | nanosecond => some 1

/-- The length in nanoseconds of a unit that has one, and 1 for a
calendar unit, which no caller asks about. -/
def nanoseconds (u : TimeUnit) : Int := u.nanoseconds?.getD 1

/-- MaximumTemporalDurationRoundingIncrement; `none` is ~unset~. -/
def maximumRoundingIncrement : TimeUnit → Option Int
  | hour => some 24
  | minute | second => some 60
  | millisecond | microsecond | nanosecond => some 1000
  | _ => none

end TimeUnit

/-- A rounding mode, as the `roundingMode` option spells it. -/
inductive RoundingMode where
  | ceil | floor | expand | trunc | halfCeil | halfFloor | halfExpand | halfTrunc | halfEven
deriving Repr, DecidableEq, Inhabited

namespace RoundingMode

def name : RoundingMode → String
  | ceil => "ceil" | floor => "floor" | expand => "expand" | trunc => "trunc"
  | halfCeil => "halfCeil" | halfFloor => "halfFloor" | halfExpand => "halfExpand"
  | halfTrunc => "halfTrunc" | halfEven => "halfEven"

def all : List RoundingMode :=
  [ceil, floor, expand, trunc, halfCeil, halfFloor, halfExpand, halfTrunc, halfEven]

def ofName? (s : String) : Option RoundingMode := all.find? fun m => m.name == s

/-- NegateRoundingMode. -/
def negate : RoundingMode → RoundingMode
  | ceil => floor | floor => ceil | halfCeil => halfFloor | halfFloor => halfCeil | m => m

end RoundingMode

/-- An unsigned rounding mode: what a rounding mode means for a magnitude. -/
inductive UnsignedRoundingMode where
  | zero | infinity | halfZero | halfInfinity | halfEven
deriving Repr, DecidableEq, Inhabited

/-- GetUnsignedRoundingMode. -/
def RoundingMode.unsigned (m : RoundingMode) (negative : Bool) : UnsignedRoundingMode :=
  match m, negative with
  | .ceil, false => .infinity | .ceil, true => .zero
  | .floor, false => .zero | .floor, true => .infinity
  | .expand, _ => .infinity
  | .trunc, _ => .zero
  | .halfCeil, false => .halfInfinity | .halfCeil, true => .halfZero
  | .halfFloor, false => .halfZero | .halfFloor, true => .halfInfinity
  | .halfExpand, _ => .halfInfinity
  | .halfTrunc, _ => .halfZero
  | .halfEven, _ => .halfEven

/-- ApplyUnsignedRoundingMode on the non-negative rational `num / den`
(`den` positive), bracketed by its floor and the next integer. -/
def applyUnsignedRoundingMode (num den : Int) (mode : UnsignedRoundingMode) : Int :=
  let r1 := num / den
  let rem := num % den
  if rem == 0 then r1
  else
    let r2 := r1 + 1
    match mode with
    | .zero => r1
    | .infinity => r2
    | _ =>
      if 2 * rem < den then r1
      else if 2 * rem > den then r2
      else match mode with
        | .halfZero => r1
        | .halfInfinity => r2
        | _ => if r1 % 2 == 0 then r1 else r2

/-- RoundNumberToIncrement on the rational `num / den` (`den` positive):
the nearest multiple of `increment`, as `mode` breaks the choice. -/
def roundRatToIncrement (num den increment : Int) (mode : RoundingMode) : Int :=
  let negative := num < 0
  let rounded := applyUnsignedRoundingMode num.natAbs (den * increment) (mode.unsigned negative)
  (if negative then -rounded else rounded) * increment

/-- RoundNumberToIncrement on an integer. -/
def roundToIncrement (x increment : Int) (mode : RoundingMode) : Int :=
  roundRatToIncrement x 1 increment mode

/-- RoundNumberToIncrementAsIfPositive on an integer: `floor` and `trunc`
agree, because rounding down means toward the beginning of time. -/
def roundToIncrementAsIfPositive (x increment : Int) (mode : RoundingMode) : Int :=
  let q := Int.fdiv x increment
  let rem := Int.fmod x increment
  -- `x / increment` is `q + rem / increment` with `0 ≤ rem < increment`,
  -- so the bracket is `q` and `q + 1` whatever the sign of `x`.
  let frac := applyUnsignedRoundingMode rem increment (mode.unsigned false)
  let frac := if rem != 0 && mode.unsigned false == .halfEven && 2 * rem == increment then
      (if q % 2 == 0 then 0 else 1) else frac
  (q + frac) * increment

/-- The nearest float64-representable integer to `n`, ties to even: what
`𝔽(n)` is for an integer, read back as an integer. Exact below 2⁵³. -/
def roundToF64 (n : Int) : Int :=
  let a := n.natAbs
  if a < 2 ^ 53 then n
  else
    -- Keep 53 significant bits.
    let shift := a.log2 + 1 - 53
    let unit := 2 ^ shift
    let q := a / unit
    let rem := a % unit
    let q := if 2 * rem > unit || (2 * rem == unit && q % 2 == 1) then q + 1 else q
    let r : Int := (q * unit : Nat)
    if n < 0 then -r else r

end Js.Temporal

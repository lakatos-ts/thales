import Js.Temporal.Round

/-! Temporal's durations, as exact integers.

A `Duration` is the ten fields a `Temporal.Duration` object carries. The
specification stores each as a float64-representable integer; here each
is the `Int` that float denotes, so arithmetic is exact and `Duration.mk?`
is the one place a computed value is rounded to what a Number can hold.

A *time duration* is a single `Int` count of nanoseconds, bounded by
`maxTimeDuration`, and an `InternalDuration` pairs one with the calendar
fields: the form every calculation is done in. -/

namespace Js.Temporal

/-- The fields of a `Temporal.Duration`. -/
structure Duration where
  years : Int := 0
  months : Int := 0
  weeks : Int := 0
  days : Int := 0
  hours : Int := 0
  minutes : Int := 0
  seconds : Int := 0
  milliseconds : Int := 0
  microseconds : Int := 0
  nanoseconds : Int := 0
deriving Repr, DecidableEq, Inhabited

/-- A Date Duration Record. -/
structure DateDuration where
  years : Int := 0
  months : Int := 0
  weeks : Int := 0
  days : Int := 0
deriving Repr, DecidableEq, Inhabited

/-- An Internal Duration Record: calendar fields and a time duration in
nanoseconds. -/
structure InternalDuration where
  date : DateDuration := {}
  time : Int := 0
deriving Repr, DecidableEq, Inhabited

/-- The largest time duration: 2⁵³ seconds, less a nanosecond. -/
def maxTimeDuration : Int := 2 ^ 53 * 1000000000 - 1

namespace Duration

/-- The ten fields, largest unit first. -/
def fields (d : Duration) : List Int :=
  [d.years, d.months, d.weeks, d.days, d.hours, d.minutes, d.seconds, d.milliseconds,
   d.microseconds, d.nanoseconds]

/-- The field a unit names. -/
def get (d : Duration) : TimeUnit → Int
  | .year => d.years | .month => d.months | .week => d.weeks | .day => d.days
  | .hour => d.hours | .minute => d.minutes | .second => d.seconds
  | .millisecond => d.milliseconds | .microsecond => d.microseconds
  | .nanosecond => d.nanoseconds

/-- The duration with one field replaced. -/
def set (d : Duration) (u : TimeUnit) (v : Int) : Duration :=
  match u with
  | .year => { d with years := v } | .month => { d with months := v }
  | .week => { d with weeks := v } | .day => { d with days := v }
  | .hour => { d with hours := v } | .minute => { d with minutes := v }
  | .second => { d with seconds := v } | .millisecond => { d with milliseconds := v }
  | .microsecond => { d with microseconds := v } | .nanosecond => { d with nanoseconds := v }

/-- DurationSign: the sign of the most significant non-zero field. -/
def sign (d : Duration) : Int :=
  match d.fields.find? (· != 0) with
  | some v => if v < 0 then -1 else 1
  | none => 0

/-- IsValidDuration: no mixed signs, the calendar fields below 2³², and
the rest below 2⁵³ seconds in total. -/
def isValid (d : Duration) : Bool :=
  let fs := d.fields
  !(fs.any (· < 0) && fs.any (· > 0)) &&
  d.years.natAbs < 2 ^ 32 && d.months.natAbs < 2 ^ 32 && d.weeks.natAbs < 2 ^ 32 &&
  (d.days * 86400000000000 + d.hours * 3600000000000 + d.minutes * 60000000000 +
    d.seconds * 1000000000 + roundToF64 d.milliseconds * 1000000 +
    roundToF64 d.microseconds * 1000 + roundToF64 d.nanoseconds).natAbs < 2 ^ 53 * 1000000000

/-- CreateTemporalDuration's check and its `𝔽`: `none` for an invalid
duration, and otherwise each field as the Number that holds it. -/
def mk? (d : Duration) : Option Duration :=
  if d.isValid then
    some { years := roundToF64 d.years, months := roundToF64 d.months, weeks := roundToF64 d.weeks,
           days := roundToF64 d.days, hours := roundToF64 d.hours, minutes := roundToF64 d.minutes,
           seconds := roundToF64 d.seconds, milliseconds := roundToF64 d.milliseconds,
           microseconds := roundToF64 d.microseconds, nanoseconds := roundToF64 d.nanoseconds }
  else none

/-- DefaultTemporalLargestUnit: the largest unit with a non-zero field. -/
def defaultLargestUnit (d : Duration) : TimeUnit :=
  (TimeUnit.all.find? fun u => d.get u != 0).getD .nanosecond

/-- CreateNegatedTemporalDuration. -/
def negated (d : Duration) : Duration :=
  { years := -d.years, months := -d.months, weeks := -d.weeks, days := -d.days, hours := -d.hours,
    minutes := -d.minutes, seconds := -d.seconds, milliseconds := -d.milliseconds,
    microseconds := -d.microseconds, nanoseconds := -d.nanoseconds }

/-- The duration with every field's absolute value. Not `abs`: the
evaluator's arithmetic boundary reserves that method spelling. -/
def absolute (d : Duration) : Duration :=
  { years := d.years.natAbs, months := d.months.natAbs, weeks := d.weeks.natAbs,
    days := d.days.natAbs, hours := d.hours.natAbs, minutes := d.minutes.natAbs,
    seconds := d.seconds.natAbs, milliseconds := d.milliseconds.natAbs,
    microseconds := d.microseconds.natAbs, nanoseconds := d.nanoseconds.natAbs }

end Duration

/-- TimeDurationFromComponents. -/
def timeDurationFromComponents (hours minutes seconds milliseconds microseconds nanoseconds : Int) :
    Int :=
  ((((hours * 60 + minutes) * 60 + seconds) * 1000 + milliseconds) * 1000 + microseconds) * 1000
    + nanoseconds

/-- A time duration within `maxTimeDuration`, or `none`. -/
def checkTimeDuration (ns : Int) : Option Int :=
  if ns.natAbs > maxTimeDuration then none else some ns

/-- AddTimeDuration. -/
def addTimeDuration (a b : Int) : Option Int := checkTimeDuration (a + b)

/-- Add24HourDaysToTimeDuration. -/
def add24HourDaysToTimeDuration (d days : Int) : Option Int :=
  checkTimeDuration (d + days * 86400000000000)

/-- RoundTimeDuration: to a multiple of `increment` of a time unit. -/
def roundTimeDuration (d increment : Int) (unit : TimeUnit) (mode : RoundingMode) : Option Int :=
  checkTimeDuration (roundToIncrement d (unit.nanoseconds * increment) mode)

def DateDuration.sign (d : DateDuration) : Int :=
  match [d.years, d.months, d.weeks, d.days].find? (· != 0) with
  | some v => if v < 0 then -1 else 1
  | none => 0

/-- CreateDateDurationRecord's check. -/
def DateDuration.mk? (d : DateDuration) : Option DateDuration :=
  if ({ years := d.years, months := d.months, weeks := d.weeks, days := d.days } : Duration).isValid
  then some { years := roundToF64 d.years, months := roundToF64 d.months,
              weeks := roundToF64 d.weeks, days := roundToF64 d.days }
  else none

def timeDurationSign (d : Int) : Int := if d < 0 then -1 else if d > 0 then 1 else 0

/-- InternalDurationSign. -/
def InternalDuration.sign (d : InternalDuration) : Int :=
  if d.date.sign != 0 then d.date.sign else timeDurationSign d.time

/-- The time fields of a duration as a time duration. -/
def Duration.timeDuration (d : Duration) : Int :=
  timeDurationFromComponents d.hours d.minutes d.seconds d.milliseconds d.microseconds
    d.nanoseconds

/-- ToInternalDurationRecord: days kept apart from the time. -/
def Duration.toInternal (d : Duration) : InternalDuration :=
  { date := { years := d.years, months := d.months, weeks := d.weeks, days := d.days },
    time := d.timeDuration }

/-- ToInternalDurationRecordWith24HourDays: days folded into the time.
`none` when that overflows a time duration. -/
def Duration.toInternalWith24HourDays (d : Duration) : Option InternalDuration := do
  let time ← add24HourDaysToTimeDuration d.timeDuration d.days
  pure { date := { years := d.years, months := d.months, weeks := d.weeks }, time }

/-- ToDateDurationRecordWithoutTime. -/
def Duration.toDateDurationWithoutTime (d : Duration) : Option DateDuration := do
  let i ← d.toInternalWith24HourDays
  DateDuration.mk? { i.date with days := Int.tdiv i.time 86400000000000 }

/-- TemporalDurationFromInternal: the time balanced up to `largestUnit`.
`none` when the result is not a valid duration. -/
def InternalDuration.toDuration (i : InternalDuration) (largestUnit : TimeUnit) : Option Duration :=
  let sign := timeDurationSign i.time
  let ns : Int := i.time.natAbs
  -- Balance upward one unit at a time, stopping at `largestUnit`; a date
  -- unit balances all the way to days.
  let top := if largestUnit.isDate then TimeUnit.day else largestUnit
  let step (amount : Int) (per : Int) (unit : TimeUnit) : Int × Int :=
    if top.rank < unit.rank then (amount / per, amount % per) else (0, amount)
  let (us, ns) := step ns 1000 .nanosecond
  let (ms, us) := step us 1000 .microsecond
  let (s, ms) := step ms 1000 .millisecond
  let (min, s) := step s 60 .second
  let (h, min) := step min 60 .minute
  let (days, h) := step h 24 .hour
  Duration.mk?
    { years := i.date.years, months := i.date.months, weeks := i.date.weeks,
      days := i.date.days + days * sign, hours := h * sign, minutes := min * sign,
      seconds := s * sign, milliseconds := ms * sign, microseconds := us * sign,
      nanoseconds := ns * sign }

end Js.Temporal

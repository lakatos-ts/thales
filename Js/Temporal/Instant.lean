import Js.Temporal.Duration
import Js.Temporal.TimeZone

/-! An exact time: nanoseconds since the epoch, as an `Int`.

What `Temporal.Instant` and `Temporal.ZonedDateTime` keep in
`[[EpochNanoseconds]]`. The specification's value is a BigInt, and the
evaluator's BigInt is an `Int` too, so nothing is converted on the way
in or out. `TimeZone.lean` has the range (`isValidEpochNanoseconds`);
this module is the arithmetic on the number itself and its string. -/

namespace Js.Temporal

/-- CompareEpochNanoseconds: -1, 0, or 1. -/
def compareEpochNanoseconds (one two : Int) : Int :=
  if one > two then 1 else if one < two then -1 else 0

/-- AddInstant: an exact time and a time duration, or `none` outside the
representable instants. -/
def addInstant? (epochNs timeDuration : Int) : Option Int :=
  let result := epochNs + timeDuration
  if isValidEpochNanoseconds result then some result else none

/-- DifferenceInstant: the time duration from `ns1` until `ns2`, rounded.
Two valid instants are never further apart than the largest time
duration, so the rounding cannot overflow and the answer is total. -/
def differenceInstant (ns1 ns2 increment : Int) (smallestUnit : TimeUnit) (mode : RoundingMode) :
    InternalDuration :=
  { time := roundToIncrement (ns2 - ns1) (smallestUnit.nanoseconds * increment) mode }

/-- RoundTemporalInstant: rounding down is toward the beginning of time,
whichever side of the epoch the instant is on. -/
def roundInstant (ns increment : Int) (unit : TimeUnit) (mode : RoundingMode) : Int :=
  roundToIncrementAsIfPositive ns (increment * unit.nanoseconds) mode

/-- The milliseconds `epochMilliseconds` answers: the floor. -/
def epochMilliseconds (epochNs : Int) : Int := Int.fdiv epochNs 1000000

/-- ToTemporalInstant on a string: a date, a time, and `Z` or an offset,
which may have seconds. `none` outside the grammar and outside the
representable instants. -/
def parseInstant? (s : String) : Option Int := do
  let parsed ← parseIsoDateTime s.toList [.instant]
  let time ← parsed.time
  let offsetNs ← if parsed.timeZone.z then some 0 else parsed.timeZone.offset.bind (parseUtcOffset? ·)
  let dt : IsoDateTime :=
    { date := { year := parsed.year.getD 0, month := parsed.month, day := parsed.day }, time }
  let ns := dt.epochNanoseconds - offsetNs
  if isValidEpochNanoseconds ns then some ns else none

/-- TemporalInstantToString: the wall-clock time in `timeZone` and its
offset to the minute, or in UTC with a `Z` when there is no zone. -/
def formatInstant (epochNs : Int) (timeZone : Option TimeZone) (precision : Precision) : String :=
  let zone := timeZone.getD .utc
  (zone.isoDateTimeFor epochNs).format "iso8601" precision .never ++
    match timeZone with
    | none => "Z"
    | some tz => formatDateTimeUtcOffsetRounded tz.offsetNanoseconds

end Js.Temporal

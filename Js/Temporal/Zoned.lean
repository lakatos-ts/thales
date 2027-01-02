import Js.Temporal.Instant
import Js.Temporal.Relative

/-! A wall-clock date and time in a time zone: what `Temporal.ZonedDateTime`
does on top of an exact time and a `TimeZone`.

A zone here is `UTC` or a fixed offset (`TimeZone.lean`), so a wall-clock
time is exactly one exact time and the `disambiguation` option has
nothing to choose between: the evaluator validates it and nothing here
takes it. What is left of the specification's operations is the
arithmetic and the check of a stated offset against the zone's.

The operations that measure in calendar units are the specification's
own, through `Relative.lean`'s with the zone passed along: each exact
time they need is the zone's, and must be a representable instant.

Names follow the specification's abstract operations, named in each
docstring. -/

namespace Js.Temporal

/-- How InterpretISODateTimeOffset treats the offset it is handed: it is
checked as the `offset` option says, it is the exact time's own (a `Z`),
or there is none and the wall-clock time decides. -/
inductive OffsetBehaviour where
  | option | exact | wall
deriving Repr, DecidableEq, Inhabited

/-- The `offset` option. -/
inductive OffsetOption where
  | ignore | use | prefer | reject
deriving Repr, DecidableEq, Inhabited

/-- The spelling of an `offset` option. -/
def OffsetOption.ofName? : String → Option OffsetOption
  | "ignore" => some .ignore
  | "use" => some .use
  | "prefer" => some .prefer
  | "reject" => some .reject
  | _ => none

/-- Why InterpretISODateTimeOffset refuses: the exact time is outside the
representable instants, or the stated offset is not the zone's. Both are
a `RangeError`. -/
inductive ZonedError where
  | range | offset
deriving Repr, DecidableEq, Inhabited

/-- InterpretISODateTimeOffset. `time` is `none` for ~start-of-day~, and
`matchMinutes` is ~match-minutes~: an offset a string states to the
minute also matches a zone offset that rounds to it. -/
def interpretIsoDateTimeOffset (date : IsoDate) (time : Option IsoTime)
    (behaviour : OffsetBehaviour) (offsetNanoseconds : Int) (timeZone : TimeZone)
    (offsetOption : OffsetOption) (matchMinutes : Bool) : Except ZonedError Int :=
  let orRange (ns : Option Int) : Except ZonedError Int := ns.elim (.error .range) .ok
  match time with
  | none => orRange (timeZone.startOfDay? date)
  | some time =>
    let dt : IsoDateTime := { date, time }
    if behaviour == .wall || (behaviour == .option && offsetOption == .ignore) then
      orRange (timeZone.epochNanosecondsFor? dt)
    else if behaviour == .exact || (behaviour == .option && offsetOption == .use) then
      let ns := dt.epochNanoseconds - offsetNanoseconds
      if isValidEpochNanoseconds ns then .ok ns else .error .range
    else do
      -- CheckISODaysRange, on the wall-clock date itself: a day before the
      -- first instant's is refused even where the offset would bring the
      -- exact time back into range.
      if date.epochDays.natAbs > 100000000 then .error .range
      let candidate ← orRange (timeZone.epochNanosecondsFor? dt)
      let candidateOffset := dt.epochNanoseconds - candidate
      if candidateOffset == offsetNanoseconds
          || (matchMinutes
            && roundToIncrement candidateOffset 60000000000 .halfExpand == offsetNanoseconds) then
        .ok candidate
      else if offsetOption == .reject then .error .offset
      -- ~prefer~: the wall-clock time decides, and it has one exact time.
      else .ok candidate

/-- The `timeZoneName` option. -/
inductive ShowTimeZone where
  | auto | never | critical
deriving Repr, DecidableEq, Inhabited

/-- TemporalZonedDateTimeToString: the exact time rounded, then its
wall-clock time in the zone, its offset to the minute, the zone's
identifier as an annotation, and the calendar's. -/
def formatZonedDateTime (epochNs : Int) (timeZone : TimeZone) (precision : Precision)
    (showCalendar : ShowCalendar) (showTimeZone : ShowTimeZone) (showOffset : Bool)
    (increment : Int := 1) (unit : TimeUnit := .nanosecond) (mode : RoundingMode := .trunc) :
    String :=
  let ns := roundInstant epochNs increment unit mode
  (timeZone.isoDateTimeFor ns).format "iso8601" precision .never
    ++ (if showOffset then formatDateTimeUtcOffsetRounded timeZone.offsetNanoseconds else "")
    ++ (match showTimeZone with
        | .never => ""
        | .critical => "[!" ++ timeZone.id ++ "]"
        | .auto => "[" ++ timeZone.id ++ "]")
    ++ formatCalendarAnnotation "iso8601" showCalendar

/-- The nanoseconds from the start of an exact time's day in the zone to
the start of the next, which `hoursInDay` divides by an hour. `none`
where GetStartOfDay throws: at the end of the representable instants. -/
def dayLengthNanoseconds? (timeZone : TimeZone) (epochNs : Int) : Option Int := do
  let today := (timeZone.isoDateTimeFor epochNs).date
  let todayNs ← timeZone.startOfDay? today
  let tomorrowNs ← timeZone.startOfDay? (IsoDate.ofEpochDays (today.epochDays + 1))
  pure (tomorrowNs - todayNs)

/-- AddZonedDateTime: the date part in calendar days on the wall clock,
then the time part in exact time. `none` is its `RangeError`. -/
def addZonedDateTime? (epochNs : Int) (timeZone : TimeZone) (duration : InternalDuration)
    (overflow : Overflow) : Option Int :=
  if duration.date.sign == 0 then addInstant? epochNs duration.time
  else do
    let dt := timeZone.isoDateTimeFor epochNs
    let date ← dateAdd dt.date duration.date overflow
    let intermediate : IsoDateTime := { date, time := dt.time }
    guard intermediate.withinLimits
    addInstant? (← timeZone.epochNanosecondsFor? intermediate) duration.time

/-- DifferenceZonedDateTime: the date part between the two wall-clock
dates, backed off by a day or two until the time left over points the
same way, and that time in exact time. `largestUnit` is a date unit. -/
def differenceZonedDateTime (ns1 ns2 : Int) (timeZone : TimeZone) (largestUnit : TimeUnit) :
    Option InternalDuration :=
  if ns1 == ns2 then some {}
  else
    let startDateTime := timeZone.isoDateTimeFor ns1
    let endDateTime := timeZone.isoDateTimeFor ns2
    if startDateTime.date.compare endDateTime.date == 0 then some { time := ns2 - ns1 }
    else
      let sign : Int := if ns2 - ns1 < 0 then 1 else -1
      let maxDayCorrection : Int := if sign == -1 then 2 else 1
      let first : Int :=
        if timeDurationSign (differenceTime startDateTime.time endDateTime.time) == sign then 1
        else 0
      -- The first correction whose time duration does not point against
      -- the difference; a wall-clock time with no exact time ends the search.
      let rec search : List Int → Option (IsoDate × Int)
        | [] => none
        | dayCorrection :: rest => do
          let date := addDays endDateTime.date (dayCorrection * sign)
          let intermediateNs ← timeZone.epochNanosecondsFor? { date, time := startDateTime.time }
          let timeDuration := ns2 - intermediateNs
          if timeDurationSign timeDuration != sign then pure (date, timeDuration) else search rest
      do
        let (date, time) ←
          search ([0, 1, 2].filter fun c => first ≤ c && c ≤ maxDayCorrection)
        pure { date := dateUntil startDateTime.date date (TimeUnit.larger largestUnit .day), time }

/-- DifferenceZonedDateTimeWithRounding: exact time for a time
`largestUnit`, and otherwise the zoned difference, rounded relative to
the first date-time's wall clock. -/
def differenceZonedDateTimeWithRounding (ns1 ns2 : Int) (timeZone : TimeZone)
    (largestUnit : TimeUnit) (increment : Int) (smallestUnit : TimeUnit) (mode : RoundingMode) :
    Option InternalDuration :=
  if !largestUnit.isDate then some (differenceInstant ns1 ns2 increment smallestUnit mode)
  else do
    let difference ← differenceZonedDateTime ns1 ns2 timeZone largestUnit
    if smallestUnit == .nanosecond && increment == 1 then pure difference
    else
      roundRelativeDuration difference ns1 ns2 (timeZone.isoDateTimeFor ns1) largestUnit increment
        smallestUnit mode (some timeZone)

/-- DifferenceZonedDateTimeWithTotal: a numerator and a denominator. -/
def differenceZonedDateTimeWithTotal (ns1 ns2 : Int) (timeZone : TimeZone) (unit : TimeUnit) :
    Option (Int × Int) :=
  if !unit.isDate then some (ns2 - ns1, unit.nanoseconds)
  else do
    let difference ← differenceZonedDateTime ns1 ns2 timeZone unit
    totalRelativeDuration difference ns1 ns2 (timeZone.isoDateTimeFor ns1) unit (some timeZone)

/-- `Temporal.ZonedDateTime.prototype.round` after its options: to a day,
between the starts of this day and the next; to a time unit, the
wall-clock time rounded and read back in the zone. -/
def roundZonedDateTime? (epochNs : Int) (timeZone : TimeZone) (increment : Int) (unit : TimeUnit)
    (mode : RoundingMode) : Option Int :=
  if unit == .nanosecond && increment == 1 then some epochNs
  else
    let dt := timeZone.isoDateTimeFor epochNs
    if unit == .day then do
      let startNs ← timeZone.startOfDay? dt.date
      let endNs ← timeZone.startOfDay? (addDays dt.date 1)
      pure (startNs + roundToIncrement (epochNs - startNs) (endNs - startNs) mode)
    else
      let rounded := roundIsoDateTime dt increment unit mode
      (interpretIsoDateTimeOffset rounded.date (some rounded.time) .option
        timeZone.offsetNanoseconds timeZone .prefer false).toOption

end Js.Temporal

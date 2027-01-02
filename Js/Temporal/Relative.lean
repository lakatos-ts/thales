import Js.Temporal.Calendar
import Js.Temporal.Time
import Js.Temporal.TimeZone

/-! Durations relative to a date: differences between date-times, and
rounding and totaling a duration whose years, months, and weeks have no
fixed length.

Each operation takes an optional time zone, as the specification's does.
Without one every instant is a plain date-time read as UTC. With one an
instant is the exact time of the wall-clock time in the zone, which must
be a representable instant, and a day is rounded as the irregular unit
the specification treats it as, though no zone here has a day that is
not 24 hours (`TimeZone.lean`). `none` is the `RangeError` throughout. A total is an exact rational, numerator over
positive-or-negative denominator, which the evaluator turns into the
nearest Number in one step. -/

namespace Js.Temporal

/-- GetUTCEpochNanoseconds of a date and a time. -/
def utcEpochNs (date : IsoDate) (time : IsoTime) : Int :=
  ({ date, time } : IsoDateTime).epochNanoseconds

/-- The exact time of a wall-clock date and time: GetUTCEpochNanoseconds
without a time zone, and GetEpochNanosecondsFor with one, which refuses
what is outside the representable instants. -/
def epochNsFor? (timeZone : Option TimeZone) (date : IsoDate) (time : IsoTime) : Option Int :=
  match timeZone with
  | none => some (utcEpochNs date time)
  | some zone => zone.epochNanosecondsFor? { date, time }

/-- DateDurationDays: a date duration's length in days from a date. -/
def dateDurationDays (d : DateDuration) (relativeTo : IsoDate) : Option Int := do
  let yearsMonthsWeeks ← DateDuration.mk? { d with days := 0 }
  if yearsMonthsWeeks.sign == 0 then pure d.days
  else
    let later ← dateAdd relativeTo yearsMonthsWeeks .constrain
    pure (d.days + (later.epochDays - relativeTo.epochDays))

/-- What ComputeNudgeWindow answers: the two candidate amounts of the unit
and the instant and duration each stands for. -/
structure NudgeWindow where
  r1 : Int
  r2 : Int
  startNs : Int
  endNs : Int
  startDuration : DateDuration
  endDuration : DateDuration
deriving Repr, DecidableEq, Inhabited

/-- ComputeNudgeWindow. -/
def computeNudgeWindow (sign : Int) (duration : InternalDuration) (originNs : Int)
    (dt : IsoDateTime) (increment : Int) (unit : TimeUnit) (additionalShift : Bool)
    (timeZone : Option TimeZone := none) : Option NudgeWindow := do
  let date := duration.date
  let shifted (amount : Int) : Int := if additionalShift then amount + increment * sign else amount
  let (r1, r2, startDuration, endDuration) ←
    match unit with
    | .year => do
      let r1 := shifted (roundToIncrement date.years increment .trunc)
      let r2 := r1 + increment * sign
      pure (r1, r2, ← DateDuration.mk? { years := r1 }, ← DateDuration.mk? { years := r2 })
    | .month => do
      let r1 := shifted (roundToIncrement date.months increment .trunc)
      let r2 := r1 + increment * sign
      pure (r1, r2, ← DateDuration.mk? { date with months := r1, weeks := 0, days := 0 },
        ← DateDuration.mk? { date with months := r2, weeks := 0, days := 0 })
    | .week => do
      let weeksStart ← dateAdd dt.date { date with weeks := 0, days := 0 } .constrain
      let weeksEnd := addDays weeksStart date.days
      let untilResult := dateUntil weeksStart weeksEnd .week
      let r1 := roundToIncrement (date.weeks + untilResult.weeks) increment .trunc
      let r2 := r1 + increment * sign
      pure (r1, r2, ← DateDuration.mk? { date with weeks := r1, days := 0 },
        ← DateDuration.mk? { date with weeks := r2, days := 0 })
    | _ => do
      let r1 := roundToIncrement date.days increment .trunc
      let r2 := r1 + increment * sign
      pure (r1, r2, ← DateDuration.mk? { date with days := r1 },
        ← DateDuration.mk? { date with days := r2 })
  -- The origin stands for the start only when the whole start duration is
  -- zero. The specification's text at the revision this follows tests
  -- `r1 = 0`, which is wrong when a larger unit is non-zero (one month and
  -- no weeks starts a month in, not at the origin); test262 pins the
  -- corrected behavior.
  let startNs ←
    if startDuration.sign == 0 then pure originNs
    else epochNsFor? timeZone (← dateAdd dt.date startDuration .constrain) dt.time
  let endNs ← epochNsFor? timeZone (← dateAdd dt.date endDuration .constrain) dt.time
  pure { r1, r2, startNs, endNs, startDuration, endDuration }

/-- A Duration Nudge Result Record. -/
structure NudgeResult where
  duration : InternalDuration
  nudgedNs : Int
  didExpandCalendarUnit : Bool
deriving Repr, DecidableEq, Inhabited

/-- ApplyUnsignedRoundingMode between two bounds that need not be
neighbors, on the non-negative rational `num / den` (`den` positive) with
`r1 ≤ num / den < r2`. -/
def applyUnsignedRoundingModeBetween (num den r1 r2 : Int) (mode : UnsignedRoundingMode) : Int :=
  if num == r1 * den then r1
  else
    match mode with
    | .zero => r1
    | .infinity => r2
    | _ =>
      let d1 := num - r1 * den
      let d2 := r2 * den - num
      if d1 < d2 then r1
      else if d2 < d1 then r2
      else match mode with
        | .halfZero => r1
        | .halfInfinity => r2
        | _ => if (r1 / (r2 - r1)) % 2 == 0 then r1 else r2

/-- NudgeToCalendarUnit: round the duration to a multiple of a calendar
unit (or of days), by where the destination falls between the two
candidates. Also answers the total, as a numerator and a denominator. -/
def nudgeToCalendarUnit (sign : Int) (duration : InternalDuration) (originNs destNs : Int)
    (dt : IsoDateTime) (increment : Int) (unit : TimeUnit) (mode : RoundingMode)
    (timeZone : Option TimeZone := none) : Option (NudgeResult × Int × Int) := do
  let first ← computeNudgeWindow sign duration originNs dt increment unit false timeZone
  let inside (w : NudgeWindow) : Bool :=
    if sign == 1 then w.startNs ≤ destNs && destNs ≤ w.endNs
    else w.endNs ≤ destNs && destNs ≤ w.startNs
  let (window, expanded) ←
    if inside first then pure (first, false)
    else do
      pure (← computeNudgeWindow sign duration originNs dt increment unit true timeZone, true)
  let span := window.endNs - window.startNs
  if span == 0 then none
  else
    -- total = r1 + progress × increment × sign, as one quotient.
    let totalNum := window.r1 * span + (destNs - window.startNs) * increment * sign
    let roundedUnit : Int :=
      if destNs == window.endNs then window.r2.natAbs
      else
        applyUnsignedRoundingModeBetween totalNum.natAbs span.natAbs window.r1.natAbs
          window.r2.natAbs (mode.unsigned (sign < 0))
    let atEnd := roundedUnit == (window.r2.natAbs : Int)
    let result : NudgeResult :=
      if atEnd then
        { duration := { date := window.endDuration }, nudgedNs := window.endNs,
          didExpandCalendarUnit := true }
      else
        { duration := { date := window.startDuration }, nudgedNs := window.startNs,
          didExpandCalendarUnit := expanded }
    pure (result, totalNum, span)

/-- NudgeToDayOrTime: round the time, days counted as 24 hours, and carry
whole days back into the date when the largest unit is a date unit. -/
def nudgeToDayOrTime (duration : InternalDuration) (destNs : Int) (largestUnit : TimeUnit)
    (increment : Int) (smallestUnit : TimeUnit) (mode : RoundingMode) : Option NudgeResult := do
  let time ← add24HourDaysToTimeDuration duration.time duration.date.days
  let rounded ← roundTimeDuration time increment smallestUnit mode
  let diff := rounded - time
  let wholeDays := Int.tdiv time nsPerDay
  let roundedWholeDays := Int.tdiv rounded nsPerDay
  let dayDelta := roundedWholeDays - wholeDays
  let dayDeltaSign : Int := if dayDelta < 0 then -1 else if dayDelta > 0 then 1 else 0
  let (days, remainder) :=
    if largestUnit.isDate then (roundedWholeDays, rounded - roundedWholeDays * nsPerDay)
    else (0, rounded)
  let date ← DateDuration.mk? { duration.date with days }
  pure { duration := { date, time := remainder }, nudgedNs := destNs + diff,
         didExpandCalendarUnit := dayDeltaSign == timeDurationSign time }

/-- NudgeToZonedTime: round the time within the day the date part lands
on in the zone, carrying a day when the rounding reaches the next. -/
def nudgeToZonedTime (sign : Int) (duration : InternalDuration) (dt : IsoDateTime)
    (timeZone : TimeZone) (increment : Int) (unit : TimeUnit) (mode : RoundingMode) :
    Option NudgeResult := do
  let start ← dateAdd dt.date duration.date .constrain
  let startNs ← timeZone.epochNanosecondsFor? { date := start, time := dt.time }
  let endNs ← timeZone.epochNanosecondsFor? { date := addDays start sign, time := dt.time }
  let daySpan := endNs - startNs
  let rounded ← roundTimeDuration duration.time increment unit mode
  let beyondDaySpan ← addTimeDuration rounded (-daySpan)
  if timeDurationSign beyondDaySpan != -sign then
    let rounded ← roundTimeDuration beyondDaySpan increment unit mode
    let date ← DateDuration.mk? { duration.date with days := duration.date.days + sign }
    pure { duration := { date, time := rounded }, nudgedNs := endNs + rounded,
           didExpandCalendarUnit := true }
  else
    pure { duration := { date := duration.date, time := rounded }, nudgedNs := startNs + rounded,
           didExpandCalendarUnit := false }

/-- BubbleRelativeDuration: after a rounding that grew a unit, carry into
each larger unit, up to the largest, for as long as the rounded instant
reaches the next whole one. Weeks are skipped unless they are the largest
unit. -/
def bubbleRelativeDuration (sign : Int) (duration : InternalDuration) (nudgedNs : Int)
    (dt : IsoDateTime) (largestUnit smallestUnit : TimeUnit)
    (timeZone : Option TimeZone := none) : Option InternalDuration :=
  if smallestUnit == largestUnit then some duration
  else
    let units := [TimeUnit.week, .month, .year].filter fun u =>
      u.rank < smallestUnit.rank && largestUnit.rank ≤ u.rank
    let step (state : Option (InternalDuration × Bool)) (unit : TimeUnit) :
        Option (InternalDuration × Bool) := do
      let (duration, done) ← state
      if done || (unit == .week && largestUnit != .week) then pure (duration, done)
      else
        let date := duration.date
        let endDuration ← match unit with
          | .year => DateDuration.mk? { years := date.years + sign }
          | .month => DateDuration.mk? { date with months := date.months + sign, weeks := 0, days := 0 }
          | _ => DateDuration.mk? { date with weeks := date.weeks + sign, days := 0 }
        let endNs ← epochNsFor? timeZone (← dateAdd dt.date endDuration .constrain) dt.time
        let beyondEnd := nudgedNs - endNs
        let beyondEndSign : Int := if beyondEnd < 0 then -1 else if beyondEnd > 0 then 1 else 0
        if beyondEndSign != -sign then pure ({ date := endDuration }, false)
        else pure (duration, true)
    (units.foldl step (some (duration, false))).map (·.1)

/-- RoundRelativeDuration. In a time zone the day is a unit of irregular
length, rounded by where the destination falls between two of them. -/
def roundRelativeDuration (duration : InternalDuration) (originNs destNs : Int) (dt : IsoDateTime)
    (largestUnit : TimeUnit) (increment : Int) (smallestUnit : TimeUnit) (mode : RoundingMode)
    (timeZone : Option TimeZone := none) : Option InternalDuration := do
  let sign : Int := if duration.sign < 0 then -1 else 1
  let nudge ←
    if smallestUnit.isCalendar || (timeZone.isSome && smallestUnit == .day) then
      (nudgeToCalendarUnit sign duration originNs destNs dt increment smallestUnit mode
        timeZone).map (·.1)
    else match timeZone with
      | some zone => nudgeToZonedTime sign duration dt zone increment smallestUnit mode
      | none => nudgeToDayOrTime duration destNs largestUnit increment smallestUnit mode
  if nudge.didExpandCalendarUnit && smallestUnit != .week then
    bubbleRelativeDuration sign nudge.duration nudge.nudgedNs dt largestUnit
      (TimeUnit.larger smallestUnit .day) timeZone
  else pure nudge.duration

/-- TotalRelativeDuration: a numerator and a denominator. -/
def totalRelativeDuration (duration : InternalDuration) (originNs destNs : Int) (dt : IsoDateTime)
    (unit : TimeUnit) (timeZone : Option TimeZone := none) : Option (Int × Int) := do
  if unit.isCalendar || (timeZone.isSome && unit == .day) then
    let sign : Int := if duration.sign < 0 then -1 else 1
    let (_, num, den) ←
      nudgeToCalendarUnit sign duration originNs destNs dt 1 unit .trunc timeZone
    pure (num, den)
  else
    let time ← add24HourDaysToTimeDuration duration.time duration.date.days
    pure (time, unit.nanoseconds)

/-- DifferenceISODateTime. -/
def differenceIsoDateTime (one two : IsoDateTime) (largestUnit : TimeUnit) : InternalDuration :=
  let time := differenceTime one.time two.time
  let timeSign := timeDurationSign time
  let dateSign := one.date.compare two.date
  let (adjustedDate, time) :=
    if timeSign == dateSign then (addDays two.date timeSign, time - timeSign * nsPerDay)
    else (two.date, time)
  let dateLargestUnit := TimeUnit.larger .day largestUnit
  let dateDifference := dateUntil one.date adjustedDate dateLargestUnit
  if largestUnit != dateLargestUnit then
    { date := { dateDifference with days := 0 }, time := time + dateDifference.days * nsPerDay }
  else { date := dateDifference, time }

/-- DifferencePlainDateTimeWithRounding. -/
def differencePlainDateTimeWithRounding (one two : IsoDateTime) (largestUnit : TimeUnit)
    (increment : Int) (smallestUnit : TimeUnit) (mode : RoundingMode) : Option InternalDuration :=
  if one.compare two == 0 then some {}
  else if !one.withinLimits || !two.withinLimits then none
  else
    let diff := differenceIsoDateTime one two largestUnit
    if smallestUnit == .nanosecond && increment == 1 then some diff
    else
      roundRelativeDuration diff one.epochNanoseconds two.epochNanoseconds one largestUnit
        increment smallestUnit mode

/-- DifferencePlainDateTimeWithTotal: a numerator and a denominator. -/
def differencePlainDateTimeWithTotal (one two : IsoDateTime) (unit : TimeUnit) :
    Option (Int × Int) :=
  if one.compare two == 0 then some (0, 1)
  else if !one.withinLimits || !two.withinLimits then none
  else
    let diff := differenceIsoDateTime one two unit
    if unit == .nanosecond then some (diff.time, 1)
    else totalRelativeDuration diff one.epochNanoseconds two.epochNanoseconds one unit

/-! ## Date-times and year-months -/

/-- RoundISODateTime: the time rounded, a carried day moving the date. -/
def roundIsoDateTime (dt : IsoDateTime) (increment : Int) (unit : TimeUnit) (mode : RoundingMode) :
    IsoDateTime :=
  let (days, time) := roundTime dt.time increment unit mode
  { date := addDays dt.date days, time }

/-- AddDurationToDateTime: the time first, days counted as 24 hours, and
what it carries added to the date with the duration's own date part. -/
def addDurationToDateTime (dt : IsoDateTime) (d : Duration) (overflow : Overflow) :
    Option IsoDateTime := do
  let internal ← d.toInternalWith24HourDays
  let (days, time) := addTime dt.time internal.time
  let dateDuration ← DateDuration.mk? { internal.date with days }
  let date ← dateAdd dt.date dateDuration overflow
  let result : IsoDateTime := { date, time }
  if result.withinLimits then some result else none

/-- InterpretTemporalDateTimeFields, and CreateTemporalDateTime's range
check. -/
def interpretDateTimeFields (date : CalendarFields) (time : IsoTime) (overflow : Overflow) :
    Except FieldError IsoDateTime := do
  let date ← date.toDate overflow
  match regulateTime time overflow with
  | some time =>
    let result : IsoDateTime := { date, time }
    if result.withinLimits then pure result else throw .range
  | none => throw .range

/-- AddDurationToYearMonth: only years and months may be added, from the
first of the month. -/
def addDurationToYearMonth (ym : IsoDate) (d : Duration) (overflow : Overflow) : Option IsoDate := do
  let internal := d.toInternal
  if internal.date.weeks != 0 || internal.date.days != 0 || internal.time != 0 then none
  else
    let first : IsoDate := { ym with day := 1 }
    if !first.withinLimits then none
    else
      let added ← dateAdd first internal.date overflow
      match (added.toFields .yearMonth).toYearMonth overflow with
      | .ok result => some result
      | .error _ => none

/-- DifferenceTemporalPlainYearMonth after its settings are read: the
difference between the two months' first days, in years and months. -/
def differenceYearMonth (ym other : IsoDate) (largestUnit : TimeUnit) (increment : Int)
    (smallestUnit : TimeUnit) (mode : RoundingMode) : Option InternalDuration := do
  let thisDate : IsoDate := { ym with day := 1 }
  let otherDate : IsoDate := { other with day := 1 }
  if !thisDate.withinLimits || !otherDate.withinLimits then none
  else
    let difference := dateUntil thisDate otherDate largestUnit
    let duration : InternalDuration := { date := { difference with weeks := 0, days := 0 } }
    if smallestUnit != .month || increment != 1 then
      roundRelativeDuration duration (utcEpochNs thisDate {}) (utcEpochNs otherDate {})
        { date := thisDate, time := {} } largestUnit increment smallestUnit mode
    else some duration

end Js.Temporal

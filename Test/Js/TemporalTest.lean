import Js.Temporal

/-! Temporal's pure core: the ISO calendar, rounding, durations, and the
ISO 8601 / RFC 9557 strings.

Each case is a value the specification's own text or test262 pins, so a
change to the core that moves one is a change in what Temporal answers. -/

open Js.Temporal

/-! ## The ISO calendar -/

#guard epochDays 1970 1 1 == 0
#guard epochDays 2000 3 1 == 11017
-- A month outside 1–12 and a day of zero balance, as MakeDay does.
#guard epochDays 2021 14 0 == epochDays 2022 1 31
-- The representable range ends 10⁸ days either side of the epoch.
#guard IsoDate.ofEpochDays (-100000001) == ⟨-271821, 4, 19⟩
#guard IsoDate.ofEpochDays 100000000 == ⟨275760, 9, 13⟩
#guard (⟨-271821, 4, 19⟩ : IsoDate).withinLimits
#guard !(⟨-271821, 4, 18⟩ : IsoDate).withinLimits
#guard (⟨275760, 9, 13⟩ : IsoDate).withinLimits
#guard !(⟨275760, 9, 14⟩ : IsoDate).withinLimits
-- A date-time's limits are a nanosecond tighter at the low end.
#guard !({ date := ⟨-271821, 4, 19⟩, time := {} } : IsoDateTime).withinLimits
#guard ({ date := ⟨-271821, 4, 19⟩, time := { nanosecond := 1 } } : IsoDateTime).withinLimits

#guard (⟨1976, 11, 18⟩ : IsoDate).dayOfWeek == 4
#guard (⟨1976, 11, 18⟩ : IsoDate).dayOfYear == 323
#guard (⟨1976, 11, 18⟩ : IsoDate).weekOfYear == (47, 1976)
-- Around the new year the week belongs to the neighboring year.
#guard (⟨2019, 12, 31⟩ : IsoDate).weekOfYear == (1, 2020)
#guard (⟨2020, 12, 31⟩ : IsoDate).weekOfYear == (53, 2020)
#guard (⟨2021, 1, 3⟩ : IsoDate).weekOfYear == (53, 2020)
#guard (⟨2016, 1, 3⟩ : IsoDate).weekOfYear == (53, 2015)

#guard regulateDate 2021 13 31 .constrain == some ⟨2021, 12, 31⟩
#guard regulateDate 2021 2 31 .constrain == some ⟨2021, 2, 28⟩
#guard regulateDate 2021 2 29 .reject == none
#guard regulateDate 2020 2 29 .reject == some ⟨2020, 2, 29⟩
#guard balanceYearMonth 2021 0 == (2020, 12)
#guard balanceYearMonth 2021 25 == (2023, 1)

#guard balanceTime { hour := 25, nanosecond := -1 }
  == (1, { hour := 0, minute := 59, second := 59, millisecond := 999, microsecond := 999,
           nanosecond := 999 })
#guard regulateTime { hour := 24 } .reject == none
#guard regulateTime { hour := 24, minute := 60 } .constrain == some { hour := 23, minute := 59 }

/-! ## Rounding -/

/-- 2.5, −2.5, and 3.5 at increment 10, under one mode. -/
private def sample (m : RoundingMode) : Int × Int × Int :=
  (roundToIncrement 25 10 m, roundToIncrement (-25) 10 m, roundToIncrement 35 10 m)

#guard sample .ceil == (30, -20, 40)
#guard sample .floor == (20, -30, 30)
#guard sample .expand == (30, -30, 40)
#guard sample .trunc == (20, -20, 30)
#guard sample .halfCeil == (30, -20, 40)
#guard sample .halfFloor == (20, -30, 30)
#guard sample .halfExpand == (30, -30, 40)
#guard sample .halfTrunc == (20, -20, 30)
#guard sample .halfEven == (20, -20, 40)

-- As if positive: `floor` and `trunc` agree below zero, and a tie goes
-- toward the later time under `halfExpand`.
#guard roundToIncrementAsIfPositive (-25) 10 .trunc == -30
#guard roundToIncrementAsIfPositive (-25) 10 .floor == -30
#guard roundToIncrementAsIfPositive (-25) 10 .halfExpand == -20
#guard roundToIncrementAsIfPositive (-35) 10 .halfEven == -40

-- The nearest double to an integer, ties to even.
#guard roundToF64 9007199254740993 == 9007199254740992
#guard roundToF64 (-9007199254740995) == -9007199254740996
#guard roundToF64 123 == 123

/-! ## Durations -/

#guard ({ years := 1, days := -1 } : Duration).isValid == false
#guard ({ years := 4294967296 } : Duration).isValid == false
#guard ({ years := 4294967295 } : Duration).isValid
#guard ({ seconds := 9007199254740991, nanoseconds := 999999999 } : Duration).isValid
#guard ({ seconds := 9007199254740992 } : Duration).isValid == false
#guard ({ hours := -1, nanoseconds := -1 } : Duration).sign == -1
#guard ({ minutes := 5 } : Duration).defaultLargestUnit == .minute
#guard ({} : Duration).defaultLargestUnit == .nanosecond

-- 1 day, 1 hour, 1 minute, 1 second, and 1 nanosecond, balanced three ways.
#guard ((InternalDuration.mk {} 90061000000001).toDuration .day).map (·.fields)
  == some [0, 0, 0, 1, 1, 1, 1, 0, 0, 1]
#guard ((InternalDuration.mk {} (-90061000000001)).toDuration .minute).map (·.fields)
  == some [0, 0, 0, 0, 0, -1501, -1, 0, 0, -1]
#guard ((InternalDuration.mk {} 90061000000001).toDuration .millisecond).map (·.fields)
  == some [0, 0, 0, 0, 0, 0, 0, 90061000, 0, 1]

/-! ## Output -/

#guard ({} : Duration).format .auto == "PT0S"
#guard ({ years := 1, hours := 2, nanoseconds := 500 } : Duration).format .auto
  == "P1YT2H0.0000005S"
#guard ({ seconds := -1, milliseconds := -500 } : Duration).format (.digits 2) == "-PT1.50S"
#guard ({ hours := 1 } : Duration).format (.digits 0) == "PT1H0S"
#guard (IsoDateTime.mk ⟨-5, 3, 4⟩ { hour := 5, millisecond := 120 }).format "iso8601" .auto .always
  == "-000005-03-04T05:00:00.12[u-ca=iso8601]"
#guard (IsoTime.mk 1 2 3 0 0 0).format .minute == "01:02"
#guard formatYearMonth ⟨2020, 3, 4⟩ "iso8601" .auto == "2020-03"
#guard formatMonthDay ⟨1972, 3, 4⟩ "iso8601" .critical == "1972-03-04[!u-ca=iso8601]"

/-! ## Reading date and time strings -/

/-- A parse, as the fields a test reads. -/
private def parse (s : String) (goal : Goal) :
    Option (Option Int × Int × Int × Option String × Option String) :=
  (parseIsoDateTime s.toList [goal]).map fun r =>
    (r.year, r.month, r.day, r.time.map (·.format .auto), r.calendar)

#guard parse "1976-11-18T15:23:30.123456789+01:00[Europe/Vienna][u-ca=iso8601]" (.dateTime false)
  == some (some 1976, 11, 18, some "15:23:30.123456789", some "iso8601")
-- Basic format, a comma for the decimal separator.
#guard parse "19761118T152330,5" (.dateTime false)
  == some (some 1976, 11, 18, some "15:23:30.5", none)
-- No time is ~start-of-day~, not midnight.
#guard parse "1976-11-18" (.dateTime false) == some (some 1976, 11, 18, none, none)
-- `Z` is an instant's, never a wall-clock string's.
#guard parse "1976-11-18T15Z" (.dateTime false) == none
#guard (parse "1976-11-18T15Z" .instant).isSome
-- A second of 60 reads as 59.
#guard parse "+275760-09-13T00:00:60" (.dateTime false)
  == some (some 275760, 9, 13, some "00:00:59", none)
-- Early errors: a date that does not exist, and the year −000000.
#guard parse "2020-02-30" (.dateTime false) == none
#guard parse "-000000-01-01" (.dateTime false) == none

-- A time needs its `T` when it would also read as a month-day.
#guard parse "1523" .time == some (some 0, 1, 1, some "15:23:00", none)
#guard parse "1130" .time == none
#guard (parse "T1130" .time).isSome

-- A year-month or month-day string takes only the ISO calendar, unless
-- it is a whole date.
#guard parse "2020-01" .yearMonth == some (some 2020, 1, 1, none, none)
#guard parse "2020-01[u-ca=gregory]" .yearMonth == none
#guard parse "2020-01-01[u-ca=gregory]" .yearMonth == some (some 2020, 1, 1, none, some "gregory")
#guard parse "--11-18" .monthDay == some (none, 11, 18, none, none)
#guard parse "1118" .monthDay == some (none, 11, 18, none, none)
#guard parse "02-30" .monthDay == none

-- Annotations: an unknown critical one is refused, the first calendar
-- wins, and two calendars are refused when either is critical.
#guard parse "1976-11-18[!foo=bar]" (.dateTime false) == none
#guard parse "1976-11-18[foo=bar][u-ca=iso8601][u-ca=gregory]" (.dateTime false)
  == some (some 1976, 11, 18, none, some "iso8601")
#guard parse "1976-11-18[u-ca=iso8601][!u-ca=gregory]" (.dateTime false) == none

-- A zoned string requires the time zone annotation.
#guard (parse "1976-11-18T12:00[+01:00]" (.dateTime true)).isSome
#guard parse "1976-11-18T12:00" (.dateTime true) == none

/-! ## Reading duration strings -/

private def duration (s : String) : Option String :=
  (parseDuration s.toList).map (·.format .auto)

#guard duration "P1Y2M3W4DT5H6M7.008009001S" == some "P1Y2M3W4DT5H6M7.008009001S"
-- A fractional hour or minute spills into the smaller units exactly.
#guard duration "-PT1.5H" == some "-PT1H30M"
#guard duration "pt1,5m" == some "PT1M30S"
#guard duration "PT0.999999999H" == some "PT59M59.9999964S"
-- The specification's own example of why the arithmetic is exact.
#guard duration "PT46H66M71.50040904S" == some "PT46H66M71.50040904S"
-- Outside the grammar: nothing after a designator, a fraction that is
-- not last, units out of order.
#guard duration "P" == none
#guard duration "PT" == none
#guard duration "P1DT" == none
#guard duration "PT1.5H2M" == none
#guard duration "P1M1Y" == none

/-! ## Wall-clock arithmetic -/

-- Adding past midnight wraps and counts the day.
#guard addTime { hour := 23, minute := 30 } 3600000000000 == (1, { hour := 0, minute := 30 })
#guard addTime {} (-1) == (-1, { hour := 23, minute := 59, second := 59, millisecond := 999,
                                 microsecond := 999, nanosecond := 999 })
#guard differenceTime { hour := 1 } { minute := 30 } == -1800000000000
-- Rounding touches only the unit and what is below it, and carries.
#guard roundTime { hour := 3, minute := 34, second := 56, millisecond := 987 } 1 .second .halfExpand
  == (0, { hour := 3, minute := 34, second := 57 })
#guard roundTime { hour := 3, minute := 34, second := 56 } 15 .minute .halfExpand
  == (0, { hour := 3, minute := 30 })
#guard roundTime { hour := 23, minute := 59, second := 59, millisecond := 500 } 1 .second .ceil
  == (1, {})
#guard roundTime { hour := 12 } 1 .day .halfExpand == (1, {})

/-! ## Date arithmetic -/

private def ymd (y m d : Int) : IsoDate := { year := y, month := m, day := d }

-- Months first, the day constrained into the month it lands in, then days.
#guard dateAdd (ymd 2020 1 31) { months := 1 } .constrain == some (ymd 2020 2 29)
#guard dateAdd (ymd 2020 1 31) { months := 1 } .reject == none
#guard dateAdd (ymd 2020 1 31) { months := 1, days := 1 } .constrain == some (ymd 2020 3 1)
#guard dateAdd (ymd 2020 2 29) { years := 1 } .constrain == some (ymd 2021 2 28)
#guard dateAdd (ymd 2020 12 25) { weeks := 1, days := 1 } .constrain == some (ymd 2021 1 2)
#guard dateAdd (ymd 2020 3 31) { months := -1 } .constrain == some (ymd 2020 2 29)
#guard dateAdd (ymd 275760 9 13) { days := 1 } .constrain == none

-- A difference is whole years, then whole months, then days, in the direction of travel.
#guard dateUntil (ymd 2020 1 31) (ymd 2021 3 1) .year == { years := 1, months := 1, days := 1 }
#guard dateUntil (ymd 2020 1 31) (ymd 2021 3 1) .month == { months := 13, days := 1 }
#guard dateUntil (ymd 2020 1 31) (ymd 2021 3 1) .week == { weeks := 56, days := 3 }
#guard dateUntil (ymd 2020 1 31) (ymd 2021 3 1) .day == { days := 395 }
#guard dateUntil (ymd 2021 3 1) (ymd 2020 1 31) .year == { years := -1, months := -1, days := -1 }
#guard dateUntil (ymd 2020 2 29) (ymd 2021 2 28) .year == { months := 11, days := 30 }
#guard dateUntil (ymd 2019 12 31) (ymd 2020 1 1) .year == { days := 1 }
#guard dateUntil (ymd 2020 1 1) (ymd 2020 1 1) .year == {}

/-! ## Calendar fields -/

/-- Equality on a fields result, for the guards below. -/
private def same (a b : Except FieldError IsoDate) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

#guard parseMonthCode "M02" == some (2, false)
#guard parseMonthCode "M05L" == some (5, true)
#guard parseMonthCode "M00" == none && parseMonthCode "m02" == none && parseMonthCode "M2" == none
#guard monthCode 7 == "M07"

#guard same (({ year := some 2020, month := some 2, day := some 30 } : CalendarFields).toDate .constrain)
  (.ok (ymd 2020 2 29))
#guard same (({ year := some 2020, month := some 2, day := some 30 } : CalendarFields).toDate .reject)
  (.error .range)
#guard same (({ year := some 2020, monthCode := some "M02", day := some 3 } : CalendarFields).toDate
  .constrain)
  (.ok (ymd 2020 2 3))
-- A month and a month code must agree; a leap month and a thirteenth do not exist.
#guard same (({ year := some 2020, month := some 3, monthCode := some "M02", day := some 3 }
  : CalendarFields).toDate .constrain)
  (.error .range)
#guard same (({ year := some 2020, monthCode := some "M13", day := some 3 } : CalendarFields).toDate
  .constrain)
  (.error .range)
#guard same (({ year := some 2020, monthCode := some "M02L", day := some 3 } : CalendarFields).toDate
  .constrain)
  (.error .range)
#guard same (({ year := some 2020, day := some 3 } : CalendarFields).toDate .constrain)
  (.error .type)
#guard same (({ month := some 2, day := some 3 } : CalendarFields).toDate .constrain)
  (.error .type)
-- A month-day is kept in 1972, a leap year, whatever year regulated it.
#guard same (({ month := some 2, day := some 30 } : CalendarFields).toMonthDay .constrain)
  (.ok (ymd 1972 2 29))
#guard same (({ year := some 2021, month := some 2, day := some 30 } : CalendarFields).toMonthDay
  .constrain)
  (.ok (ymd 1972 2 28))
#guard same (({ year := some 2021, month := some 14 } : CalendarFields).toYearMonth .constrain)
  (.ok (ymd 2021 12 1))
#guard (CalendarFields.merge { year := some 2020, monthCode := some "M02", day := some 3 }
  { month := some 5 }) == { year := some 2020, month := some 5, day := some 3 }

#guard canonicalizeCalendar "ISO8601" == some "iso8601" && canonicalizeCalendar "gregory" == none
#guard parseCalendarString "2020-01-01[u-ca=iso8601]" == some "iso8601"
#guard parseCalendarString "2020-01-01" == some "iso8601"
#guard parseCalendarString "iso8601" == some "iso8601" && parseCalendarString "" == none

/-! ## Durations relative to a date -/

private def atTime (y m d : Int) (time : IsoTime := {}) : IsoDateTime := { date := ymd y m d, time }

#guard dateDurationDays { months := 1, days := 2 } (ymd 2020 2 1) == some 31
#guard differenceIsoDateTime (atTime 2020 1 1 { hour := 12 }) (atTime 2020 1 3 { hour := 6 }) .day
  == { date := { days := 1 }, time := 18 * 3600000000000 }
#guard differenceIsoDateTime (atTime 2020 1 1) (atTime 2021 3 1 { hour := 1 }) .hour
  == { time := (425 * 24 + 1) * 3600000000000 }
-- Rounding to months asks where the end falls between two month boundaries.
#guard differencePlainDateTimeWithRounding (atTime 2020 1 1) (atTime 2020 2 16) .month 1 .month .halfExpand
  == some { date := { months := 2 } }
#guard differencePlainDateTimeWithRounding (atTime 2020 1 1) (atTime 2020 2 15) .month 1 .month .halfExpand
  == some { date := { months := 1 } }
-- Rounding up eleven months and most of another carries into the year.
#guard differencePlainDateTimeWithRounding (atTime 2020 1 1) (atTime 2020 12 20) .year 1 .month .halfExpand
  == some { date := { years := 1 } }
#guard differencePlainDateTimeWithRounding (atTime 2020 1 1) (atTime 2020 1 2 { hour := 13 }) .day 1 .day
  .halfExpand == some { date := { days := 2 } }
-- A total is exact: 45 days of the 366 in 2020.
#guard differencePlainDateTimeWithTotal (atTime 2020 1 1) (atTime 2020 2 15) .year
  == some (45 * 86400000000000, 366 * 86400000000000)
#guard differencePlainDateTimeWithTotal (atTime 2020 1 1) (atTime 2020 1 2 { hour := 12 }) .day
  == some (36 * 3600000000000, 86400000000000)
-- Exactly one month, rounded up to weeks: no spurious week, because the
-- window starts a month in rather than at the origin.
#guard differencePlainDateTimeWithRounding (atTime 2012 1 1) (atTime 2012 2 1) .month 1 .week .ceil
  == some { date := { months := 1 } }

/-! ## Date-times, year-months, and month-days -/

-- Rounding a time up past midnight moves the date.
#guard roundIsoDateTime (atTime 2020 12 31 { hour := 23, minute := 59 }) 1 .hour .halfExpand
  == atTime 2021 1 1
#guard roundIsoDateTime (atTime 2020 1 31 { hour := 11, minute := 59 }) 1 .day .halfExpand
  == atTime 2020 1 31
-- The time is added first; the day it carries is added with the date part.
#guard addDurationToDateTime (atTime 2020 1 31 { hour := 13 }) { months := 1, days := 1, hours := 12 }
  .constrain == some (atTime 2020 3 2 { hour := 1 })
#guard addDurationToDateTime (atTime 2020 1 31) { months := 1 } .reject == none
#guard addDurationToDateTime (atTime 275760 9 13) { days := 1 } .constrain == none

private def sameDateTime (a b : Except FieldError IsoDateTime) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

#guard sameDateTime
  (interpretDateTimeFields { year := some 2020, month := some 2, day := some 30 } { hour := 25 }
    .constrain) (.ok (atTime 2020 2 29 { hour := 23 }))
#guard sameDateTime
  (interpretDateTimeFields { year := some 2020, month := some 2, day := some 29 } { hour := 25 }
    .reject) (.error .range)
#guard sameDateTime (interpretDateTimeFields { year := some 2020, day := some 1 } {} .constrain)
  (.error .type)

-- A year-month is added to from its first day, and takes no weeks or days.
#guard addDurationToYearMonth (ymd 2020 2 1) { months := 11 } .constrain == some (ymd 2021 1 1)
#guard addDurationToYearMonth (ymd 2020 2 1) { years := -1 } .constrain == some (ymd 2019 2 1)
#guard addDurationToYearMonth (ymd 2020 2 1) { days := 1 } .constrain == none
#guard addDurationToYearMonth (ymd 2020 2 1) { hours := 24 } .constrain == none

#guard differenceYearMonth (ymd 2020 2 1) (ymd 2021 5 1) .year 1 .month .trunc
  == some { date := { years := 1, months := 3 } }
#guard differenceYearMonth (ymd 2020 2 1) (ymd 2021 5 1) .month 1 .month .trunc
  == some { date := { months := 15 } }
#guard differenceYearMonth (ymd 2020 2 1) (ymd 2021 5 1) .year 1 .year .halfExpand
  == some { date := { years := 1 } }
#guard differenceYearMonth (ymd 2020 2 1) (ymd 2021 9 1) .year 1 .year .halfExpand
  == some { date := { years := 2 } }
-- The reference day plays no part.
#guard differenceYearMonth (ymd 2020 2 20) (ymd 2020 3 5) .year 1 .month .trunc
  == some { date := { months := 1 } }

/-! ## Time zones -/

#guard TimeZone.ofIdentifier? "UTC" == some .utc
-- A name matches in any ASCII case, and `UTC` is the only name.
#guard TimeZone.ofIdentifier? "uTc" == some .utc
#guard TimeZone.ofIdentifier? "Etc/UTC" == none
#guard TimeZone.ofIdentifier? "Europe/Vienna" == none
#guard TimeZone.ofIdentifier? "+01:00" == some (.offset 60)
#guard TimeZone.ofIdentifier? "-0330" == some (.offset (-210))
#guard TimeZone.ofIdentifier? "+23" == some (.offset 1380)
-- An offset time zone has no seconds.
#guard TimeZone.ofIdentifier? "+01:00:00" == none
#guard TimeZone.ofIdentifier? "+24:00" == none
#guard TimeZone.ofIdentifier? "" == none

#guard (TimeZone.offset 60).id == "+01:00"
#guard (TimeZone.offset (-210)).id == "-03:30"
#guard (TimeZone.offset 0).id == "+00:00"
#guard TimeZone.utc.id == "UTC"
-- `+00:00` and `UTC` are different zones with the same offset.
#guard TimeZone.offset 0 != TimeZone.utc

-- An ISO string names a zone by its annotation first, then `Z`, then its offset.
#guard TimeZone.ofString? "1976-11-18T15:23+01:00[UTC]" == some .utc
#guard TimeZone.ofString? "1976-11-18T15:23Z[-08:00]" == some (.offset (-480))
#guard TimeZone.ofString? "1976-11-18T15:23Z" == some .utc
#guard TimeZone.ofString? "1976-11-18T15:23-05:30" == some (.offset (-330))
#guard TimeZone.ofString? "1976-11-18T15:23+01:00[Europe/Vienna]" == none
-- A string with neither has no zone, and an offset with seconds is not one.
#guard TimeZone.ofString? "1976-11-18T15:23" == none
#guard TimeZone.ofString? "1976-11-18T15:23-05:30:01" == none
#guard TimeZone.ofString? "1976-11-18T15:23-05:30:01[UTC]" == some .utc

#guard parseUtcOffset? "+01:00" == some 3600000000000
#guard parseUtcOffset? "-00:00:00.000000001" == some (-1)
#guard parseUtcOffset? "+0130" == some 5400000000000
#guard parseUtcOffset? "+01:30:15" (subMinutePrecision := false) == none
#guard parseUtcOffset? "01:00" == none

#guard formatUtcOffsetNanoseconds 3600000000000 == "+01:00"
#guard formatUtcOffsetNanoseconds (-1) == "-00:00:00.000000001"
#guard formatUtcOffsetNanoseconds (-5415000000000) == "-01:30:15"
#guard formatDateTimeUtcOffsetRounded 29999999999 == "+00:00"
#guard formatDateTimeUtcOffsetRounded 30000000000 == "+00:01"
#guard formatDateTimeUtcOffsetRounded (-30000000000) == "-00:01"

#guard TimeZone.utc.isoDateTimeFor 0 == { date := ⟨1970, 1, 1⟩, time := {} }
#guard (TimeZone.offset (-60)).isoDateTimeFor 0 == { date := ⟨1969, 12, 31⟩, time := { hour := 23 } }
#guard TimeZone.utc.isoDateTimeFor (-1) ==
  { date := ⟨1969, 12, 31⟩,
    time := { hour := 23, minute := 59, second := 59, millisecond := 999, microsecond := 999,
              nanosecond := 999 } }
#guard (TimeZone.offset 60).epochNanosecondsFor? { date := ⟨1970, 1, 1⟩, time := { hour := 1 } }
  == some 0
-- A wall-clock time converts back to the exact time it came from.
#guard (TimeZone.offset 345).epochNanosecondsFor?
  ((TimeZone.offset 345).isoDateTimeFor 217175010123456789) == some 217175010123456789
-- The first and last instants, and a nanosecond beyond each.
#guard TimeZone.utc.epochNanosecondsFor? { date := ⟨-271821, 4, 20⟩, time := {} }
  == some (-nsMaxInstant)
#guard TimeZone.utc.epochNanosecondsFor? { date := ⟨275760, 9, 13⟩, time := {} }
  == some nsMaxInstant
#guard TimeZone.utc.epochNanosecondsFor? { date := ⟨275760, 9, 13⟩, time := { nanosecond := 1 } }
  == none
#guard (TimeZone.offset 1).epochNanosecondsFor? { date := ⟨-271821, 4, 20⟩, time := {} } == none
#guard (TimeZone.offset 60).startOfDay? ⟨1970, 1, 1⟩ == some (-3600000000000)

/-! ## Exact times -/

#guard nsMaxInstant == 8640000000000000000000
#guard isValidEpochNanoseconds nsMaxInstant
#guard !isValidEpochNanoseconds (nsMaxInstant + 1)
#guard isValidEpochNanoseconds (-nsMaxInstant)
#guard !isValidEpochNanoseconds (-nsMaxInstant - 1)

#guard parseInstant? "1976-11-18T15:23:30.123456789+01:00" == some 217175010123456789
#guard parseInstant? "1976-11-18T14:23:30.123456789Z" == some 217175010123456789
#guard parseInstant? "19761118T142330.123456789z[Europe/Vienna][u-ca=gregory]"
  == some 217175010123456789
-- An instant's offset may have seconds.
#guard parseInstant? "1970-01-01T00:00:00+00:00:00.000000001" == some (-1)
-- Without `Z` or an offset a string is not an exact time.
#guard parseInstant? "1976-11-18T14:23:30" == none
#guard parseInstant? "1976-11-18" == none
#guard parseInstant? "-271821-04-20T00:00Z" == some (-nsMaxInstant)
#guard parseInstant? "-271821-04-19T23:00-01:00" == some (-nsMaxInstant)
#guard parseInstant? "-271821-04-19T23:59:59.999999999Z" == none
#guard parseInstant? "+275760-09-13T00:00Z" == some nsMaxInstant
#guard parseInstant? "+275760-09-13T00:00:00.000000001Z" == none

#guard formatInstant 217175010123456789 none .auto == "1976-11-18T14:23:30.123456789Z"
#guard formatInstant 217175010123456789 (some .utc) .auto == "1976-11-18T14:23:30.123456789+00:00"
#guard formatInstant 217175010123456789 (some (.offset 60)) (.digits 0)
  == "1976-11-18T15:23:30+01:00"
#guard formatInstant 0 none .minute == "1970-01-01T00:00Z"
#guard formatInstant (-nsMaxInstant) none .auto == "-271821-04-20T00:00:00Z"

#guard compareEpochNanoseconds 1 2 == -1
#guard compareEpochNanoseconds 2 2 == 0
#guard addInstant? nsMaxInstant 1 == none
#guard addInstant? nsMaxInstant (-1) == some (nsMaxInstant - 1)

-- The floor, on either side of the epoch.
#guard epochMilliseconds 1999999 == 1
#guard epochMilliseconds (-1) == -1
-- Rounding down is toward the beginning of time, not toward zero.
#guard roundInstant (-1) 1 .second .floor == -1000000000
#guard roundInstant (-1) 1 .second .trunc == -1000000000
#guard roundInstant (-1) 1 .second .ceil == 0
#guard roundInstant (-1500000000) 1 .second .halfExpand == -1000000000
#guard roundInstant 1500000000 1 .second .halfExpand == 2000000000
#guard roundInstant 2500000000 1 .second .halfEven == 2000000000
#guard roundInstant 90000000000 2 .minute .halfExpand == 120000000000

-- A difference rounds toward zero under `trunc`, whichever way it points.
#guard differenceInstant 0 1500000000 1 .second .trunc == { time := 1000000000 }
#guard differenceInstant 1500000000 0 1 .second .trunc == { time := -1000000000 }
#guard differenceInstant (-nsMaxInstant) nsMaxInstant 1 .nanosecond .halfExpand
  == { time := 2 * nsMaxInstant }

/-! ## A wall-clock time in a zone -/

/-- An answer or a refusal, compared. -/
private instance : BEq (Except ZonedError Int) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private def nov18 : IsoDate := ⟨1976, 11, 18⟩
private def t1523 : IsoTime := { hour := 15, minute := 23 }
/-- 1976-11-18T14:23Z. -/
private def ns1423 : Int := 217175010000000000 - 30000000000

-- No offset stated: the wall-clock time in the zone decides.
#guard interpretIsoDateTimeOffset nov18 (some t1523) .wall 0 (.offset 60) .reject false
  == .ok ns1423
-- A `Z` is the exact time, whatever the zone.
#guard interpretIsoDateTimeOffset nov18 (some t1523) .exact 0 (.offset 60) .reject false
  == .ok (ns1423 + 3600000000000)
-- A stated offset that is the zone's agrees with the wall-clock time.
#guard interpretIsoDateTimeOffset nov18 (some t1523) .option 3600000000000 (.offset 60) .reject
  false == .ok ns1423
-- One that is not is refused, used, ignored, or overruled, as the option says.
#guard interpretIsoDateTimeOffset nov18 (some t1523) .option 0 (.offset 60) .reject false
  == .error .offset
#guard interpretIsoDateTimeOffset nov18 (some t1523) .option 0 (.offset 60) .use false
  == .ok (ns1423 + 3600000000000)
#guard interpretIsoDateTimeOffset nov18 (some t1523) .option 0 (.offset 60) .ignore false
  == .ok ns1423
#guard interpretIsoDateTimeOffset nov18 (some t1523) .option 0 (.offset 60) .prefer false
  == .ok ns1423
-- No time at all is the start of the day in the zone.
#guard interpretIsoDateTimeOffset nov18 none .wall 0 (.offset 60) .reject false
  == .ok (ns1423 - (15 * 60 + 23) * 60000000000)
-- Past the last instant there is no exact time to answer.
#guard interpretIsoDateTimeOffset ⟨275760, 9, 13⟩ (some { nanosecond := 1 }) .wall 0 .utc .reject
  false == .error .range
#guard interpretIsoDateTimeOffset ⟨275760, 9, 13⟩ (some {}) .exact (-1) .utc .reject false
  == .error .range

-- With an offset to check, the wall-clock date must itself be within 10⁸ days
-- of the epoch, though the exact time it means is the first instant.
#guard interpretIsoDateTimeOffset ⟨-271821, 4, 19⟩ (some { hour := 23 }) .option
  (-3600000000000) (.offset (-60)) .reject true == .error .range
#guard interpretIsoDateTimeOffset ⟨-271821, 4, 19⟩ (some { hour := 23 }) .option
  (-3600000000000) (.offset (-60)) .use true == .ok (-nsMaxInstant)
#guard interpretIsoDateTimeOffset ⟨275760, 9, 13⟩ (some { hour := 1 }) .option
  3600000000000 (.offset 60) .reject true == .ok nsMaxInstant

#guard formatZonedDateTime ns1423 (.offset 60) .auto .auto .auto true
  == "1976-11-18T15:23:00+01:00[+01:00]"
#guard formatZonedDateTime ns1423 .utc .auto .auto .auto true == "1976-11-18T14:23:00+00:00[UTC]"
#guard formatZonedDateTime ns1423 .utc .minute .always .critical false
  == "1976-11-18T14:23[!UTC][u-ca=iso8601]"
#guard formatZonedDateTime ns1423 .utc .auto .never .never true == "1976-11-18T14:23:00+00:00"
-- The exact time is rounded, not the wall-clock time: they agree when the offset is whole minutes.
#guard formatZonedDateTime (ns1423 + 1) (.offset (-210)) (.digits 0) .auto .auto true 1 .second .ceil
  == "1976-11-18T10:53:01-03:30[-03:30]"

-- Every day is 24 hours long, until the days run out.
#guard dayLengthNanoseconds? (.offset 60) ns1423 == some nsPerDay
#guard dayLengthNanoseconds? .utc nsMaxInstant == none

/-! ## Arithmetic in a zone -/

/-- 1970-01-31T12:00 in `+01:00`. -/
private def jan31 : Int := (30 * 24 + 11) * 3600000000000
private def plus1 : TimeZone := .offset 60

-- The date part is added on the wall clock, constrained, and the time part in exact time.
#guard (addZonedDateTime? jan31 plus1 { date := { months := 1 }, time := 3600000000000 } .constrain
    ).map plus1.isoDateTimeFor == some { date := ⟨1970, 2, 28⟩, time := { hour := 13 } }
#guard addZonedDateTime? jan31 plus1 { date := { months := 1 } } .reject == none
#guard addZonedDateTime? jan31 plus1 { time := 1 } .constrain == some (jan31 + 1)
#guard addZonedDateTime? nsMaxInstant .utc { time := 1 } .constrain == none
#guard addZonedDateTime? 0 .utc { date := { days := 100000001 } } .constrain == none

-- Within one wall-clock day a difference is exact time; across days it is
-- days on the wall clock and the time left over.
#guard differenceZonedDateTime jan31 (jan31 + 3600000000000) plus1 .year
  == some { time := 3600000000000 }
#guard differenceZonedDateTime jan31 (jan31 + 25 * 3600000000000) plus1 .day
  == some { date := { days := 1 }, time := 3600000000000 }
#guard differenceZonedDateTime jan31 (jan31 + 23 * 3600000000000) plus1 .day
  == some { time := 23 * 3600000000000 }
#guard differenceZonedDateTime (jan31 + 25 * 3600000000000) jan31 plus1 .day
  == some { date := { days := -1 }, time := -3600000000000 }
#guard differenceZonedDateTime jan31 (jan31 + 29 * nsPerDay) plus1 .month
  == some { date := { months := 1, days := 1 } }

#guard differenceZonedDateTimeWithRounding jan31 (jan31 + 36 * 3600000000000) plus1 .day 1 .day
  .halfExpand == some { date := { days := 2 } }
#guard differenceZonedDateTimeWithRounding jan31 (jan31 + 36 * 3600000000000) plus1 .hour 1 .hour
  .trunc == some { time := 36 * 3600000000000 }
-- A window that ends past the last instant has no exact time to end at.
#guard differenceZonedDateTimeWithRounding 0 5 .utc .day 100000001 .day .trunc == none
#guard differenceZonedDateTimeWithRounding 0 5 .utc .day 100000000 .day .expand
  == some { date := { days := 100000000 } }
#guard differenceZonedDateTimeWithTotal jan31 (jan31 + 36 * 3600000000000) plus1 .day
  == some (129600000000000, 86400000000000)
#guard differenceZonedDateTimeWithTotal jan31 (jan31 + 36 * 3600000000000) plus1 .hour
  == some (36 * 3600000000000, 3600000000000)

-- To a day: between this day's start and the next's, in the zone.
#guard (roundZonedDateTime? jan31 plus1 1 .day .halfExpand).map plus1.isoDateTimeFor
  == some { date := ⟨1970, 2, 1⟩, time := {} }
#guard (roundZonedDateTime? (jan31 - 1) plus1 1 .day .halfExpand).map plus1.isoDateTimeFor
  == some { date := ⟨1970, 1, 31⟩, time := {} }
#guard roundZonedDateTime? (jan31 + 1799000000000) plus1 1 .hour .halfExpand == some jan31
#guard roundZonedDateTime? jan31 plus1 1 .nanosecond .halfExpand == some jan31
#guard roundZonedDateTime? nsMaxInstant .utc 1 .day .ceil == none

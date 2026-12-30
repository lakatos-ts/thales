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

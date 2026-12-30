import Std.Time

/-! The ISO 8601 calendar and the wall-clock time, as Temporal reads them.

Everything here is a total, computable function over `Int`: no `Float`,
no object, no error value richer than `Option`. The evaluator's natives
(`Tarski/`) turn JavaScript values into these records and back, and
decide which `RangeError` a `none` is.

Day counting is `Std.Time`'s: `epochDays` and `ofEpochDays` go through
`Std.Time.PlainDate`, the proleptic Gregorian calendar the specification
means by "ISO 8601 calendar". What is Temporal's own is here: the range
limits, the `constrain`/`reject` overflow rule, ISO week numbering as the
specification writes it, and time-of-day balancing.

Names follow the Temporal specification's abstract operations, which are
named in each docstring. -/

namespace Js.Temporal

/-- An ISO Date Record: a year, a month, and a day. Not necessarily a
valid date; `IsoDate.isValid` says whether it is. -/
structure IsoDate where
  year : Int
  month : Int
  day : Int
deriving Repr, DecidableEq, Inhabited

/-- A Time Record without its `[[Days]]` overflow field. -/
structure IsoTime where
  hour : Int := 0
  minute : Int := 0
  second : Int := 0
  millisecond : Int := 0
  microsecond : Int := 0
  nanosecond : Int := 0
deriving Repr, DecidableEq, Inhabited

/-- An ISO Date-Time Record. -/
structure IsoDateTime where
  date : IsoDate
  time : IsoTime
deriving Repr, DecidableEq, Inhabited

/-- The `overflow` option: what to do with an out-of-range field. -/
inductive Overflow where
  | constrain | reject
deriving Repr, DecidableEq, Inhabited

def nsPerDay : Int := 86400000000000

/-- MathematicalInLeapYear, as a `Bool`. -/
def isLeapYear (year : Int) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- MathematicalDaysInYear. -/
def daysInYear (year : Int) : Int := if isLeapYear year then 366 else 365

/-- ISODaysInMonth. `month` outside 1–12 answers 0. -/
def daysInMonth (year month : Int) : Int :=
  if month == 2 then (if isLeapYear year then 29 else 28)
  else if month == 4 || month == 6 || month == 9 || month == 11 then 30
  else if 1 ≤ month && month ≤ 12 then 31
  else 0

/-- IsValidISODate. -/
def IsoDate.isValid (d : IsoDate) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

/-- IsValidTime. -/
def IsoTime.isValid (t : IsoTime) : Bool :=
  0 ≤ t.hour && t.hour ≤ 23 && 0 ≤ t.minute && t.minute ≤ 59 && 0 ≤ t.second && t.second ≤ 59 &&
  0 ≤ t.millisecond && t.millisecond ≤ 999 && 0 ≤ t.microsecond && t.microsecond ≤ 999 &&
  0 ≤ t.nanosecond && t.nanosecond ≤ 999

/-- BalanceISOYearMonth: a month outside 1–12 carried into the year. -/
def balanceYearMonth (year month : Int) : Int × Int :=
  (year + Int.fdiv (month - 1) 12, Int.fmod (month - 1) 12 + 1)

/-- Days from 1970-01-01 to the first of a month in 1–12. -/
private def epochDaysOfMonthStart (year month : Int) : Int :=
  if h : 1 ≤ month ∧ month ≤ 12 then
    (Std.Time.PlainDate.ofYearMonthDayClip (Std.Time.Year.Offset.ofInt year)
      (Std.Time.Month.Ordinal.ofInt month h) (Std.Time.Day.Ordinal.ofNat 1)).toEpochDay.val
  else 0

/-- ISODateToEpochDays, with the month counted from 1. Total: a month
outside 1–12 is balanced into the year and a day outside the month counts
on from its first, as the specification's MakeDay does. -/
def epochDays (year month day : Int) : Int :=
  let (y, m) := balanceYearMonth year month
  epochDaysOfMonthStart y m + (day - 1)

def IsoDate.epochDays (d : IsoDate) : Int := Js.Temporal.epochDays d.year d.month d.day

/-- The date a count of days from 1970-01-01 names. -/
def IsoDate.ofEpochDays (days : Int) : IsoDate :=
  let p := Std.Time.PlainDate.ofEpochDay (Std.Time.Day.Offset.ofInt days)
  { year := p.year.toInt, month := p.month.val, day := p.day.val }

/-- BalanceISODate: any year, month, and day, as the valid date they
count to. -/
def balanceDate (year month day : Int) : IsoDate :=
  IsoDate.ofEpochDays (epochDays year month day)

/-- RegulateISODate. `constrain` clamps the month and then the day;
`reject` answers `none` for an invalid date. -/
def regulateDate (year month day : Int) : Overflow → Option IsoDate
  | .constrain =>
    let m := max 1 (min 12 month)
    some { year, month := m, day := max 1 (min (daysInMonth year m) day) }
  | .reject =>
    let d : IsoDate := { year, month, day }
    if d.isValid then some d else none

/-- CompareISODate: -1, 0, or 1. -/
def IsoDate.compare (a b : IsoDate) : Int :=
  if a.year != b.year then (if a.year < b.year then -1 else 1)
  else if a.month != b.month then (if a.month < b.month then -1 else 1)
  else if a.day != b.day then (if a.day < b.day then -1 else 1)
  else 0

/-- ISODayOfWeek: 1 for Monday through 7 for Sunday. -/
def IsoDate.dayOfWeek (d : IsoDate) : Int :=
  -- 1970-01-01 was a Thursday.
  Int.fmod (d.epochDays + 3) 7 + 1

/-- ISODayOfYear. -/
def IsoDate.dayOfYear (d : IsoDate) : Int :=
  d.epochDays - Js.Temporal.epochDays d.year 1 1 + 1

/-- ISOWeekOfYear: the ISO week number and the year that week belongs
to, which is the neighboring year for a few days around the new year. -/
def IsoDate.weekOfYear (d : IsoDate) : Int × Int :=
  let wednesday := 3
  let thursday := 4
  let daysInWeek := 7
  let maxWeekNumber := 53
  let dayOfYear := d.dayOfYear
  let dayOfWeek := d.dayOfWeek
  let week := Int.fdiv (dayOfYear + daysInWeek - dayOfWeek + wednesday) daysInWeek
  if week < 1 then
    -- The last week of the previous year: 53 when this year began on a
    -- Friday, or on a Saturday after a leap year; otherwise 52.
    let jan1st := ({ year := d.year, month := 1, day := 1 } : IsoDate).dayOfWeek
    if jan1st == 5 then (maxWeekNumber, d.year - 1)
    else if jan1st == 6 && isLeapYear (d.year - 1) then (maxWeekNumber, d.year - 1)
    else (maxWeekNumber - 1, d.year - 1)
  else if week == maxWeekNumber && daysInYear d.year - dayOfYear < thursday - dayOfWeek then
    (1, d.year + 1)
  else (week, d.year)

/-- A time of day in nanoseconds since midnight. -/
def IsoTime.toNanoseconds (t : IsoTime) : Int :=
  ((((t.hour * 60 + t.minute) * 60 + t.second) * 1000 + t.millisecond) * 1000 + t.microsecond) * 1000
    + t.nanosecond

/-- BalanceTime on a nanosecond count: the days it overflows by, either
way, and the time of day left. -/
def IsoTime.ofNanoseconds (ns : Int) : Int × IsoTime :=
  let days := Int.fdiv ns nsPerDay
  let r := Int.fmod ns nsPerDay
  (days,
    { hour := r / 3600000000000, minute := r / 60000000000 % 60, second := r / 1000000000 % 60,
      millisecond := r / 1000000 % 1000, microsecond := r / 1000 % 1000, nanosecond := r % 1000 })

/-- BalanceTime: any six fields, as a day overflow and a valid time. -/
def balanceTime (t : IsoTime) : Int × IsoTime := IsoTime.ofNanoseconds t.toNanoseconds

/-- RegulateTime. `constrain` clamps each field; `reject` answers `none`
for an invalid time. -/
def regulateTime (t : IsoTime) : Overflow → Option IsoTime
  | .constrain =>
    let clamp (lo hi x : Int) := max lo (min hi x)
    some { hour := clamp 0 23 t.hour, minute := clamp 0 59 t.minute, second := clamp 0 59 t.second,
           millisecond := clamp 0 999 t.millisecond, microsecond := clamp 0 999 t.microsecond,
           nanosecond := clamp 0 999 t.nanosecond }
  | .reject => if t.isValid then some t else none

/-- CompareTimeRecord: -1, 0, or 1. -/
def IsoTime.compare (a b : IsoTime) : Int :=
  let x := a.toNanoseconds
  let y := b.toNanoseconds
  if x < y then -1 else if x > y then 1 else 0

/-- Nanoseconds from the epoch to a wall-clock date and time read as UTC
(GetUTCEpochNanoseconds). -/
def IsoDateTime.epochNanoseconds (dt : IsoDateTime) : Int :=
  dt.date.epochDays * nsPerDay + dt.time.toNanoseconds

/-- ISODateTimeWithinLimits: strictly within a day of the representable
instants, which run 10⁸ days either side of the epoch. -/
def IsoDateTime.withinLimits (dt : IsoDateTime) : Bool :=
  let limit := (100000000 + 1) * nsPerDay
  let ns := dt.epochNanoseconds
  ns > -limit && ns < limit

/-- ISODateWithinLimits: the date at noon is within limits. -/
def IsoDate.withinLimits (d : IsoDate) : Bool :=
  ({ date := d, time := { hour := 12 } } : IsoDateTime).withinLimits

/-- ISOYearMonthWithinLimits. -/
def yearMonthWithinLimits (year month : Int) : Bool :=
  if year < -271821 || year > 275760 then false
  else if year == -271821 && month < 4 then false
  else if year == 275760 && month > 9 then false
  else true

/-- CompareISODateTime: -1, 0, or 1. -/
def IsoDateTime.compare (a b : IsoDateTime) : Int :=
  let c := a.date.compare b.date
  if c != 0 then c else a.time.compare b.time

end Js.Temporal

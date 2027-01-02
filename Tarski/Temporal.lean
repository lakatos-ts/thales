import Tarski.Value

/-! What the `Temporal` natives decide without touching the heap.

`Js/Temporal` is the arithmetic; `Tarski/Eval.lean` reads arguments and
options off values, in the order the specification reads them, and
allocates results. This module is the part between the two that is still
pure: what an option's string means, which units an operation accepts,
and the settings `until`, `since`, and `toString` derive from their
options. Every function here answers `none` (or `false`) where the
specification throws, and the evaluator turns that into the error. -/

namespace Tarski

open Js.Temporal

/-- What GetTemporalUnitValuedOption answers: ~unset~, ~auto~, or a unit. -/
inductive UnitChoice where
  | unset
  | auto
  | unit (u : TimeUnit)
deriving Repr, DecidableEq, Inhabited

/-- The choice a unit option's string spells: `"auto"`, or a unit's
singular or plural name. -/
def UnitChoice.ofName? (name : String) : Option UnitChoice :=
  if name == "auto" then some .auto else (TimeUnit.ofName? name).map .unit

/-- The unit group ValidateTemporalUnitValue checks against. -/
inductive UnitGroup where
  | date | time | dateTime
deriving Repr, DecidableEq, Inhabited

/-- ValidateTemporalUnitValue: ~unset~ always passes, ~auto~ only where the
caller lists it as an extra value, and a unit when its category is in the
group. -/
def UnitChoice.validIn (c : UnitChoice) (group : UnitGroup) (allowAuto : Bool := false) : Bool :=
  match c with
  | .unset => true
  | .auto => allowAuto
  | .unit u =>
    match group with
    | .dateTime => true
    | .date => u.isDate
    | .time => !u.isDate

/-- ValidateTemporalRoundingIncrement. -/
def validRoundingIncrement (increment dividend : Int) (inclusive : Bool) : Bool :=
  let maximum := if inclusive then dividend else dividend - 1
  increment ≤ maximum && dividend % increment == 0

/-- ToSecondsStringPrecisionRecord's answer. -/
structure SecondsPrecision where
  precision : Precision
  unit : TimeUnit
  increment : Int
deriving Repr, DecidableEq, Inhabited

/-- ToSecondsStringPrecisionRecord: a `smallestUnit` decides when there is
one, and the digit count otherwise. The caller has already refused the
units this has no row for. -/
def secondsPrecision (smallestUnit : UnitChoice) (digits : Option Nat) : SecondsPrecision :=
  match smallestUnit with
  | .unit .minute => { precision := .minute, unit := .minute, increment := 1 }
  | .unit .second => { precision := .digits 0, unit := .second, increment := 1 }
  | .unit .millisecond => { precision := .digits 3, unit := .millisecond, increment := 1 }
  | .unit .microsecond => { precision := .digits 6, unit := .microsecond, increment := 1 }
  | .unit .nanosecond => { precision := .digits 9, unit := .nanosecond, increment := 1 }
  | _ =>
    match digits with
    | none => { precision := .auto, unit := .nanosecond, increment := 1 }
    | some 0 => { precision := .digits 0, unit := .second, increment := 1 }
    | some n =>
      if n ≤ 3 then { precision := .digits n, unit := .millisecond, increment := 10 ^ (3 - n) }
      else if n ≤ 6 then { precision := .digits n, unit := .microsecond, increment := 10 ^ (6 - n) }
      else { precision := .digits n, unit := .nanosecond, increment := 10 ^ (9 - n) }

/-- GetDifferenceSettings' answer. -/
structure DifferenceSettings where
  smallestUnit : TimeUnit
  largestUnit : TimeUnit
  roundingMode : RoundingMode
  roundingIncrement : Int
deriving Repr, DecidableEq, Inhabited

/-- GetDifferenceSettings after its four reads: the validation and the
defaults. `none` is its `RangeError`. -/
def differenceSettings (since : Bool) (largestUnit : UnitChoice) (roundingIncrement : Int)
    (roundingMode : RoundingMode) (smallestUnit : UnitChoice) (group : UnitGroup)
    (disallowed : List TimeUnit) (fallbackSmallestUnit smallestLargestDefaultUnit : TimeUnit) :
    Option DifferenceSettings := do
  guard (largestUnit.validIn group true)
  match largestUnit with
  | .unit u => guard (!disallowed.contains u)
  | _ => pure ()
  guard (smallestUnit.validIn group)
  let smallest := match smallestUnit with
    | .unit u => u
    | _ => fallbackSmallestUnit
  guard (!disallowed.contains smallest)
  let defaultLargest := TimeUnit.larger smallestLargestDefaultUnit smallest
  let largest := match largestUnit with
    | .unit u => u
    | _ => defaultLargest
  guard (TimeUnit.larger largest smallest == largest)
  match smallest.maximumRoundingIncrement with
  | some maximum => guard (validRoundingIncrement roundingIncrement maximum false)
  | none => pure ()
  pure { smallestUnit := smallest, largestUnit := largest,
         roundingMode := if since then roundingMode.negate else roundingMode,
         roundingIncrement }

/-- A time's fields and the property each is read from, in the
alphabetical order ToTemporalTimeRecord reads them. -/
def timeFieldNames : List (String × TimeUnit) :=
  [ ("hour", .hour), ("microsecond", .microsecond), ("millisecond", .millisecond),
    ("minute", .minute), ("nanosecond", .nanosecond), ("second", .second) ]

/-- A duration's fields and the property each is read from, in the
alphabetical order ToTemporalPartialDurationRecord reads them. -/
def durationFieldNames : List (String × TimeUnit) :=
  [ ("days", .day), ("hours", .hour), ("microseconds", .microsecond),
    ("milliseconds", .millisecond), ("minutes", .minute), ("months", .month),
    ("nanoseconds", .nanosecond), ("seconds", .second), ("weeks", .week), ("years", .year) ]

/-- A time with one field replaced; a date unit names no field. -/
def timeWith (t : IsoTime) (u : TimeUnit) (v : Int) : IsoTime :=
  match u with
  | .hour => { t with hour := v }
  | .minute => { t with minute := v }
  | .second => { t with second := v }
  | .millisecond => { t with millisecond := v }
  | .microsecond => { t with microsecond := v }
  | .nanosecond => { t with nanosecond := v }
  | _ => t

/-- What PrepareCalendarFields has read so far: the date fields, the time
fields (0 where absent), the offset and the time zone a zoned date-time
is read with, and whether any property was there at all. -/
structure PreparedFields where
  date : CalendarFields := {}
  time : IsoTime := {}
  /-- The time fields that were there, for a `with` that keeps the rest. -/
  timeFields : List (TimeUnit × Int) := []
  /-- The `offset` property, a |UTCOffset| string, when it was there. -/
  offset : Option String := none
  /-- The `timeZone` property, when it was there. -/
  timeZone : Option TimeZone := none
  any : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- A time field recorded. -/
def PreparedFields.withTime (f : PreparedFields) (unit : TimeUnit) (v : Int) : PreparedFields :=
  { f with time := timeWith f.time unit v, timeFields := f.timeFields ++ [(unit, v)] }

/-- The properties a date-time is read from, sorted. -/
def dateTimeFieldNames : List String :=
  [ "day", "hour", "microsecond", "millisecond", "minute", "month", "monthCode", "nanosecond",
    "second", "year" ]

/-- The properties a year-month is read from, sorted. -/
def yearMonthFieldNames : List String := ["month", "monthCode", "year"]

/-- The date-time a |TemporalDateTimeString| without a time zone spells,
midnight when it has no time. Range limits are the caller's. -/
def parseDateTimeString (s : String) : Option IsoDateTime := do
  let record ← parseIsoDateTime s.toList [.dateTime false]
  let _ ← canonicalizeCalendar (record.calendar.getD "iso8601")
  let year ← record.year
  pure { date := { year, month := record.month, day := record.day }, time := record.time.getD {} }

/-- The year-month a |TemporalYearMonthString| spells, its reference day
the first. Range limits are the caller's. -/
def parseYearMonthString (s : String) : Option IsoDate := do
  let record ← parseIsoDateTime s.toList [.yearMonth]
  let _ ← canonicalizeCalendar (record.calendar.getD "iso8601")
  let year ← record.year
  pure { year, month := record.month, day := 1 }

/-- The month-day a |TemporalMonthDayString| spells, in the reference
year 1972. -/
def parseMonthDayString (s : String) : Option IsoDate := do
  let record ← parseIsoDateTime s.toList [.monthDay]
  let _ ← canonicalizeCalendar (record.calendar.getD "iso8601")
  pure { year := 1972, month := record.month, day := record.day }

/-- The properties a date is read from, in the sorted order
PrepareCalendarFields reads them. -/
def dateFieldNames : List String := ["day", "month", "monthCode", "year"]

/-- What GetTemporalRelativeToOption answers when the option is there: the
date a duration's calendar units are measured from, or the zoned
date-time they are, as its exact time and zone. -/
inductive RelativeTo where
  | plain (date : IsoDate)
  | zoned (epochNs : Int) (timeZone : TimeZone)
deriving Repr, DecidableEq, Inhabited

/-- The date, when the answer is a plain one. -/
def RelativeTo.plain? : RelativeTo → Option IsoDate
  | .plain date => some date
  | .zoned _ _ => none

/-- The exact time and zone, when the answer is a zoned one. -/
def RelativeTo.zoned? : RelativeTo → Option (Int × TimeZone)
  | .plain _ => none
  | .zoned epochNs timeZone => some (epochNs, timeZone)

/-- What a `relativeTo` string says, before any exact time is computed: a
plain date, the parts of a zoned date-time, or which `RangeError` it is. -/
inductive RelativeToString where
  | plain (date : IsoDate)
  | zoned (date : IsoDate) (time : Option IsoTime) (offset : Option String) (z : Bool)
      (timeZone : TimeZone)
  /-- Outside the grammar, or naming a calendar there is not. -/
  | invalid
  /-- A time zone annotation naming no zone there is. -/
  | invalidTimeZone (annotation : String)
  /-- A plain date outside the representable range. -/
  | invalidDate
deriving Repr, DecidableEq, Inhabited

/-- GetTemporalRelativeToOption on a string, up to InterpretISODateTimeOffset:
a |TemporalDateTimeString| with or without a time zone annotation. The
zone is understood before the calendar is. -/
def parseRelativeToString (text : String) : RelativeToString :=
  match parseIsoDateTime text.toList [.dateTime true, .dateTime false] with
  | none => .invalid
  | some record =>
    let timeZone : Except String (Option TimeZone) :=
      match record.timeZone.annotation with
      | none => .ok none
      | some annotation => (TimeZone.ofString? annotation).elim (.error annotation) (.ok ∘ some)
    match timeZone with
    | .error annotation => .invalidTimeZone annotation
    | .ok timeZone =>
      match record.year, canonicalizeCalendar (record.calendar.getD "iso8601") with
      | some year, some _ =>
        let date : IsoDate := { year, month := record.month, day := record.day }
        match timeZone with
        | none => if date.withinLimits then .plain date else .invalidDate
        | some timeZone =>
          .zoned date record.time record.timeZone.offset record.timeZone.z timeZone
      | _, _ => .invalid

/-- The properties a `relativeTo` property bag is read from, sorted. -/
def relativeToFieldNames : List String :=
  [ "day", "hour", "microsecond", "millisecond", "minute", "month", "monthCode", "nanosecond",
    "offset", "second", "timeZone", "year" ]

/-- The properties `Temporal.ZonedDateTime.prototype.with` reads, sorted:
a date-time's and the offset, and not the time zone. -/
def zonedDateTimeWithFieldNames : List String :=
  [ "day", "hour", "microsecond", "millisecond", "minute", "month", "monthCode", "nanosecond",
    "offset", "second", "year" ]

/-- The date a |TemporalDateTimeString| without a time zone spells, its
calendar annotation checked. Range limits are the caller's. -/
def parseDateString (s : String) : Option IsoDate := do
  let record ← parseIsoDateTime s.toList [.dateTime false]
  let _ ← canonicalizeCalendar (record.calendar.getD "iso8601")
  let year ← record.year
  pure { year, month := record.month, day := record.day }

/-- A time with each listed field replaced. -/
def timeWithAll (t : IsoTime) (fields : List (TimeUnit × Int)) : IsoTime :=
  fields.foldl (fun t (u, v) => timeWith t u v) t

/-- A duration with each listed field replaced. -/
def durationWithAll (d : Duration) (fields : List (TimeUnit × Int)) : Duration :=
  fields.foldl (fun d (u, v) => d.set u v) d

/-- A duration from the constructor's ten arguments, in its order. -/
def durationOfList (xs : List Int) : Duration :=
  durationWithAll {} (TimeUnit.all.zip xs)

end Tarski

import Js.Temporal.Duration
import Js.Temporal.Parse
import Js.Temporal.Format

/-! The ISO 8601 calendar: date arithmetic and calendar fields.

Intl is outside the model, so `iso8601` is the only calendar there is and
every `Calendar…` operation here is its ISO arm. Date differences follow
the reference implementation's reading of CalendarDateUntil: years and
months are found with ISODateSurpasses, and weeks and days are then a
subtraction of day counts, which is what the specification's remaining
loops compute. -/

namespace Js.Temporal

/-- AddDaysToISODate. -/
def addDays (d : IsoDate) (n : Int) : IsoDate := IsoDate.ofEpochDays (d.epochDays + n)

/-- CompareSurpasses, for a month number: in the ISO calendar a month code
orders as its month does. -/
def compareSurpasses (sign year month day : Int) (target : IsoDate) : Bool :=
  if year != target.year then sign * (year - target.year) > 0
  else if month != target.month then sign * (month - target.month) > 0
  else if day != target.day then sign * (day - target.day) > 0
  else false

/-- ISODateSurpasses with no weeks or days: whether `base` moved by
`years` and `months`, its day unconstrained, is past `target` in the
direction of `sign`. -/
def isoDateSurpasses (sign : Int) (base target : IsoDate) (years months : Int) : Bool :=
  let y0 := base.year + years
  if compareSurpasses sign y0 base.month base.day target then true
  else if months == 0 then false
  else
    let (y, m) := balanceYearMonth y0 (base.month + months)
    compareSurpasses sign y m base.day target

/-- CalendarDateAdd: years and months first, the day regulated into the
month it lands in, then weeks and days. `none` is the `RangeError`, for a
day `reject` refuses or a result outside the representable range. -/
def dateAdd (d : IsoDate) (duration : DateDuration) (overflow : Overflow) : Option IsoDate := do
  let (y, m) := balanceYearMonth (d.year + duration.years) (d.month + duration.months)
  let intermediate ← regulateDate y m d.day overflow
  let result := addDays intermediate (duration.days + 7 * duration.weeks)
  if result.withinLimits then some result else none

/-- CalendarDateUntil: the date duration from `one` to `two`, its largest
field `largestUnit`. -/
def dateUntil (one two : IsoDate) (largestUnit : TimeUnit) : DateDuration :=
  let sign := -(one.compare two)
  if sign == 0 then {}
  else
    let (years, months) :=
      if largestUnit == .year || largestUnit == .month then
        -- The answer is the difference of the years or one short of it.
        let diff := two.year - one.year
        let years :=
          if diff == 0 then 0
          else if isoDateSurpasses sign one two diff 0 then diff - sign
          else diff
        -- At most eleven more months fit before the next year would.
        let months : Int := ((List.range 12).takeWhile fun (k : Nat) =>
          !isoDateSurpasses sign one two years (sign * ((k : Int) + 1))).length
        if largestUnit == .month then (0, sign * months + years * 12) else (years, sign * months)
      else (0, 0)
    let (y, m) := balanceYearMonth (one.year + years) (one.month + months)
    let constrained := (regulateDate y m one.day .constrain).getD one
    let days := two.epochDays - constrained.epochDays
    if largestUnit == .week then
      { years, months, weeks := Int.tdiv days 7, days := Int.tmod days 7 }
    else { years, months, days }

/-! ## Calendar fields -/

/-- The date part of a Calendar Fields Record; `none` is ~unset~. -/
structure CalendarFields where
  year : Option Int := none
  month : Option Int := none
  monthCode : Option String := none
  day : Option Int := none
deriving Repr, DecidableEq, Inhabited

/-- Which exception a refusal is. -/
inductive FieldError where
  | type | range
deriving Repr, DecidableEq, Inhabited

/-- What a set of fields is being resolved for. -/
inductive FieldsKind where
  | date | yearMonth | monthDay
deriving Repr, DecidableEq, Inhabited

/-- CreateMonthCode, for a month that is not a leap month. -/
def monthCode (month : Int) : String := "M" ++ zeroPad month 2

/-- ParseMonthCode's grammar: `M`, two digits, and an optional `L`, with
`M00` only as `M00L`. The month number and whether it is a leap month. -/
def parseMonthCode (s : String) : Option (Int × Bool) :=
  match s.toList with
  | ['M', a, b] =>
    if a.isDigit && b.isDigit && !(a == '0' && b == '0') then
      some (((a.toNat - 48) * 10 + (b.toNat - 48) : Nat), false)
    else none
  | ['M', a, b, 'L'] =>
    if a.isDigit && b.isDigit then some (((a.toNat - 48) * 10 + (b.toNat - 48) : Nat), true)
    else none
  | _ => none

/-- CalendarResolveFields: the fields an operation needs are there, and a
month code agrees with the month. The answer has its month set. -/
def CalendarFields.resolve (f : CalendarFields) (kind : FieldsKind) :
    Except FieldError CalendarFields := do
  if kind != .monthDay && f.year.isNone then throw .type
  if kind != .yearMonth && f.day.isNone then throw .type
  match f.monthCode with
  | none => if f.month.isNone then throw .type else pure f
  | some code =>
    match parseMonthCode code with
    | some (month, false) =>
      if month > 12 then throw .range
      else if f.month.any (· != month) then throw .range
      else pure { f with month := some month }
    | _ => throw .range

/-- CalendarDateFromFields. -/
def CalendarFields.toDate (f : CalendarFields) (overflow : Overflow) : Except FieldError IsoDate := do
  let f ← f.resolve .date
  match regulateDate (f.year.getD 0) (f.month.getD 0) (f.day.getD 0) overflow with
  | some d => if d.withinLimits then pure d else throw .range
  | none => throw .range

/-- CalendarYearMonthFromFields: the reference day is the first. -/
def CalendarFields.toYearMonth (f : CalendarFields) (overflow : Overflow) :
    Except FieldError IsoDate := do
  let f ← ({ f with day := some 1 } : CalendarFields).resolve .yearMonth
  match regulateDate (f.year.getD 0) (f.month.getD 0) 1 overflow with
  | some d => if yearMonthWithinLimits d.year d.month then pure d else throw .range
  | none => throw .range

/-- CalendarMonthDayFromFields: the day is regulated in the year given, or
in the reference year 1972, and the answer is always in 1972. -/
def CalendarFields.toMonthDay (f : CalendarFields) (overflow : Overflow) :
    Except FieldError IsoDate := do
  let f ← f.resolve .monthDay
  match regulateDate (f.year.getD 1972) (f.month.getD 0) (f.day.getD 0) overflow with
  | some d => pure { year := 1972, month := d.month, day := d.day }
  | none => throw .range

/-- ISODateToFields. -/
def IsoDate.toFields (d : IsoDate) (kind : FieldsKind) : CalendarFields :=
  { monthCode := some (monthCode d.month),
    day := if kind != .yearMonth then some d.day else none,
    year := if kind != .monthDay then some d.year else none }

/-- CalendarMergeFields: a month or a month code in `additional` displaces
both in `fields`. -/
def CalendarFields.merge (fields additional : CalendarFields) : CalendarFields :=
  let monthGiven := additional.month.isSome || additional.monthCode.isSome
  { year := additional.year.orElse fun _ => fields.year,
    day := additional.day.orElse fun _ => fields.day,
    month := if monthGiven then additional.month else fields.month,
    monthCode := if monthGiven then additional.monthCode else fields.monthCode }

/-! ## Calendar identifiers -/

/-- CanonicalizeCalendar: the one calendar, matched without regard to
ASCII case. -/
def canonicalizeCalendar (id : String) : Option String :=
  if String.ofList (id.toList.map Char.toLower) == "iso8601" then some "iso8601" else none

/-- Whether a string is an |AnnotationValue|: runs of ASCII letters and
digits joined by hyphens. -/
def isAnnotationValue (s : String) : Bool :=
  let parts := s.splitOn "-"
  !parts.isEmpty && parts.all fun p => !p.isEmpty && p.toList.all Char.isAlphanum

/-- ToTemporalCalendarIdentifier on a string: the calendar an ISO string
is annotated with (`iso8601` when it has none), or the string itself when
it is a bare identifier. `none` is the `RangeError`. -/
def parseCalendarString (s : String) : Option String :=
  match parseIsoDateTime s.toList
      [.dateTime true, .dateTime false, .instant, .time, .monthDay, .yearMonth] with
  | some record => canonicalizeCalendar (record.calendar.getD "iso8601")
  | none => if isAnnotationValue s then canonicalizeCalendar s else none

end Js.Temporal

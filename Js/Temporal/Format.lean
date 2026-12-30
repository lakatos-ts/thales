import Js.Temporal.Iso
import Js.Temporal.Duration

/-! Temporal's ISO 8601 output: what each `toString` writes.

Every function answers a Lean `String` of ASCII characters; the evaluator
turns it into a `JsString`. `Precision` is the specification's
`[[Precision]]`: a digit count, `minute`, or `auto`. -/

namespace Js.Temporal

/-- How many fractional-second digits a string shows. -/
inductive Precision where
  | auto
  | minute
  | digits (n : Nat)
deriving Repr, DecidableEq, Inhabited

/-- The `calendarName` option. -/
inductive ShowCalendar where
  | auto | always | never | critical
deriving Repr, DecidableEq, Inhabited

/-- ToZeroPaddedDecimalString. -/
def zeroPad (n : Int) (width : Nat) : String :=
  let s := toString n.natAbs
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- FormatFractionalSeconds. `minute` never reaches it and writes nothing. -/
def formatFractionalSeconds (subSecondNanoseconds : Int) : Precision → String
  | .auto =>
    if subSecondNanoseconds == 0 then ""
    else
      let digits := (zeroPad subSecondNanoseconds 9).toList
      "." ++ String.ofList (digits.reverse.dropWhile (· == '0')).reverse
  | .minute => ""
  | .digits 0 => ""
  | .digits n => "." ++ String.ofList ((zeroPad subSecondNanoseconds 9).toList.take n)

/-- FormatTimeString, in the separated style. -/
def formatTimeString (hour minute second subSecondNanoseconds : Int) (precision : Precision) :
    String :=
  let hhmm := zeroPad hour 2 ++ ":" ++ zeroPad minute 2
  match precision with
  | .minute => hhmm
  | p => hhmm ++ ":" ++ zeroPad second 2 ++ formatFractionalSeconds subSecondNanoseconds p

/-- TimeRecordToString. -/
def IsoTime.format (t : IsoTime) (precision : Precision) : String :=
  formatTimeString t.hour t.minute t.second
    (t.millisecond * 1000000 + t.microsecond * 1000 + t.nanosecond) precision

/-- PadISOYear: four digits, or a sign and six outside 0–9999. -/
def padIsoYear (year : Int) : String :=
  if 0 ≤ year && year ≤ 9999 then zeroPad year 4
  else (if year > 0 then "+" else "-") ++ zeroPad year 6

/-- FormatCalendarAnnotation. -/
def formatCalendarAnnotation (calendar : String) : ShowCalendar → String
  | .never => ""
  | .auto => if calendar == "iso8601" then "" else "[u-ca=" ++ calendar ++ "]"
  | .critical => "[!u-ca=" ++ calendar ++ "]"
  | .always => "[u-ca=" ++ calendar ++ "]"

private def formatYMD (d : IsoDate) : String :=
  padIsoYear d.year ++ "-" ++ zeroPad d.month 2 ++ "-" ++ zeroPad d.day 2

/-- TemporalDateToString. -/
def IsoDate.format (d : IsoDate) (calendar : String) (showCalendar : ShowCalendar) : String :=
  formatYMD d ++ formatCalendarAnnotation calendar showCalendar

/-- ISODateTimeToString. -/
def IsoDateTime.format (dt : IsoDateTime) (calendar : String) (precision : Precision)
    (showCalendar : ShowCalendar) : String :=
  formatYMD dt.date ++ "T" ++ dt.time.format precision ++
    formatCalendarAnnotation calendar showCalendar

/-- TemporalYearMonthToString: the reference day shows only when the
calendar does. -/
def formatYearMonth (d : IsoDate) (calendar : String) (showCalendar : ShowCalendar) : String :=
  let ym := padIsoYear d.year ++ "-" ++ zeroPad d.month 2
  let ym := if showCalendar == .always || showCalendar == .critical || calendar != "iso8601"
    then ym ++ "-" ++ zeroPad d.day 2 else ym
  ym ++ formatCalendarAnnotation calendar showCalendar

/-- TemporalMonthDayToString: the reference year shows only when the
calendar does. -/
def formatMonthDay (d : IsoDate) (calendar : String) (showCalendar : ShowCalendar) : String :=
  let md := zeroPad d.month 2 ++ "-" ++ zeroPad d.day 2
  let md := if showCalendar == .always || showCalendar == .critical || calendar != "iso8601"
    then padIsoYear d.year ++ "-" ++ md else md
  md ++ formatCalendarAnnotation calendar showCalendar

/-- TemporalDurationToString. `precision` is `auto` or a digit count. -/
def Duration.format (d : Duration) (precision : Precision) : String :=
  let part (v : Int) (designator : String) : String :=
    if v != 0 then toString v.natAbs ++ designator else ""
  let datePart := part d.years "Y" ++ part d.months "M" ++ part d.weeks "W" ++ part d.days "D"
  let timePart := part d.hours "H" ++ part d.minutes "M"
  let zeroMinutesAndHigher := d.defaultLargestUnit.rank ≥ TimeUnit.second.rank
  let secondsDuration :=
    timeDurationFromComponents 0 0 d.seconds d.milliseconds d.microseconds d.nanoseconds
  let timePart :=
    if secondsDuration != 0 || zeroMinutesAndHigher || precision != .auto then
      let a : Int := secondsDuration.natAbs
      timePart ++ toString (a / 1000000000) ++ formatFractionalSeconds (a % 1000000000) precision
        ++ "S"
    else timePart
  (if d.sign < 0 then "-" else "") ++ "P" ++ datePart ++
    (if timePart.isEmpty then "" else "T" ++ timePart)

end Js.Temporal

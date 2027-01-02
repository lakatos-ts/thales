import Js.Temporal.Iso
import Js.Temporal.Format
import Js.Temporal.Parse

/-! Time zones without a time zone database.

Intl is outside the model, so there are no local political rules: the
only named time zone is `UTC` (what ECMA-262's
AvailableNamedTimeZoneIdentifiers answers for such an implementation),
and every other zone is a fixed offset of whole minutes, `±HH:MM`. Any
other identifier is not available, and the evaluator's `RangeError`.

A zone's offset therefore never changes. The consequences, each of which
the specification would otherwise leave to the database:

- GetOffsetNanosecondsFor does not read its exact time;
- GetPossibleEpochNanoseconds has exactly one answer, so
  DisambiguatePossibleEpochNanoseconds has nothing to choose between and
  the `disambiguation` option cannot change a result;
- there are no transitions (GetNamedTimeZoneNextTransition and
  GetNamedTimeZonePreviousTransition answer `null`), and every day has 24
  hours.

Names follow the specification's abstract operations, named in each
docstring. -/

namespace Js.Temporal

/-- An available time zone: `UTC`, or an offset of whole minutes within a
day either way. What the specification keeps as an identifier string. -/
inductive TimeZone where
  | utc
  | offset (minutes : Int)
deriving Repr, DecidableEq, Inhabited

/-- The representable instants end 10⁸ days either side of the epoch
(nsMaxInstant). -/
def nsMaxInstant : Int := 100000000 * nsPerDay

/-- IsValidEpochNanoseconds. -/
def isValidEpochNanoseconds (ns : Int) : Bool := -nsMaxInstant ≤ ns && ns ≤ nsMaxInstant

/-- FormatOffsetTimeZoneIdentifier, in the separated style: `±HH:MM`. -/
def formatOffsetTimeZoneIdentifier (offsetMinutes : Int) : String :=
  let a : Int := offsetMinutes.natAbs
  (if offsetMinutes ≥ 0 then "+" else "-") ++ formatTimeString (a / 60) (a % 60) 0 0 .minute

/-- FormatUTCOffsetNanoseconds: `±HH:MM`, with seconds and a fraction
only when the offset has them. -/
def formatUtcOffsetNanoseconds (offsetNanoseconds : Int) : String :=
  let a : Int := offsetNanoseconds.natAbs
  let second := a / 1000000000 % 60
  let subSecond := a % 1000000000
  (if offsetNanoseconds ≥ 0 then "+" else "-") ++
    formatTimeString (a / 3600000000000) (a / 60000000000 % 60) second subSecond
      (if second == 0 && subSecond == 0 then .minute else .auto)

/-- FormatDateTimeUTCOffsetRounded: to the nearest minute, as `±HH:MM`. -/
def formatDateTimeUtcOffsetRounded (offsetNanoseconds : Int) : String :=
  formatOffsetTimeZoneIdentifier
    (roundToIncrement offsetNanoseconds 60000000000 .halfExpand / 60000000000)

namespace TimeZone

/-- The zone's identifier: `UTC`, or FormatOffsetTimeZoneIdentifier. -/
def id : TimeZone → String
  | utc => "UTC"
  | offset minutes => formatOffsetTimeZoneIdentifier minutes

/-- ParseTimeZoneIdentifier, then GetAvailableNamedTimeZoneIdentifier on a
name: an offset without seconds, or `UTC` in any ASCII case. `none` for a
string outside the grammar and for a name no zone here has. -/
def ofIdentifier? (s : String) : Option TimeZone :=
  match parseUtcOffset? s (subMinutePrecision := false) with
  | some ns => some (offset (ns / 60000000000))
  | none =>
    if isTimeZoneIanaName s && s.map Char.toLower == "utc" then some utc else none

/-- ParseTemporalTimeZoneString, then the lookup ToTemporalTimeZoneIdentifier
makes: an identifier, or an ISO 8601 string, whose annotation decides,
then its `Z`, then its offset. An offset with seconds is refused. -/
def ofString? (s : String) : Option TimeZone :=
  if (parseUtcOffset? s (subMinutePrecision := false)).isSome || isTimeZoneIanaName s then
    ofIdentifier? s
  else do
    let parsed ← parseIsoDateTime s.toList
      [.dateTime true, .dateTime false, .instant, .time, .monthDay, .yearMonth]
    match parsed.timeZone.annotation with
    | some annotation => ofIdentifier? annotation
    | none =>
      if parsed.timeZone.z then some utc
      else parsed.timeZone.offset.bind ofIdentifier?

/-- GetOffsetNanosecondsFor. The exact time is not an argument: no zone
here has a transition. -/
def offsetNanoseconds : TimeZone → Int
  | utc => 0
  | offset minutes => minutes * 60000000000

/-- GetISODateTimeFor: the wall-clock date and time of an exact time. -/
def isoDateTimeFor (tz : TimeZone) (epochNs : Int) : IsoDateTime :=
  let (days, time) := IsoTime.ofNanoseconds (epochNs + tz.offsetNanoseconds)
  { date := IsoDate.ofEpochDays days, time }

/-- GetPossibleEpochNanoseconds, as its one element: the exact time of a
wall-clock date and time. `none` where the specification throws, for a
result outside the representable instants. -/
def epochNanosecondsFor? (tz : TimeZone) (dt : IsoDateTime) : Option Int :=
  let ns := dt.epochNanoseconds - tz.offsetNanoseconds
  if isValidEpochNanoseconds ns then some ns else none

/-- GetStartOfDay: midnight is always a valid wall-clock time here. -/
def startOfDay? (tz : TimeZone) (date : IsoDate) : Option Int :=
  tz.epochNanosecondsFor? { date, time := {} }

end TimeZone

end Js.Temporal

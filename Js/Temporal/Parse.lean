import Js.Temporal.Iso
import Js.Temporal.Duration

/-! Temporal's ISO 8601 / RFC 9557 grammar, and the two operations that
read it: ParseISODateTime and ParseTemporalDurationString.

The grammar is the specification's, production for production, written
as a parser that answers **every** parse of a prefix (`P α` is a function
to a list of results). That makes each alternative a plain `<|>` with no
ordering to get right, and the few real ambiguities (a basic-format time
against a basic-format date, an optional part against what follows it)
resolve the way the grammar says: a string matches a goal when some parse
consumes all of it.

Input is a `List Char`. Every terminal is ASCII, so the evaluator hands
over a string's characters and a non-ASCII one simply matches nothing.

A failed parse is `none`; the caller throws the `RangeError`. -/

namespace Js.Temporal

/-- A parser answering every parse of a prefix of its input. -/
def P (α : Type) : Type := List Char → List (α × List Char)

namespace P

instance : Monad P where
  pure a := fun s => [(a, s)]
  bind p f := fun s => (p s).flatMap fun (a, rest) => f a rest

/-- Both alternatives' parses. -/
instance {α : Type} : OrElse (P α) := ⟨fun p q => fun s => p s ++ q () s⟩

def fail {α : Type} : P α := fun _ => []

/-- One character satisfying `ok`. -/
def satisfy (ok : Char → Bool) : P Char
  | c :: rest => if ok c then [(c, rest)] else []
  | [] => []

def char (c : Char) : P Unit := do let _ ← satisfy (· == c); pure ()

/-- One of two spellings of a designator. -/
def oneOf (cs : List Char) : P Unit := do let _ ← satisfy cs.contains; pure ()

/-- `p`, or nothing. Both parses are answered. -/
def optional {α : Type} (p : P α) : P (Option α) :=
  (do let a ← p; pure (some a)) <|> pure none

def guard (b : Bool) : P Unit := if b then pure () else fail

/-- The longest run of characters satisfying `ok`: for a production that
is exactly "as many as there are", where a shorter run could not be
followed by anything. -/
def takeWhile (ok : Char → Bool) : P (List Char) := fun s => [(s.takeWhile ok, s.dropWhile ok)]

/-- `p`, answering the characters it consumed alongside its value. -/
def withText {α : Type} (p : P α) : P (α × String) := fun s =>
  (p s).map fun (a, rest) => ((a, String.ofList (s.take (s.length - rest.length))), rest)

def digit : P Nat := do
  let c ← satisfy Char.isDigit
  pure (c.toNat - '0'.toNat)

/-- Exactly `n` decimal digits, as a number. -/
def digits : Nat → P Nat
  | 0 => pure 0
  | n + 1 => do
    let rest ← digits n
    let d ← digit
    pure (rest * 10 + d)

/-- Exactly two digits within `lo`–`hi`. -/
def twoDigits (lo hi : Nat) : P Nat := do
  let n ← digits 2
  guard (lo ≤ n && n ≤ hi)
  pure n

/-- The first parse that consumes the whole input. -/
def run {α : Type} (p : P α) (s : List Char) : Option α :=
  ((p s).find? fun (_, rest) => rest.isEmpty).map (·.1)

end P

open P

/-- How a string spelled its time zone (ISO String Time Zone Parse Record). -/
structure ParsedTimeZone where
  z : Bool := false
  offset : Option String := none
  annotation : Option String := none
deriving Repr, DecidableEq, Inhabited

/-- What the grammar matched, before ParseISODateTime's checks. -/
structure RawParse where
  year : Option Int := none
  month : Option Int := none
  day : Option Int := none
  time : Option IsoTime := none
  timeZone : ParsedTimeZone := {}
  /-- Each annotation: its critical flag, key, and value, in order. -/
  annotations : List (Bool × String × String) := []
deriving Repr, Inhabited

/-- An ISO Date-Time Parse Record. `year` is `none` for a month-day
string that omitted it; `time` is `none` for ~start-of-day~. -/
structure ParseRecord where
  year : Option Int
  month : Int
  day : Int
  time : Option IsoTime
  timeZone : ParsedTimeZone
  calendar : Option String
deriving Repr, DecidableEq, Inhabited

/-- A goal of ParseISODateTime. -/
inductive Goal where
  | dateTime (zoned : Bool)
  | instant
  | time
  | yearMonth
  | monthDay
deriving Repr, DecidableEq, Inhabited

/-! ## The grammar -/

private def sign : P Int := (do char '+'; pure 1) <|> (do char '-'; pure (-1))

/-- DateSeparator. -/
private def dateSep (extended : Bool) : P Unit := if extended then char '-' else pure ()

/-- TimeSeparator. -/
private def timeSep (extended : Bool) : P Unit := if extended then char ':' else pure ()

/-- DateYear: four digits, or a sign and six, and not `-000000`. -/
private def dateYear : P Int :=
  (do let y ← digits 4; pure (y : Int)) <|>
  (do
    let s ← sign
    let y ← digits 6
    guard !(s == -1 && y == 0)
    pure (s * y))

private def dateMonth : P Int := do let m ← twoDigits 1 12; pure m
private def dateDay : P Int := do let d ← twoDigits 1 31; pure d

/-- DateSpec, with its early error: the date must exist. -/
private def dateSpec (extended : Bool) : P RawParse := do
  let year ← dateYear
  dateSep extended
  let month ← dateMonth
  dateSep extended
  let day ← dateDay
  guard (({ year, month, day } : IsoDate).isValid)
  pure { year := some year, month := some month, day := some day }

private def date : P RawParse := dateSpec true <|> dateSpec false

/-- DateSpecYearMonth. -/
private def dateSpecYearMonth : P RawParse :=
  let form (extended : Bool) : P RawParse := do
    let year ← dateYear
    dateSep extended
    let month ← dateMonth
    pure { year := some year, month := some month }
  form true <|> form false

/-- DateSpecMonthDay, with its early error: the day must exist in a leap
year. -/
private def dateSpecMonthDay : P RawParse :=
  let form (extended : Bool) : P RawParse := do
    let _ ← optional (do char '-'; char '-')
    let month ← dateMonth
    dateSep extended
    let day ← dateDay
    guard (day ≤ daysInMonth 1972 month)
    pure { month := some month, day := some day }
  form true <|> form false

/-- TemporalDecimalFraction: a separator and one to nine digits, as the
digits. -/
private def fraction : P (List Nat) := do
  oneOf ['.', ',']
  let rec more : Nat → P (List Nat)
    | 0 => pure []
    | n + 1 => (do let d ← digit; let rest ← more n; pure (d :: rest)) <|> pure []
  let first ← digit
  let rest ← more 8
  pure (first :: rest)

/-- The value of a fraction's digits at nine places. -/
private def fractionNanoseconds (ds : List Nat) : Nat :=
  (ds ++ List.replicate (9 - ds.length) 0).foldl (fun acc d => acc * 10 + d) 0

/-- TimeSpec. A second of 60 reads as 59. -/
private def timeSpec (extended : Bool) : P IsoTime := do
  let hour ← twoDigits 0 23
  (pure { hour }) <|> (do
    timeSep extended
    let minute ← twoDigits 0 59
    (pure { hour, minute }) <|> (do
      timeSep extended
      let second ← twoDigits 0 60
      let second := if second == 60 then 59 else second
      let f ← optional fraction
      let ns := fractionNanoseconds (f.getD [])
      pure { hour, minute, second, millisecond := ns / 1000000, microsecond := ns / 1000 % 1000,
             nanosecond := ns % 1000 }))

private def time : P IsoTime := timeSpec true <|> timeSpec false

/-- UTCOffset, as the nanoseconds it spells (ParseDateTimeUTCOffset). -/
private def utcOffset (subMinutePrecision : Bool) : P Int := do
  let sign ← sign
  let hours ← twoDigits 0 23
  let tail (extended : Bool) : P Int := do
    timeSep extended
    let minutes ← twoDigits 0 59
    (pure (minutes * 60000000000)) <|> (do
      guard subMinutePrecision
      timeSep extended
      let seconds ← twoDigits 0 59
      let f ← optional fraction
      pure (minutes * 60000000000 + seconds * 1000000000 + fractionNanoseconds (f.getD [])))
  let rest ← (pure 0) <|> tail true <|> tail false
  pure (sign * (hours * 3600000000000 + rest))

/-- ParseDateTimeUTCOffset: the nanoseconds a |UTCOffset| spells, with
sub-minute precision allowed or not. `none` outside the grammar. -/
def parseUtcOffset? (s : String) (subMinutePrecision : Bool := true) : Option Int :=
  (utcOffset subMinutePrecision).run s.toList

/-- Whether a string is a |UTCOffset| with sub-minute precision allowed:
what ToOffsetString accepts. -/
def isUtcOffsetString (s : String) : Bool := (parseUtcOffset? s).isSome

/-- DateTimeUTCOffset: the `Z` designator where allowed, or an offset. -/
private def dateTimeUtcOffset (allowZ : Bool) : P ParsedTimeZone :=
  (do guard allowZ; oneOf ['Z', 'z']; pure { z := true }) <|>
  (do let (_, text) ← withText (utcOffset true); pure { offset := some text })

private def isTzLeadingChar (c : Char) : Bool := c.isAlpha || c == '.' || c == '_'
private def isTzChar (c : Char) : Bool := isTzLeadingChar c || c.isDigit || c == '-' || c == '+'

/-- TimeZoneIANAName: components separated by `/`. -/
private def timeZoneIanaName : P Unit := do
  let component : P Unit := do
    let _ ← satisfy isTzLeadingChar
    let _ ← takeWhile isTzChar
    pure ()
  component
  let rec more : Nat → P Unit
    | 0 => pure ()
    | n + 1 => (do char '/'; component; more n) <|> pure ()
  -- A string has finitely many `/`; its length bounds them.
  fun s => more s.length s

/-- Whether a string is a |TimeZoneIANAName|: syntactically a named time
zone, whether or not any zone has the name. -/
def isTimeZoneIanaName (s : String) : Bool := (timeZoneIanaName.run s.toList).isSome

/-- TimeZoneAnnotation, as the identifier's text. -/
private def timeZoneAnnotation : P String := do
  char '['
  let _ ← optional (char '!')
  let (_, text) ← withText ((do let _ ← utcOffset false) <|> timeZoneIanaName)
  char ']'
  pure text

private def isAKeyLeadingChar (c : Char) : Bool := c.isLower || c == '_'
private def isAKeyChar (c : Char) : Bool := isAKeyLeadingChar c || c.isDigit || c == '-'

/-- AnnotationValue: alphanumeric components separated by `-`. -/
private def annotationValue : P Unit := do
  let component : P Unit := do
    let _ ← satisfy Char.isAlphanum
    let _ ← takeWhile Char.isAlphanum
    pure ()
  component
  let rec more : Nat → P Unit
    | 0 => pure ()
    | n + 1 => (do char '-'; component; more n) <|> pure ()
  fun s => more s.length s

/-- Annotation: its critical flag, key, and value. -/
private def annotation : P (Bool × String × String) := do
  char '['
  let critical ← optional (char '!')
  let (_, key) ← withText (do let _ ← satisfy isAKeyLeadingChar; let _ ← takeWhile isAKeyChar)
  char '='
  let (_, value) ← withText annotationValue
  char ']'
  pure (critical.isSome, key, value)

/-- `Annotations?`: none, or as many as there are. -/
private def annotations : P (List (Bool × String × String)) :=
  let rec more : Nat → P (List (Bool × String × String))
    | 0 => pure []
    | n + 1 => (do let a ← annotation; let rest ← more n; pure (a :: rest)) <|> pure []
  fun s => more s.length s

/-- The suffix every annotated production ends with: a time zone
annotation, optional or required, and annotations. -/
private def suffix (r : RawParse) (requireTimeZone : Bool) : P RawParse := do
  let tz ← if requireTimeZone then (do let t ← timeZoneAnnotation; pure (some t))
           else optional timeZoneAnnotation
  let anns ← annotations
  pure { r with timeZone := { r.timeZone with annotation := tz }, annotations := anns }

/-- DateTime. -/
private def dateTime (allowZ timeRequired : Bool) : P RawParse := do
  let d ← date
  (do guard !timeRequired; pure d) <|> (do
    oneOf [' ', 'T', 't']
    let t ← time
    let tz ← optional (dateTimeUtcOffset allowZ)
    pure { d with time := some t, timeZone := tz.getD {} })

/-- AnnotatedDateTime. -/
private def annotatedDateTime (zoned timeRequired : Bool) : P RawParse := do
  let r ← dateTime zoned timeRequired
  suffix r zoned

/-- AnnotatedTime, with its early error: without the `T`, the time and
offset must not also read as a month-day or a year-month. -/
private def annotatedTime : P RawParse :=
  let body : P (RawParse × String) := do
    let ((t, tz), text) ← withText (do
      let t ← time
      let tz ← optional (dateTimeUtcOffset false)
      pure (t, tz))
    pure ({ time := some t, timeZone := tz.getD {} }, text)
  (do oneOf ['T', 't']; let (r, _) ← body; suffix r false) <|>
  (do
    let (r, text) ← body
    guard ((dateSpecMonthDay.run text.toList).isNone && (dateSpecYearMonth.run text.toList).isNone)
    suffix r false)

/-- TemporalInstantString. -/
private def instant : P RawParse := do
  let d ← date
  oneOf [' ', 'T', 't']
  let t ← time
  let tz ← dateTimeUtcOffset true
  suffix { d with time := some t, timeZone := tz } false

/-- The parses of a goal. -/
private def goalParser : Goal → P RawParse
  | .dateTime zoned => annotatedDateTime zoned false
  | .instant => instant
  | .time => annotatedTime <|> annotatedDateTime false true
  | .yearMonth => (do let r ← dateSpecYearMonth; suffix r false) <|> annotatedDateTime false false
  | .monthDay => (do let r ← dateSpecMonthDay; suffix r false) <|> annotatedDateTime false false

/-! ## ParseISODateTime -/

private def asciiLower (s : String) : String := s.map Char.toLower

/-- The calendar a parse's annotations name, or `none` (the outer one)
when they are refused: a critical annotation that is not the calendar, or
a second calendar annotation where either is critical. -/
private def calendarOf (anns : List (Bool × String × String)) : Option (Option String) :=
  let rec go (calendar : Option String) (wasCritical : Bool) :
      List (Bool × String × String) → Option (Option String)
    | [] => some calendar
    | (critical, key, value) :: rest =>
      if key == "u-ca" then
        match calendar with
        | none => go (some value) critical rest
        | some _ => if critical || wasCritical then none else go calendar wasCritical rest
      else if critical then none
      else go calendar wasCritical rest
  go none false anns

/-- ParseISODateTime: the first goal the string matches decides, and a
refusal after that match is final. -/
def parseIsoDateTime (s : List Char) (goals : List Goal) : Option ParseRecord := do
  let (goal, raw) ← goals.findSome? fun g => ((goalParser g).run s).map fun r => (g, r)
  let calendar ← calendarOf raw.annotations
  let isoOnly := calendar.all fun c => asciiLower c == "iso8601"
  if goal == .yearMonth && raw.day.isNone && !isoOnly then none
  if goal == .monthDay && raw.year.isNone && !isoOnly then none
  let yearAbsent := goal == .monthDay && raw.year.isNone
  pure { year := if yearAbsent then none else some (raw.year.getD 0),
         month := raw.month.getD 1, day := raw.day.getD 1, time := raw.time,
         timeZone := raw.timeZone, calendar }

/-! ## ParseTemporalDurationString -/

/-- DecimalDigits: one or more, as a number. -/
private def decimalDigits : P Nat := do
  let first ← satisfy Char.isDigit
  let rest ← takeWhile Char.isDigit
  pure ((first :: rest).foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- A duration component: digits, a fraction where allowed, and one of
the designator's two spellings. -/
private def component (designators : List Char) (allowFraction : Bool) :
    P (Nat × Option (List Nat)) := do
  let n ← decimalDigits
  let f ← if allowFraction then optional fraction else pure none
  oneOf designators
  pure (n, f)

/-- What a duration string's time part spelled. -/
private structure RawDurationTime where
  hours : Option (Nat × Option (List Nat)) := none
  minutes : Option (Nat × Option (List Nat)) := none
  seconds : Option (Nat × Option (List Nat)) := none

/-- DurationTime: `T`, then hours, minutes, and seconds in order, at
least one, with a fraction only on the last. -/
private def durationTime : P RawDurationTime := do
  oneOf ['T', 't']
  let hours ← optional (component ['H', 'h'] true)
  let minutes ← optional (component ['M', 'm'] true)
  let seconds ← optional (component ['S', 's'] true)
  guard (hours.isSome || minutes.isSome || seconds.isSome)
  let fractional (c : Option (Nat × Option (List Nat))) := (c.bind (·.2)).isSome
  guard !(fractional hours && (minutes.isSome || seconds.isSome))
  guard !(fractional minutes && seconds.isSome)
  pure { hours, minutes, seconds }

/-- A non-negative rational: a numerator over a positive denominator. -/
private structure Rat' where
  num : Nat
  den : Nat

private def Rat'.floor (r : Rat') : Nat := r.num / r.den
/-- The fractional part, times `k`. -/
private def Rat'.fracTimes (r : Rat') (k : Nat) : Rat' := ⟨r.num % r.den * k, r.den⟩
private def Rat'.ofNat (n : Nat) : Rat' := ⟨n, 1⟩
/-- A fraction's digits as a rational, times `k`. -/
private def Rat'.ofFraction (ds : List Nat) (k : Nat) : Rat' :=
  ⟨ds.foldl (fun acc d => acc * 10 + d) 0 * k, 10 ^ ds.length⟩

/-- ParseTemporalDurationString. `none` for a string outside the grammar
and for an invalid duration. A fractional hour or minute spills into the
smaller units exactly. -/
def parseDuration (s : List Char) : Option Duration := do
  let parser : P (Int × List (Option Nat) × Option RawDurationTime) := do
    let sgn ← optional sign
    oneOf ['P', 'p']
    let years ← optional (component ['Y', 'y'] false)
    let months ← optional (component ['M', 'm'] false)
    let weeks ← optional (component ['W', 'w'] false)
    let days ← optional (component ['D', 'd'] false)
    let t ← optional durationTime
    guard (years.isSome || months.isSome || weeks.isSome || days.isSome || t.isSome)
    pure (sgn.getD 1, [years, months, weeks, days].map (·.map (·.1)), t)
  let (factor, dateParts, t) ← parser.run s
  let t := t.getD {}
  -- Each digit string goes through ToNumber, so a long one is the Number
  -- nearest it.
  let f64 (n : Nat) : Nat := (roundToF64 n).toNat
  let whole (c : Option (Nat × Option (List Nat))) : Nat := f64 ((c.map (·.1)).getD 0)
  let frac (c : Option (Nat × Option (List Nat))) : Option (List Nat) := c.bind (·.2)
  let minutes : Rat' := match frac t.hours with
    | some ds => Rat'.ofFraction ds 60
    | none => Rat'.ofNat (whole t.minutes)
  let seconds : Rat' := match frac t.minutes with
    | some ds => Rat'.ofFraction ds 60
    | none => if t.seconds.isSome then Rat'.ofNat (whole t.seconds) else minutes.fracTimes 60
  let milliseconds : Rat' := match frac t.seconds with
    | some ds => Rat'.ofFraction ds 1000
    | none => seconds.fracTimes 1000
  let microseconds := milliseconds.fracTimes 1000
  let nanoseconds := microseconds.fracTimes 1000
  let date (i : Nat) : Int := factor * (f64 ((dateParts.getD i none).getD 0) : Int)
  Duration.mk?
    { years := date 0, months := date 1, weeks := date 2, days := date 3,
      hours := factor * whole t.hours, minutes := factor * minutes.floor,
      seconds := factor * seconds.floor, milliseconds := factor * milliseconds.floor,
      microseconds := factor * microseconds.floor, nanoseconds := factor * nanoseconds.floor }

end Js.Temporal

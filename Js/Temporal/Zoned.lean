import Js.Temporal.Instant

/-! A wall-clock date and time in a time zone: what `Temporal.ZonedDateTime`
does on top of an exact time and a `TimeZone`.

A zone here is `UTC` or a fixed offset (`TimeZone.lean`), so a wall-clock
time is exactly one exact time and the `disambiguation` option has
nothing to choose between: the evaluator validates it and nothing here
takes it. What is left of the specification's operations is the
arithmetic and the check of a stated offset against the zone's.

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

end Js.Temporal

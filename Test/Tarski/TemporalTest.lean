import Tarski.Eval
import Tarski.Format

/-! `Temporal`: the five plain classes and `Temporal.Duration` (#161), and
`Temporal.Instant` and `Temporal.ZonedDateTime` (#176).

The arithmetic is `Js/Temporal`'s and is pinned in
`Test/Js/TemporalTest.lean`. What this file pins is the evaluator's side:
that a constructor validates before it allocates, that a property bag, a
string, and an instance all convert, that each option is read and refused
as the specification has it, and that a result prints the way
`toString` says.

Intl is outside the model, so the only calendar is `iso8601`, and a
`relativeTo` is always a plain date. There is no time zone database
either: an operation that would need one ends the run as *unsupported*,
which is the `<abrupt>` below, rather than with an answer that ignored
it.

`Test/Tarski/fixtures/temporal.json` is a script over the same surface
arriving through the parser bridge, and the workflow runs the binary on
it. -/

open Tarski

/-- What the binary would print, so a case reads as its own stdout. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

private def expr (e : Expr) : Program := [.exprStmt e]

/-- `Temporal.<name>`. -/
private def temporal (name : String) : Expr := .member (.ident "Temporal") name

/-- `new Temporal.PlainTime(…)`. -/
private def time (args : List Float) : Expr := .new (temporal "PlainTime") (args.map .numLit)

/-- `new Temporal.Duration(…)`. -/
private def duration (args : List Float) : Expr :=
  .new (temporal "Duration") (args.map .numLit)

/-- `<o>.<m>(…)`. -/
private def send (o : Expr) (m : String) (args : List Expr := []) : Expr :=
  .call (.member o m) args

/-- `Temporal.<c>.<m>(…)`. -/
private def static (c m : String) (args : List Expr) : Expr := send (temporal c) m args

/-- `{ k: v, … }`. -/
private def bag (fields : List (String × Expr)) : Expr :=
  .objectLit (fields.map fun (k, v) => .init (.name k) v)

/-- `{ k: n, … }`. -/
private def nums (fields : List (String × Float)) : Expr :=
  bag (fields.map fun (k, v) => (k, .numLit v))

/-- `{ k: "s", … }`. -/
private def strs (fields : List (String × String)) : Expr :=
  bag (fields.map fun (k, v) => (k, .strLit v))

/-- The outcome of `<e>.toString()`. -/
private def shown (e : Expr) : String := outcome (expr (send e "toString"))

/-- Whether a program ends in an uncaught error of the given kind. -/
private def throws (kind : String) (e : Expr) : Bool :=
  (outcome (expr e)).startsWith s!"uncaught: {kind}"

private def t1337 : Expr := time [13, 37, 5, 123, 456, 789]

/-! ## The namespace -/

#guard outcome (expr (.unary .typeof (.ident "Temporal"))) == "object"
#guard outcome (expr (.call (.member (.member (.member (.ident "Object") "prototype") "toString")
    "call") [.ident "Temporal"])) == "[object Temporal]"
#guard outcome (expr (.call (.member (.member (.member (.ident "Object") "prototype") "toString")
    "call") [t1337])) == "[object Temporal.PlainTime]"
#guard outcome (expr (.binary .strictEq
    (.member (.member (temporal "Duration") "prototype") "constructor")
    (temporal "Duration"))) == "true"

/-! ## `Temporal.PlainTime`: construction and conversion -/

#guard shown t1337 == "13:37:05.123456789"
#guard shown (time []) == "00:00:00"
-- Arguments are truncated, not rounded, and not constrained.
#guard shown (time [13.9, 37.1]) == "13:37:00"
#guard outcome (expr (time [25])) == "uncaught: RangeError: Invalid time"
#guard throws "RangeError" (.new (temporal "PlainTime") [.ident "Infinity"])
#guard outcome (expr (.call (temporal "PlainTime") []))
  == "uncaught: TypeError: Constructor Temporal.PlainTime requires 'new'"

#guard shown (static "PlainTime" "from" [.strLit "09:05"]) == "09:05:00"
#guard shown (static "PlainTime" "from" [.strLit "2020-02-03T09:05:06.5+01:00[Europe/Paris]"])
  == "09:05:06.5"
-- A date alone is not a time, and a number is not a string.
#guard throws "RangeError" (static "PlainTime" "from" [.strLit "2020-02-03"])
#guard throws "TypeError" (static "PlainTime" "from" [.numLit 905])
-- A property bag constrains by default and refuses on request.
#guard shown (static "PlainTime" "from" [nums [("hour", 25), ("minute", 70)]]) == "23:59:00"
#guard outcome (expr (static "PlainTime" "from"
    [nums [("hour", 25)], strs [("overflow", "reject")]]))
  == "uncaught: RangeError: Invalid time"
#guard throws "TypeError" (static "PlainTime" "from" [nums [("hours", 1)]])
#guard throws "RangeError" (static "PlainTime" "from"
    [.strLit "09:05", strs [("overflow", "clamp")]])
#guard throws "TypeError" (static "PlainTime" "from" [.strLit "09:05", .numLit 1])

/-! ## `Temporal.PlainTime`: its members -/

#guard outcome (expr (.member t1337 "hour")) == "13"
#guard outcome (expr (.member t1337 "nanosecond")) == "789"
#guard throws "TypeError" (.member (.member (temporal "PlainTime") "prototype") "hour")

#guard shown (send t1337 "add" [nums [("hours", 12), ("minutes", 30)]]) == "02:07:05.123456789"
#guard shown (send t1337 "subtract" [.strLit "PT14H"]) == "23:37:05.123456789"
#guard shown (send t1337 "with" [nums [("minute", 0), ("nanosecond", 0)]]) == "13:00:05.123456"
#guard throws "TypeError" (send t1337 "with" [nums []])
#guard throws "TypeError" (send t1337 "with" [t1337])

#guard shown (send t1337 "until" [.strLit "23:00"]) == "PT9H22M54.876543211S"
#guard shown (send t1337 "since" [.strLit "12:00"]) == "PT1H37M5.123456789S"
#guard shown (send t1337 "since"
    [.strLit "12:00", strs [("smallestUnit", "minute"), ("roundingMode", "halfExpand")]])
  == "PT1H37M"
#guard shown (send t1337 "until" [.strLit "23:00", strs [("largestUnit", "minutes")]])
  == "PT562M54.876543211S"
#guard throws "RangeError" (send t1337 "until" [.strLit "23:00", strs [("largestUnit", "days")]])

#guard shown (send t1337 "round" [.strLit "minute"]) == "13:37:00"
#guard shown (send t1337 "round"
    [bag [("smallestUnit", .strLit "minute"), ("roundingIncrement", .numLit 15)]]) == "13:30:00"
#guard shown (send t1337 "round" [strs [("smallestUnit", "hour"), ("roundingMode", "ceil")]])
  == "14:00:00"
-- 24 is not a multiple of 5, and the increment may not be the whole of the next unit.
#guard throws "RangeError" (send t1337 "round"
    [bag [("smallestUnit", .strLit "hour"), ("roundingIncrement", .numLit 5)]])
#guard throws "RangeError" (send t1337 "round"
    [bag [("smallestUnit", .strLit "minute"), ("roundingIncrement", .numLit 60)]])
#guard throws "TypeError" (send t1337 "round" [])
#guard throws "RangeError" (send t1337 "round" [nums []])
#guard throws "RangeError" (send t1337 "round" [.strLit "day"])

#guard outcome (expr (send t1337 "equals" [.strLit "13:37:05.123456789"])) == "true"
#guard outcome (expr (static "PlainTime" "compare" [t1337, .strLit "13:37:06"])) == "-1"

#guard outcome (expr (send t1337 "toString" [strs [("smallestUnit", "minute")]])) == "13:37"
#guard outcome (expr (send t1337 "toString"
    [bag [("fractionalSecondDigits", .numLit 2), ("roundingMode", .strLit "ceil")]]))
  == "13:37:05.13"
#guard outcome (expr (send (time [1]) "toString" [nums [("fractionalSecondDigits", 3)]]))
  == "01:00:00.000"
#guard throws "RangeError" (send t1337 "toString" [nums [("fractionalSecondDigits", 10)]])
#guard throws "RangeError" (send t1337 "toString" [strs [("smallestUnit", "hour")]])
#guard outcome (expr (send t1337 "toJSON")) == "13:37:05.123456789"
#guard throws "TypeError" (send t1337 "valueOf")

/-! ## `Temporal.Duration`: construction and conversion -/

#guard shown (duration [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) == "P1Y2M3W4DT5H6M7.00800901S"
#guard shown (duration []) == "PT0S"
#guard outcome (expr (duration [1, -1])) == "uncaught: RangeError: Invalid duration"
#guard throws "RangeError" (duration [1.5])
#guard outcome (expr (.call (temporal "Duration") []))
  == "uncaught: TypeError: Constructor Temporal.Duration requires 'new'"

#guard shown (static "Duration" "from" [.strLit "PT36H30M0.5S"]) == "PT36H30M0.5S"
#guard shown (static "Duration" "from" [.strLit "-P1Y2M"]) == "-P1Y2M"
#guard shown (static "Duration" "from" [nums [("hours", 1), ("minutes", 90)]]) == "PT1H90M"
#guard throws "RangeError" (static "Duration" "from" [.strLit "P1H"])
#guard throws "TypeError" (static "Duration" "from" [nums [("hour", 1)]])
#guard throws "RangeError" (static "Duration" "from" [nums [("hours", 1.5)]])
#guard throws "TypeError" (static "Duration" "from" [.numLit 1])

/-! ## `Temporal.Duration`: its members -/

private def d36 : Expr := static "Duration" "from" [.strLit "PT36H30M0.5S"]

#guard outcome (expr (.member d36 "hours")) == "36"
#guard outcome (expr (.member d36 "milliseconds")) == "500"
#guard outcome (expr (.member (send d36 "negated") "sign")) == "-1"
#guard outcome (expr (.member (duration []) "blank")) == "true"
#guard shown (send (send d36 "negated") "abs") == "PT36H30M0.5S"
#guard shown (send d36 "with" [nums [("hours", 2)]]) == "PT2H30M0.5S"
#guard throws "RangeError" (send d36 "with" [nums [("hours", -2)]])

-- Time units balance up to the larger of the two operands' largest units.
#guard shown (send (static "Duration" "from" [nums [("hours", 1)]]) "add"
    [nums [("minutes", 90)]]) == "PT2H30M"
#guard shown (send d36 "subtract" [.strLit "PT37H"]) == "-PT29M59.5S"
#guard throws "RangeError" (send d36 "add" [.strLit "P1M"])

#guard shown (send d36 "round" [strs [("largestUnit", "days")]]) == "P1DT12H30M0.5S"
#guard shown (send d36 "round" [.strLit "hour"]) == "PT37H"
#guard shown (send d36 "round" [strs [("smallestUnit", "day"), ("roundingMode", "floor")]])
  == "P1D"
#guard throws "RangeError" (send d36 "round" [nums []])
#guard throws "RangeError" (send d36 "round" [strs [("largestUnit", "months")]])
#guard throws "TypeError" (send d36 "round" [])

#guard outcome (expr (send d36 "total" [.strLit "hours"])) == "36.50013888888889"
-- A quotient far below either operand: one nanosecond in days.
#guard outcome (expr (send (duration [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) "total" [.strLit "days"]))
  == "1.1574074074074074e-14"
#guard throws "RangeError" (send (duration [1]) "total" [.strLit "days"])
#guard throws "RangeError" (send d36 "total" [nums []])

#guard outcome (expr (static "Duration" "compare" [.strLit "PT24H", .strLit "P1D"])) == "0"
#guard outcome (expr (static "Duration" "compare" [.strLit "PT1H", .strLit "PT61M"])) == "-1"
#guard throws "RangeError" (static "Duration" "compare" [.strLit "P1M", .strLit "P30D"])
-- A `relativeTo` says how long a month is: February 2020 has 29 days.
#guard outcome (expr (static "Duration" "compare"
    [.strLit "P1M", .strLit "P30D", strs [("relativeTo", "2020-02-01")]])) == "-1"
#guard outcome (expr (static "Duration" "compare"
    [.strLit "P1M", .strLit "P30D", strs [("relativeTo", "2020-04-01")]])) == "0"
-- One that names a time zone is a zoned date-time (more below, with `ZonedDateTime`).
#guard outcome (expr (static "Duration" "compare"
    [.strLit "PT1H", .strLit "PT2H", strs [("relativeTo", "2020-01-01T00:00[UTC]")]])) == "-1"
#guard throws "RangeError" (static "Duration" "compare"
    [.strLit "PT1H", .strLit "PT2H", strs [("relativeTo", "tomorrow")]])

#guard outcome (expr (send (static "Duration" "from" [.strLit "PT1.987S"]) "toString"
    [strs [("smallestUnit", "second")]])) == "PT1S"
-- Rounding carries into the seconds and stops there: the largest unit is the duration's own.
#guard outcome (expr (send (static "Duration" "from" [.strLit "PT59.96S"]) "toString"
    [bag [("fractionalSecondDigits", .numLit 1), ("roundingMode", .strLit "halfExpand")]]))
  == "PT60.0S"
#guard throws "RangeError" (send d36 "toString" [strs [("smallestUnit", "minute")]])
#guard outcome (expr (send d36 "toJSON")) == "PT36H30M0.5S"
#guard throws "TypeError" (send d36 "valueOf")

/-! ## `Temporal.Duration` relative to a date -/

private def relativeTo (date : String) (rest : List (String × Expr) := []) : Expr :=
  bag (("relativeTo", .strLit date) :: rest)

#guard outcome (expr (send (static "Duration" "from" [.strLit "P1Y"]) "total"
    [relativeTo "2020-01-01" [("unit", .strLit "days")]])) == "366"
#guard outcome (expr (send (static "Duration" "from" [nums [("months", 1), ("days", 15)]]) "total"
    [relativeTo "2020-01-01" [("unit", .strLit "months")]])) == "1.5172413793103448"
#guard shown (send (static "Duration" "from" [.strLit "P40D"]) "round"
    [relativeTo "2020-01-31" [("largestUnit", .strLit "months")]]) == "P1M11D"
#guard shown (send (static "Duration" "from" [.strLit "P1Y11M20D"]) "round"
    [relativeTo "2020-01-01" [("smallestUnit", .strLit "months")]]) == "P2Y"
-- A property bag and a `Temporal.PlainDate` are dates too.
#guard shown (send (static "Duration" "from" [.strLit "P40D"]) "round"
    [bag [("largestUnit", .strLit "months"),
          ("relativeTo", nums [("year", 2020), ("month", 1), ("day", 31)])]]) == "P1M11D"
#guard shown (send (static "Duration" "from" [.strLit "P40D"]) "round"
    [bag [("largestUnit", .strLit "months"),
          ("relativeTo", .new (temporal "PlainDate") [.numLit 2020, .numLit 1, .numLit 31])]])
  == "P1M11D"

/-! ## `Temporal.PlainDate`: construction and conversion -/

private def date (y m d : Float) : Expr :=
  .new (temporal "PlainDate") [.numLit y, .numLit m, .numLit d]

private def d2020 : Expr := date 2020 1 31

#guard shown d2020 == "2020-01-31"
#guard shown (date (-1) 1 1) == "-000001-01-01"
#guard outcome (expr (date 2020 2 30)) == "uncaught: RangeError: Invalid date"
-- The constructor has no defaults: an absent day is NaN.
#guard throws "RangeError" (.new (temporal "PlainDate") [.numLit 2020, .numLit 1])
#guard throws "RangeError" (date 275760 9 14)
#guard shown (date 275760 9 13) == "+275760-09-13"
#guard shown (.new (temporal "PlainDate") [.numLit 2020, .numLit 1, .numLit 31, .strLit "ISO8601"])
  == "2020-01-31"
#guard throws "RangeError"
  (.new (temporal "PlainDate") [.numLit 2020, .numLit 1, .numLit 31, .strLit "gregory"])
#guard throws "TypeError"
  (.new (temporal "PlainDate") [.numLit 2020, .numLit 1, .numLit 31, .numLit 1])
#guard outcome (expr (.call (temporal "PlainDate") []))
  == "uncaught: TypeError: Constructor Temporal.PlainDate requires 'new'"

#guard shown (static "PlainDate" "from" [.strLit "2020-01-31T12:00[u-ca=iso8601]"]) == "2020-01-31"
#guard throws "RangeError" (static "PlainDate" "from" [.strLit "2020-01-31T12:00Z"])
#guard throws "RangeError" (static "PlainDate" "from" [.strLit "2020-01-31[u-ca=gregory]"])
#guard shown (static "PlainDate" "from" [nums [("year", 2021), ("month", 2), ("day", 30)]])
  == "2021-02-28"
#guard throws "RangeError" (static "PlainDate" "from"
    [nums [("year", 2021), ("month", 2), ("day", 30)], strs [("overflow", "reject")]])
#guard shown (static "PlainDate" "from"
    [bag [("year", .numLit 2021), ("monthCode", .strLit "M02"), ("day", .numLit 3)]])
  == "2021-02-03"
-- A month and a month code must agree, and a year, a month, and a day must all be there.
#guard throws "RangeError" (static "PlainDate" "from"
    [bag [("year", .numLit 2021), ("month", .numLit 3), ("monthCode", .strLit "M02"),
          ("day", .numLit 3)]])
#guard throws "TypeError" (static "PlainDate" "from" [nums [("year", 2021), ("day", 3)]])
#guard throws "RangeError" (static "PlainDate" "from"
    [nums [("year", 2021), ("month", 0), ("day", 3)]])
#guard throws "TypeError" (static "PlainDate" "from" [.numLit 20200131])

/-! ## `Temporal.PlainDate`: its members -/

#guard outcome (expr (.member d2020 "year")) == "2020"
#guard outcome (expr (.member d2020 "monthCode")) == "M01"
#guard outcome (expr (.member d2020 "dayOfWeek")) == "5"
#guard outcome (expr (.member d2020 "dayOfYear")) == "31"
#guard outcome (expr (.member d2020 "weekOfYear")) == "5"
-- The last days of 2019 belong to the first ISO week of 2020.
#guard outcome (expr (.member (date 2019 12 30) "yearOfWeek")) == "2020"
#guard outcome (expr (.member d2020 "daysInMonth")) == "31"
#guard outcome (expr (.member d2020 "daysInYear")) == "366"
#guard outcome (expr (.member d2020 "inLeapYear")) == "true"
#guard outcome (expr (.member d2020 "calendarId")) == "iso8601"
#guard outcome (expr (.member d2020 "era")) == "undefined"
#guard throws "TypeError" (.member (.member (temporal "PlainDate") "prototype") "year")

#guard shown (send d2020 "add" [nums [("months", 1)]]) == "2020-02-29"
#guard throws "RangeError" (send d2020 "add" [nums [("months", 1)], strs [("overflow", "reject")]])
#guard shown (send d2020 "add" [.strLit "P1M1DT25H"]) == "2020-03-02"
#guard shown (send d2020 "subtract" [nums [("years", 1), ("weeks", 1)]]) == "2019-01-24"
#guard shown (send d2020 "with" [nums [("day", 1)]]) == "2020-01-01"
#guard shown (send d2020 "with" [strs [("monthCode", "M02")]]) == "2020-02-29"
#guard throws "TypeError" (send d2020 "with" [nums []])
#guard shown (send d2020 "withCalendar" [.strLit "iso8601"]) == "2020-01-31"
#guard throws "RangeError" (send d2020 "withCalendar" [.strLit "gregory"])
#guard throws "TypeError" (send d2020 "withCalendar" [])

#guard shown (send d2020 "until" [.strLit "2021-03-01"]) == "P395D"
#guard shown (send d2020 "until" [.strLit "2021-03-01", strs [("largestUnit", "years")]])
  == "P1Y1M1D"
#guard shown (send d2020 "since" [.strLit "2021-03-01", strs [("largestUnit", "weeks")]])
  == "-P56W3D"
#guard shown (send d2020 "since" [.strLit "2019-01-01",
    strs [("largestUnit", "months"), ("smallestUnit", "months"), ("roundingMode", "halfExpand")]])
  == "P13M"
#guard shown (send d2020 "until" [d2020]) == "PT0S"
#guard throws "RangeError" (send d2020 "until" [.strLit "2021-03-01", strs [("smallestUnit", "hours")]])

#guard outcome (expr (send d2020 "equals" [.strLit "2020-01-31"])) == "true"
#guard outcome (expr (static "PlainDate" "compare" [d2020, .strLit "2020-02-01"])) == "-1"
#guard outcome (expr (send d2020 "toString" [strs [("calendarName", "always")]]))
  == "2020-01-31[u-ca=iso8601]"
#guard outcome (expr (send d2020 "toString" [strs [("calendarName", "critical")]]))
  == "2020-01-31[!u-ca=iso8601]"
#guard throws "RangeError" (send d2020 "toString" [strs [("calendarName", "sometimes")]])
#guard outcome (expr (send d2020 "toJSON")) == "2020-01-31"
#guard throws "TypeError" (send d2020 "valueOf")
#guard shown (send d2020 "toPlainDateTime") == "2020-01-31T00:00:00"
#guard shown (send d2020 "toPlainDateTime" [.strLit "12:30"]) == "2020-01-31T12:30:00"
#guard shown (send d2020 "toPlainYearMonth") == "2020-01"
#guard shown (send d2020 "toPlainMonthDay") == "01-31"
-- In a zone: the start of the day, or a time of one's choosing.
#guard shown (send d2020 "toZonedDateTime" [.strLit "UTC"]) == "2020-01-31T00:00:00+00:00[UTC]"
#guard shown (send d2020 "toZonedDateTime" [strs [("timeZone", "+01:00")]])
  == "2020-01-31T00:00:00+01:00[+01:00]"
#guard shown (send d2020 "toZonedDateTime"
    [strs [("timeZone", "+01:00"), ("plainTime", "12:30")]]) == "2020-01-31T12:30:00+01:00[+01:00]"
#guard throws "RangeError" (send d2020 "toZonedDateTime" [.strLit "Europe/Vienna"])
#guard throws "TypeError" (send d2020 "toZonedDateTime" [nums [("timeZone", 1)]])
#guard throws "TypeError" (send d2020 "toZonedDateTime")

/-! ## `Temporal.PlainDateTime` -/

private def dateTime (args : List Float) : Expr :=
  .new (temporal "PlainDateTime") (args.map .numLit)

private def dt2020 : Expr := dateTime [2020, 1, 31, 13, 37, 5, 123, 456, 789]

#guard shown dt2020 == "2020-01-31T13:37:05.123456789"
-- The time defaults to midnight; the date has no default.
#guard shown (dateTime [2020, 1, 31]) == "2020-01-31T00:00:00"
#guard throws "RangeError" (dateTime [2020, 1])
#guard outcome (expr (dateTime [2020, 2, 30])) == "uncaught: RangeError: Invalid date"
#guard outcome (expr (dateTime [2020, 1, 31, 24])) == "uncaught: RangeError: Invalid time"
-- The range is a day wider than an instant's at each end, exclusive.
#guard throws "RangeError" (dateTime [-271821, 4, 19])
#guard shown (dateTime [-271821, 4, 19, 0, 0, 0, 0, 0, 1]) == "-271821-04-19T00:00:00.000000001"
#guard outcome (expr (.call (temporal "PlainDateTime") []))
  == "uncaught: TypeError: Constructor Temporal.PlainDateTime requires 'new'"

#guard shown (static "PlainDateTime" "from" [.strLit "2020-01-31T12:30"]) == "2020-01-31T12:30:00"
#guard shown (static "PlainDateTime" "from" [.strLit "2020-01-31"]) == "2020-01-31T00:00:00"
#guard throws "RangeError" (static "PlainDateTime" "from" [.strLit "2020-01-31T12:30Z"])
#guard shown (static "PlainDateTime" "from" [d2020]) == "2020-01-31T00:00:00"
#guard shown (static "PlainDateTime" "from"
    [nums [("year", 2020), ("month", 2), ("day", 30), ("hour", 25)]]) == "2020-02-29T23:00:00"
#guard throws "RangeError" (static "PlainDateTime" "from"
    [nums [("year", 2020), ("month", 2), ("day", 29), ("hour", 25)], strs [("overflow", "reject")]])
#guard throws "TypeError" (static "PlainDateTime" "from" [nums [("hour", 12)]])

#guard outcome (expr (.member dt2020 "hour")) == "13"
#guard outcome (expr (.member dt2020 "nanosecond")) == "789"
#guard outcome (expr (.member dt2020 "dayOfWeek")) == "5"
#guard outcome (expr (.member dt2020 "monthCode")) == "M01"
#guard throws "TypeError" (.member (.member (temporal "PlainDateTime") "prototype") "hour")

-- The time is added first, and the day it carries joins the date's.
#guard shown (send dt2020 "add" [.strLit "P1M1DT12H"]) == "2020-03-02T01:37:05.123456789"
#guard shown (send dt2020 "subtract" [nums [("hours", 14)]]) == "2020-01-30T23:37:05.123456789"
#guard shown (send dt2020 "with" [nums [("hour", 0), ("day", 1)]])
  == "2020-01-01T00:37:05.123456789"
#guard throws "TypeError" (send dt2020 "with" [nums []])
#guard shown (send dt2020 "withPlainTime") == "2020-01-31T00:00:00"
#guard shown (send dt2020 "withPlainTime" [.strLit "08:00"]) == "2020-01-31T08:00:00"
#guard shown (send dt2020 "withCalendar" [.strLit "iso8601"]) == "2020-01-31T13:37:05.123456789"

#guard shown (send dt2020 "until" [.strLit "2020-02-01T00:00"]) == "PT10H22M54.876543211S"
#guard shown (send dt2020 "until"
    [.strLit "2021-03-01T13:37:05.123456789", strs [("largestUnit", "years")]]) == "P1Y1M1D"
#guard shown (send dt2020 "since" [.strLit "2020-01-31T10:00",
    strs [("smallestUnit", "hours"), ("roundingMode", "halfExpand")]]) == "PT4H"
#guard shown (send dt2020 "until" [dt2020]) == "PT0S"

#guard shown (send dt2020 "round" [.strLit "hour"]) == "2020-01-31T14:00:00"
#guard shown (send dt2020 "round" [strs [("smallestUnit", "day")]]) == "2020-02-01T00:00:00"
-- A day is the one unit a date-time rounds to that takes no increment.
#guard throws "RangeError" (send dt2020 "round"
    [bag [("smallestUnit", .strLit "day"), ("roundingIncrement", .numLit 2)]])
#guard throws "RangeError" (send dt2020 "round" [.strLit "month"])
#guard throws "TypeError" (send dt2020 "round")

#guard outcome (expr (send dt2020 "toString" [strs [("smallestUnit", "minute")]]))
  == "2020-01-31T13:37"
#guard outcome (expr (send dt2020 "toString"
    [bag [("fractionalSecondDigits", .numLit 2), ("calendarName", .strLit "always")]]))
  == "2020-01-31T13:37:05.12[u-ca=iso8601]"
#guard outcome (expr (send dt2020 "toJSON")) == "2020-01-31T13:37:05.123456789"
#guard outcome (expr (send dt2020 "equals" [.strLit "2020-01-31T13:37:05.123456789"])) == "true"
#guard outcome (expr (static "PlainDateTime" "compare" [dt2020, d2020])) == "1"
#guard shown (send dt2020 "toPlainDate") == "2020-01-31"
#guard shown (send dt2020 "toPlainTime") == "13:37:05.123456789"
#guard throws "TypeError" (send dt2020 "valueOf")
#guard shown (send dt2020 "toZonedDateTime" [.strLit "-05:00"])
  == "2020-01-31T13:37:05.123456789-05:00[-05:00]"
-- `disambiguation` has nothing to decide between, but must be one of its values.
#guard shown (send dt2020 "toZonedDateTime" [.strLit "UTC", strs [("disambiguation", "reject")]])
  == "2020-01-31T13:37:05.123456789+00:00[UTC]"
#guard throws "RangeError" (send dt2020 "toZonedDateTime"
  [.strLit "UTC", strs [("disambiguation", "never")]])
#guard throws "RangeError" (send (dateTime [-271821, 4, 19, 0, 0, 0, 0, 0, 1]) "toZonedDateTime"
  [.strLit "+01:00"])

/-! ## `Temporal.PlainYearMonth` -/

private def yearMonth (args : List Float) : Expr :=
  .new (temporal "PlainYearMonth") (args.map .numLit)

private def ym2020 : Expr := yearMonth [2020, 2]

#guard shown ym2020 == "2020-02"
-- The reference day shows only when the calendar does.
#guard outcome (expr (send ym2020 "toString" [strs [("calendarName", "always")]]))
  == "2020-02-01[u-ca=iso8601]"
#guard throws "RangeError" (yearMonth [2020, 13])
#guard shown (yearMonth [275760, 9]) == "+275760-09"
#guard throws "RangeError" (yearMonth [275760, 10])
#guard throws "RangeError" (.new (temporal "PlainYearMonth")
    [.numLit 2020, .numLit 2, .strLit "iso8601", .numLit 30])

#guard shown (static "PlainYearMonth" "from" [.strLit "2020-02-15"]) == "2020-02"
#guard shown (static "PlainYearMonth" "from" [.strLit "2020-02"]) == "2020-02"
#guard shown (static "PlainYearMonth" "from" [nums [("year", 2020), ("month", 14)]]) == "2020-12"
#guard throws "RangeError" (static "PlainYearMonth" "from"
    [nums [("year", 2020), ("month", 14)], strs [("overflow", "reject")]])
#guard shown (static "PlainYearMonth" "from"
    [bag [("year", .numLit 2020), ("monthCode", .strLit "M02")]]) == "2020-02"
#guard throws "TypeError" (static "PlainYearMonth" "from" [nums [("month", 2)]])

#guard outcome (expr (.member ym2020 "daysInMonth")) == "29"
#guard outcome (expr (.member ym2020 "inLeapYear")) == "true"
#guard outcome (expr (.member ym2020 "monthCode")) == "M02"
-- A year-month has no day to show.
#guard outcome (expr (.member ym2020 "day")) == "undefined"

#guard shown (send ym2020 "add" [nums [("months", 11)]]) == "2021-01"
#guard shown (send ym2020 "subtract" [nums [("years", 1)]]) == "2019-02"
#guard outcome (expr (send ym2020 "add" [nums [("days", 1)]]))
  == "uncaught: RangeError: A year-month takes only years and months"
#guard shown (send ym2020 "with" [nums [("month", 12)]]) == "2020-12"
#guard shown (send ym2020 "until" [.strLit "2021-05"]) == "P1Y3M"
#guard shown (send ym2020 "until" [.strLit "2021-05", strs [("largestUnit", "months")]]) == "P15M"
#guard shown (send ym2020 "since" [.strLit "2021-05"]) == "-P1Y3M"
#guard shown (send ym2020 "until" [.strLit "2021-05",
    strs [("smallestUnit", "years"), ("roundingMode", "halfExpand")]]) == "P1Y"
#guard throws "RangeError" (send ym2020 "until" [.strLit "2021-05", strs [("smallestUnit", "days")]])
#guard outcome (expr (send ym2020 "equals" [.strLit "2020-02"])) == "true"
#guard outcome (expr (static "PlainYearMonth" "compare" [ym2020, .strLit "2020-03"])) == "-1"
-- The day a year-month is completed with is constrained to the month.
#guard shown (send ym2020 "toPlainDate" [nums [("day", 31)]]) == "2020-02-29"
#guard throws "TypeError" (send ym2020 "toPlainDate")
#guard throws "TypeError" (send ym2020 "valueOf")

/-! ## `Temporal.PlainMonthDay` -/

private def monthDay (args : List Float) : Expr :=
  .new (temporal "PlainMonthDay") (args.map .numLit)

private def leapDay : Expr := monthDay [2, 29]

#guard shown leapDay == "02-29"
-- The reference year is 1972, a leap year, and shows only with the calendar.
#guard outcome (expr (send leapDay "toString" [strs [("calendarName", "always")]]))
  == "1972-02-29[u-ca=iso8601]"
#guard throws "RangeError" (monthDay [2, 30])

#guard shown (static "PlainMonthDay" "from" [.strLit "02-29"]) == "02-29"
#guard shown (static "PlainMonthDay" "from" [.strLit "2021-02-28"]) == "02-28"
#guard shown (static "PlainMonthDay" "from" [nums [("month", 2), ("day", 30)]]) == "02-29"
-- A year, when one is given, is the year the day is constrained in.
#guard shown (static "PlainMonthDay" "from" [nums [("year", 2021), ("month", 2), ("day", 29)]])
  == "02-28"
#guard throws "RangeError" (static "PlainMonthDay" "from"
    [nums [("year", 2021), ("month", 2), ("day", 29)], strs [("overflow", "reject")]])
#guard shown (static "PlainMonthDay" "from"
    [bag [("monthCode", .strLit "M02"), ("day", .numLit 29)]]) == "02-29"
#guard throws "TypeError" (static "PlainMonthDay" "from" [nums [("day", 1)]])

#guard outcome (expr (.member leapDay "monthCode")) == "M02"
#guard outcome (expr (.member leapDay "day")) == "29"
-- A month-day has a month code and no `month`.
#guard outcome (expr (.member leapDay "month")) == "undefined"
#guard shown (send leapDay "with" [nums [("day", 1)]]) == "02-01"
#guard outcome (expr (send leapDay "equals" [.strLit "02-29"])) == "true"
#guard shown (send leapDay "toPlainDate" [nums [("year", 2021)]]) == "2021-02-28"
#guard shown (send leapDay "toPlainDate" [nums [("year", 2020)]]) == "2020-02-29"
#guard throws "TypeError" (send leapDay "toPlainDate")
#guard throws "TypeError" (send leapDay "valueOf")

/-! ## `Temporal.Instant` (#176)

An instant is its epoch nanoseconds, a BigInt. There is no time zone
database: a zone is `UTC` or a fixed offset, and any other name is a
`RangeError`. -/

/-- `new Temporal.Instant(<ns>n)`. -/
private def instant (ns : Int) : Expr := .new (temporal "Instant") [.bigintLit ns]

private def i1976 : Expr := instant 217175010123456789

#guard shown i1976 == "1976-11-18T14:23:30.123456789Z"
#guard outcome (expr (.call (.member (.member (.member (.ident "Object") "prototype") "toString")
    "call") [i1976])) == "[object Temporal.Instant]"
-- The argument is ToBigInt's: a Number is refused, and a String is read.
#guard throws "TypeError" (.new (temporal "Instant") [.numLit 0])
#guard shown (.new (temporal "Instant") [.strLit "1000000000"]) == "1970-01-01T00:00:01Z"
#guard throws "SyntaxError" (.new (temporal "Instant") [.strLit "abc"])
#guard outcome (expr (.call (temporal "Instant") [.bigintLit 0]))
  == "uncaught: TypeError: Constructor Temporal.Instant requires 'new'"
-- 10⁸ days either side of the epoch, and not a nanosecond more.
#guard shown (instant 8640000000000000000000) == "+275760-09-13T00:00:00Z"
#guard outcome (expr (instant 8640000000000000000001))
  == "uncaught: RangeError: Invalid epoch nanoseconds"
#guard throws "RangeError" (instant (-8640000000000000000001))

#guard shown (static "Instant" "from" [.strLit "1976-11-18T15:23:30.123456789+01:00"])
  == "1976-11-18T14:23:30.123456789Z"
-- An annotation is read and ignored; the offset is what places the instant.
#guard shown (static "Instant" "from" [.strLit "1970-01-01T00:00+01:00[Europe/Vienna]"])
  == "1969-12-31T23:00:00Z"
#guard shown (static "Instant" "from" [i1976]) == "1976-11-18T14:23:30.123456789Z"
-- A string without `Z` or an offset is not an exact time, and a number is not a string.
#guard throws "RangeError" (static "Instant" "from" [.strLit "1976-11-18T15:23:30"])
#guard throws "TypeError" (static "Instant" "from" [.numLit 0])
-- An object is not a property bag here: it is ToPrimitive'd to a string, which is then parsed.
#guard throws "RangeError" (static "Instant" "from" [nums [("epochNanoseconds", 0)]])
#guard shown (static "Instant" "fromEpochMilliseconds" [.numLit 1500]) == "1970-01-01T00:00:01.5Z"
#guard throws "RangeError" (static "Instant" "fromEpochMilliseconds" [.numLit 1.5])
#guard throws "RangeError" (static "Instant" "fromEpochMilliseconds"
    [.binary .add (.numLit 8.64e15) (.numLit 1)])
#guard shown (static "Instant" "fromEpochNanoseconds" [.bigintLit (-1)])
  == "1969-12-31T23:59:59.999999999Z"
#guard throws "TypeError" (static "Instant" "fromEpochNanoseconds" [.numLit 1])

#guard outcome (expr (.member i1976 "epochNanoseconds")) == "217175010123456789n"
#guard outcome (expr (.member i1976 "epochMilliseconds")) == "217175010123"
-- The milliseconds are the floor, before the epoch too.
#guard outcome (expr (.member (instant (-1)) "epochMilliseconds")) == "-1"
#guard outcome (expr (static "Instant" "compare" [i1976, instant 0])) == "1"
#guard outcome (expr (send i1976 "equals" [.strLit "1976-11-18T14:23:30.123456789Z"])) == "true"
#guard throws "TypeError" (send i1976 "valueOf")

#guard shown (send (instant 0) "add" [nums [("hours", 25), ("nanoseconds", 1)]])
  == "1970-01-02T01:00:00.000000001Z"
#guard shown (send (instant 0) "subtract" [.strLit "PT1S"]) == "1969-12-31T23:59:59Z"
-- A day has no fixed length without a time zone, so an instant takes none.
#guard outcome (expr (send (instant 0) "add" [nums [("days", 1)]]))
  == "uncaught: RangeError: An instant takes only hours and smaller units"
#guard throws "RangeError" (send (instant 8640000000000000000000) "add" [nums [("nanoseconds", 1)]])

-- The largest unit of a difference is seconds unless asked for.
#guard shown (send (instant 0) "until" [instant 3661000000000]) == "PT3661S"
#guard shown (send (instant 0) "until" [instant 3661000000000, strs [("largestUnit", "hour")]])
  == "PT1H1M1S"
#guard shown (send (instant 0) "since" [instant 3661000000000, strs [("largestUnit", "hour")]])
  == "-PT1H1M1S"
#guard shown (send (instant 0) "until"
    [instant 3661000000000, strs [("smallestUnit", "hour"), ("roundingMode", "ceil")]])
  == "PT2H"
#guard throws "RangeError" (send (instant 0) "until" [instant 1, strs [("largestUnit", "day")]])

#guard shown (send i1976 "round" [.strLit "hour"]) == "1976-11-18T14:00:00Z"
#guard shown (send i1976 "round" [bag [("smallestUnit", .strLit "minute"),
    ("roundingIncrement", .numLit 1440)]]) == "1976-11-19T00:00:00Z"
-- The increment must divide a day.
#guard throws "RangeError" (send i1976 "round" [bag [("smallestUnit", .strLit "hour"),
    ("roundingIncrement", .numLit 7)]])
#guard throws "RangeError" (send i1976 "round" [.strLit "day"])
#guard throws "TypeError" (send i1976 "round")
-- Rounding down is toward the beginning of time on both sides of the epoch.
#guard shown (send (instant (-1)) "round" [bag [("smallestUnit", .strLit "second"),
    ("roundingMode", .strLit "trunc")]]) == "1969-12-31T23:59:59Z"

#guard shown (send i1976 "toJSON") == "1976-11-18T14:23:30.123456789Z"
#guard outcome (expr (send i1976 "toString" [strs [("smallestUnit", "minute")]]))
  == "1976-11-18T14:23Z"
#guard outcome (expr (send i1976 "toString" [nums [("fractionalSecondDigits", 3)]]))
  == "1976-11-18T14:23:30.123Z"
-- With a time zone the string is the wall-clock time there and its offset.
#guard outcome (expr (send i1976 "toString" [strs [("timeZone", "+01:00")]]))
  == "1976-11-18T15:23:30.123456789+01:00"
#guard outcome (expr (send i1976 "toString" [strs [("timeZone", "UTC")]]))
  == "1976-11-18T14:23:30.123456789+00:00"
-- No time zone database: a named zone other than `UTC` is not available.
#guard outcome (expr (send i1976 "toString" [strs [("timeZone", "Europe/Vienna")]]))
  == "uncaught: RangeError: Invalid time zone: Europe/Vienna"
#guard outcome (expr (send i1976 "toString" [nums [("timeZone", 1)]]))
  == "uncaught: TypeError: Cannot convert 1 to a time zone"
#guard outcome (expr (.call (.member (.member (.member (.ident "Object") "prototype") "toString")
    "call") [send i1976 "toZonedDateTimeISO" [.strLit "UTC"]])) == "[object Temporal.ZonedDateTime]"
#guard throws "RangeError" (send i1976 "toZonedDateTimeISO" [.strLit "Europe/Vienna"])

/-! ## `Temporal.ZonedDateTime`: construction, accessors, and strings (#176)

A zoned date-time is an exact time and a time zone, and a time zone is
`UTC` or a fixed offset. -/

/-- `new Temporal.ZonedDateTime(<ns>n, "<zone>")`. -/
private def zoned (ns : Int) (zone : String) : Expr :=
  .new (temporal "ZonedDateTime") [.bigintLit ns, .strLit zone]

private def z1976 : Expr := zoned 217175010123456789 "+01:00"

#guard shown z1976 == "1976-11-18T15:23:30.123456789+01:00[+01:00]"
#guard shown (zoned 0 "UTC") == "1970-01-01T00:00:00+00:00[UTC]"
-- A zone's name matches in any case, and an offset is spelled out.
#guard shown (zoned 0 "utc") == "1970-01-01T00:00:00+00:00[UTC]"
#guard shown (zoned 0 "-0330") == "1969-12-31T20:30:00-03:30[-03:30]"
-- The constructor takes an identifier, not a string that contains one.
#guard throws "RangeError" (zoned 0 "1970-01-01T00:00Z")
#guard outcome (expr (zoned 0 "Europe/Vienna"))
  == "uncaught: RangeError: Invalid time zone: Europe/Vienna"
#guard throws "TypeError" (.new (temporal "ZonedDateTime") [.bigintLit 0])
#guard throws "TypeError" (.new (temporal "ZonedDateTime") [.numLit 0, .strLit "UTC"])
#guard throws "RangeError" (zoned 8640000000000000000001 "UTC")
#guard throws "RangeError"
  (.new (temporal "ZonedDateTime") [.bigintLit 0, .strLit "UTC", .strLit "gregory"])
#guard outcome (expr (.call (temporal "ZonedDateTime") [.bigintLit 0, .strLit "UTC"]))
  == "uncaught: TypeError: Constructor Temporal.ZonedDateTime requires 'new'"

#guard shown (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23:30+01:00[+01:00]"])
  == "1976-11-18T15:23:30+01:00[+01:00]"
-- Without an offset the wall-clock time in the zone decides; without a time, the start of day.
#guard shown (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23[-05:00]"])
  == "1976-11-18T15:23:00-05:00[-05:00]"
#guard shown (static "ZonedDateTime" "from" [.strLit "1976-11-18[UTC]"])
  == "1976-11-18T00:00:00+00:00[UTC]"
-- A `Z` is the exact time, shown in the zone.
#guard shown (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23Z[+01:00]"])
  == "1976-11-18T16:23:00+01:00[+01:00]"
-- An offset that is not the zone's is refused unless the option says otherwise.
#guard outcome (expr (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23+02:00[+01:00]"]))
  == "uncaught: RangeError: The offset does not match the time zone"
#guard shown (static "ZonedDateTime" "from"
    [.strLit "1976-11-18T15:23+02:00[+01:00]", strs [("offset", "use")]])
  == "1976-11-18T14:23:00+01:00[+01:00]"
#guard shown (static "ZonedDateTime" "from"
    [.strLit "1976-11-18T15:23+02:00[+01:00]", strs [("offset", "ignore")]])
  == "1976-11-18T15:23:00+01:00[+01:00]"
#guard shown (static "ZonedDateTime" "from"
    [.strLit "1976-11-18T15:23+02:00[+01:00]", strs [("offset", "prefer")]])
  == "1976-11-18T15:23:00+01:00[+01:00]"
-- A string needs a time zone annotation, and the zone must be one there is.
#guard throws "RangeError" (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23+01:00"])
#guard outcome (expr (static "ZonedDateTime" "from" [.strLit "1976-11-18T15:23[Europe/Vienna]"]))
  == "uncaught: RangeError: Invalid time zone: Europe/Vienna"
#guard throws "RangeError" (static "ZonedDateTime" "from"
    [.strLit "1976-11-18T15:23[UTC]", strs [("disambiguation", "sooner")]])
#guard throws "TypeError" (static "ZonedDateTime" "from" [.numLit 0])

-- A property bag must name a time zone.
#guard shown (static "ZonedDateTime" "from" [bag [("year", .numLit 1976), ("month", .numLit 11),
    ("day", .numLit 18), ("hour", .numLit 15), ("timeZone", .strLit "+01:00")]])
  == "1976-11-18T15:00:00+01:00[+01:00]"
#guard outcome (expr (static "ZonedDateTime" "from" [nums [("year", 1976), ("month", 11),
    ("day", 18)]])) == "uncaught: TypeError: A required Temporal field is missing"
#guard throws "RangeError" (static "ZonedDateTime" "from" [bag [("year", .numLit 1976),
    ("month", .numLit 11), ("day", .numLit 18), ("offset", .strLit "+02:00"),
    ("timeZone", .strLit "+01:00")]])
#guard shown (static "ZonedDateTime" "from" [bag [("year", .numLit 1976), ("month", .numLit 2),
    ("day", .numLit 30), ("timeZone", .strLit "UTC")]]) == "1976-02-29T00:00:00+00:00[UTC]"
#guard shown (static "ZonedDateTime" "from" [z1976]) == "1976-11-18T15:23:30.123456789+01:00[+01:00]"

#guard outcome (expr (.member z1976 "timeZoneId")) == "+01:00"
#guard outcome (expr (.member z1976 "calendarId")) == "iso8601"
#guard outcome (expr (.member z1976 "epochNanoseconds")) == "217175010123456789n"
#guard outcome (expr (.member z1976 "epochMilliseconds")) == "217175010123"
-- The date and time accessors are the wall clock's in the zone.
#guard outcome (expr (.member z1976 "hour")) == "15"
#guard outcome (expr (.member (zoned 0 "-01:00") "year")) == "1969"
#guard outcome (expr (.member (zoned 0 "-01:00") "day")) == "31"
#guard outcome (expr (.member z1976 "dayOfWeek")) == "4"
#guard outcome (expr (.member z1976 "era")) == "undefined"
#guard outcome (expr (.member z1976 "offset")) == "+01:00"
#guard outcome (expr (.member z1976 "offsetNanoseconds")) == "3600000000000"
#guard outcome (expr (.member z1976 "hoursInDay")) == "24"

#guard outcome (expr (static "ZonedDateTime" "compare" [z1976, zoned 0 "UTC"])) == "1"
-- The same exact time in another zone is equal to `compare` and not to `equals`.
#guard outcome (expr (static "ZonedDateTime" "compare"
    [z1976, zoned 217175010123456789 "UTC"])) == "0"
#guard outcome (expr (send z1976 "equals" [zoned 217175010123456789 "UTC"])) == "false"
#guard outcome (expr (send z1976 "equals" [zoned 217175010123456789 "+0100"])) == "true"
-- `UTC` and `+00:00` are different zones.
#guard outcome (expr (send (zoned 0 "UTC") "equals" [zoned 0 "+00:00"])) == "false"
#guard throws "TypeError" (send z1976 "valueOf")

#guard outcome (expr (send z1976 "toJSON")) == "1976-11-18T15:23:30.123456789+01:00[+01:00]"
#guard outcome (expr (send z1976 "toString" [strs [("smallestUnit", "minute"),
    ("offset", "never"), ("timeZoneName", "critical"), ("calendarName", "always")]]))
  == "1976-11-18T15:23[!+01:00][u-ca=iso8601]"
#guard outcome (expr (send z1976 "toString" [strs [("timeZoneName", "never")]]))
  == "1976-11-18T15:23:30.123456789+01:00"
#guard throws "RangeError" (send z1976 "toString" [strs [("offset", "always")]])

#guard shown (send z1976 "toInstant") == "1976-11-18T14:23:30.123456789Z"
#guard shown (send z1976 "toPlainDate") == "1976-11-18"
#guard shown (send z1976 "toPlainTime") == "15:23:30.123456789"
#guard shown (send z1976 "toPlainDateTime") == "1976-11-18T15:23:30.123456789"
#guard shown (send z1976 "startOfDay") == "1976-11-18T00:00:00+01:00[+01:00]"
#guard shown (send z1976 "withPlainTime") == "1976-11-18T00:00:00+01:00[+01:00]"
#guard shown (send z1976 "withPlainTime" [.strLit "12:34"]) == "1976-11-18T12:34:00+01:00[+01:00]"
-- Another zone is the same exact time on another wall clock.
#guard shown (send z1976 "withTimeZone" [.strLit "-08:00"])
  == "1976-11-18T06:23:30.123456789-08:00[-08:00]"
#guard shown (send z1976 "withCalendar" [.strLit "iso8601"])
  == "1976-11-18T15:23:30.123456789+01:00[+01:00]"
#guard throws "RangeError" (send z1976 "withCalendar" [.strLit "gregory"])
#guard shown (send (instant 0) "toZonedDateTimeISO" [.strLit "+05:45"])
  == "1970-01-01T05:45:00+05:45[+05:45]"
-- An instant is read off a zoned date-time, and a time zone is too.
#guard shown (static "Instant" "from" [z1976]) == "1976-11-18T14:23:30.123456789Z"
#guard shown (send (instant 0) "toZonedDateTimeISO" [z1976]) == "1970-01-01T01:00:00+01:00[+01:00]"

-- No zone has a transition: the argument is validated and the answer is `null`.
#guard outcome (expr (send z1976 "getTimeZoneTransition" [.strLit "next"])) == "null"
#guard outcome (expr (send z1976 "getTimeZoneTransition" [strs [("direction", "previous")]]))
  == "null"
#guard throws "RangeError" (send z1976 "getTimeZoneTransition" [.strLit "sideways"])
#guard throws "TypeError" (send z1976 "getTimeZoneTransition")

/-! ## `Temporal.ZonedDateTime`: arithmetic (#176)

The date part of a duration is added on the wall clock and the time part
in exact time. Every day is 24 hours here, so the two never disagree,
but the range checks are the zoned ones: each step must land on a
representable instant. -/

/-- 1970-01-31T12:00:00+01:00[+01:00]. -/
private def zJan31 : Expr := zoned ((30 * 24 + 11) * 3600000000000) "+01:00"

#guard shown zJan31 == "1970-01-31T12:00:00+01:00[+01:00]"
#guard shown (send zJan31 "add" [nums [("months", 1), ("hours", 1)]])
  == "1970-02-28T13:00:00+01:00[+01:00]"
#guard throws "RangeError" (send zJan31 "add" [nums [("months", 1)], strs [("overflow", "reject")]])
#guard shown (send zJan31 "subtract" [.strLit "P1DT12H"]) == "1970-01-30T00:00:00+01:00[+01:00]"
#guard throws "RangeError" (send (zoned 8640000000000000000000 "UTC") "add" [nums [("nanoseconds", 1)]])

-- The largest unit of a difference is hours unless asked for.
#guard shown (send zJan31 "until" [send zJan31 "add" [nums [("days", 2), ("hours", 3)]]])
  == "PT51H"
#guard shown (send zJan31 "until"
    [send zJan31 "add" [nums [("days", 2), ("hours", 3)]], strs [("largestUnit", "day")]])
  == "P2DT3H"
#guard shown (send zJan31 "since"
    [send zJan31 "add" [nums [("months", 1), ("days", 1)]], strs [("largestUnit", "month")]])
  == "-P1M1D"
#guard shown (send zJan31 "until" [send zJan31 "add" [nums [("hours", 36)]],
    strs [("smallestUnit", "day"), ("roundingMode", "halfExpand")]]) == "P2D"
-- In exact time two zones compare; in days they do not.
#guard shown (send zJan31 "until" [zoned 0 "UTC"]) == "-PT731H"
#guard outcome (expr (send zJan31 "until" [zoned 0 "UTC", strs [("largestUnit", "day")]]))
  == "uncaught: RangeError: A difference in days or larger units needs both date-times in the same time zone"
#guard shown (send zJan31 "until" [zJan31, strs [("largestUnit", "year")]]) == "PT0S"

#guard shown (send zJan31 "round" [.strLit "day"]) == "1970-02-01T00:00:00+01:00[+01:00]"
#guard shown (send (send zJan31 "add" [nums [("minutes", 29)]]) "round" [.strLit "hour"])
  == "1970-01-31T12:00:00+01:00[+01:00]"
#guard shown (send zJan31 "round" [bag [("smallestUnit", .strLit "hour"),
    ("roundingIncrement", .numLit 8), ("roundingMode", .strLit "floor")]])
  == "1970-01-31T08:00:00+01:00[+01:00]"
#guard throws "RangeError" (send zJan31 "round" [bag [("smallestUnit", .strLit "day"),
    ("roundingIncrement", .numLit 2)]])
#guard throws "RangeError" (send zJan31 "round" [.strLit "month"])
#guard throws "TypeError" (send zJan31 "round")

-- `with` replaces wall-clock fields in the same zone.
#guard shown (send zJan31 "with" [nums [("month", 2), ("hour", 0)]])
  == "1970-02-28T00:00:00+01:00[+01:00]"
#guard throws "RangeError" (send zJan31 "with" [nums [("month", 2)], strs [("overflow", "reject")]])
-- An offset that is not the zone's is overruled by default, and refused on request.
#guard shown (send zJan31 "with" [strs [("offset", "+05:00")]])
  == "1970-01-31T12:00:00+01:00[+01:00]"
#guard shown (send zJan31 "with" [strs [("offset", "+05:00")], strs [("offset", "use")]])
  == "1970-01-31T08:00:00+01:00[+01:00]"
#guard outcome (expr (send zJan31 "with" [strs [("offset", "+05:00")], strs [("offset", "reject")]]))
  == "uncaught: RangeError: The offset does not match the time zone"
-- Neither a time zone nor a calendar is a field to replace, and something must be.
#guard throws "TypeError" (send zJan31 "with" [strs [("timeZone", "UTC")]])
#guard throws "TypeError" (send zJan31 "with" [nums [("years", 1)]])
#guard throws "TypeError" (send zJan31 "with" [zJan31])

/-! ## `Temporal.ZonedDateTime` and the plain types (#176)

A zoned date-time converts to each plain type as its wall clock, and a
`relativeTo` that names a time zone measures a duration from an exact
time rather than a date. -/

#guard shown (static "PlainDate" "from" [z1976]) == "1976-11-18"
#guard shown (static "PlainTime" "from" [z1976]) == "15:23:30.123456789"
#guard shown (static "PlainDateTime" "from" [z1976]) == "1976-11-18T15:23:30.123456789"
#guard shown (static "PlainYearMonth" "from" [z1976]) == "1976-11"
#guard shown (static "PlainMonthDay" "from" [z1976]) == "11-18"
#guard outcome (expr (send (date 1976 11 18) "equals" [z1976])) == "true"

-- A zoned `relativeTo`: the object, a string with an annotation, or a bag with a `timeZone`.
#guard shown (send (duration [1, 0, 0, 0, 24]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", zJan31)]]) == "P366D"
#guard shown (send (duration [0, 1]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", .strLit "2020-02-01T00:00[+01:00]")]]) == "P29D"
#guard outcome (expr (send (duration [0, 1]) "total" [bag [("unit", .strLit "day"),
    ("relativeTo", bag [("year", .numLit 2020), ("month", .numLit 2), ("day", .numLit 1),
      ("timeZone", .strLit "UTC")])]])) == "29"
#guard outcome (expr (static "Duration" "compare" [.strLit "P1M", .strLit "P30D",
    bag [("relativeTo", .strLit "2020-02-01T00:00[UTC]")]])) == "-1"
-- A time in date units comes back in hours: only the zone knows a day's length.
#guard shown (send (duration [0, 0, 0, 1, 25]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", zJan31)]]) == "P2DT1H"
-- A stated offset must be the zone's, and the zone must be one there is.
#guard shown (send (duration [0, 1]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", .strLit "2020-02-01T00:00+01:00[+01:00]")]]) == "P29D"
#guard outcome (expr (send (duration [0, 1]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", .strLit "2020-02-01T00:00+02:00[+01:00]")]]))
  == "uncaught: RangeError: The offset does not match the time zone"
#guard throws "RangeError" (send (duration [0, 1]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", .strLit "2020-02-01T00:00[Europe/Vienna]")]])
-- Without an annotation a string is a plain date, offset or not.
#guard shown (send (duration [0, 1]) "round" [bag [("largestUnit", .strLit "day"),
    ("relativeTo", .strLit "2020-02-01T00:00+02:00")]]) == "P29D"

-- What a `relativeTo` string says, before any exact time is computed.
#guard parseRelativeToString "2020-02-01" == .plain ⟨2020, 2, 1⟩
#guard parseRelativeToString "2020-02-01T00:00+02:00" == .plain ⟨2020, 2, 1⟩
#guard parseRelativeToString "2020-02-01T12:00Z[UTC]"
  == .zoned ⟨2020, 2, 1⟩ (some { hour := 12 }) none true .utc
#guard parseRelativeToString "2020-02-01[+01:00]" == .zoned ⟨2020, 2, 1⟩ none none false (.offset 60)
#guard parseRelativeToString "2020-02-01[Europe/Vienna]" == .invalidTimeZone "Europe/Vienna"
#guard parseRelativeToString "2020-02-01[u-ca=gregory]" == .invalid
#guard parseRelativeToString "2020-02-01T00:00Z" == .invalid
#guard parseRelativeToString "-271821-04-18" == .invalidDate

/-! ## `Temporal.Now` (#176)

The clock is part of the run's state and is read, never advanced: under
`runScript` it is the epoch in `UTC`, and `runScriptAt` is how a host
puts its own in. -/

private def now (m : String) (args : List Expr := []) : Expr :=
  send (temporal "Now") m args

/-- `outcome` at a clock of one's choosing. -/
private def outcomeAt (clock : Clock) (p : Program) : String :=
  match runScriptAt clock p with
  | some (.ok (some v), _) => formatValue v
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | _ => "<other>"

#guard shown (now "instant") == "1970-01-01T00:00:00Z"
#guard outcome (expr (now "timeZoneId")) == "UTC"
#guard shown (now "zonedDateTimeISO") == "1970-01-01T00:00:00+00:00[UTC]"
#guard shown (now "zonedDateTimeISO" [.strLit "-05:00"]) == "1969-12-31T19:00:00-05:00[-05:00]"
#guard shown (now "plainDateTimeISO") == "1970-01-01T00:00:00"
#guard shown (now "plainDateTimeISO" [.strLit "+05:30"]) == "1970-01-01T05:30:00"
#guard shown (now "plainDateISO" [.strLit "-05:00"]) == "1969-12-31"
#guard shown (now "plainTimeISO" [.strLit "-05:00"]) == "19:00:00"
-- A time zone is named the way it is anywhere else, and a zoned date-time has one.
#guard shown (now "plainDateISO" [zoned 0 "-05:00"]) == "1969-12-31"
#guard throws "RangeError" (now "plainDateISO" [.strLit "Europe/Vienna"])
#guard throws "TypeError" (now "zonedDateTimeISO" [.numLit 1])
#guard throws "TypeError" (.new (.member (temporal "Now") "instant") [])
-- Each call allocates, and no time passes between two.
#guard outcome (expr (.binary .strictEq (now "instant") (now "instant"))) == "false"
#guard outcome (expr (send (now "instant") "equals" [now "instant"])) == "true"

/-- 2027-01-01T15:04:33.5Z, in a zone an hour ahead. -/
private def clock2027 : Clock :=
  { epochNs := 1798815873500000000, timeZone := .offset 60 }

#guard outcomeAt clock2027 (expr (send (now "instant") "toString")) == "2027-01-01T15:04:33.5Z"
#guard outcomeAt clock2027 (expr (now "timeZoneId")) == "+01:00"
#guard outcomeAt clock2027 (expr (send (now "zonedDateTimeISO") "toString"))
  == "2027-01-01T16:04:33.5+01:00[+01:00]"
#guard outcomeAt clock2027 (expr (send (now "plainTimeISO") "toString")) == "16:04:33.5"
#guard outcomeAt clock2027 (expr (send (now "plainDateISO" [.strLit "UTC"]) "toString"))
  == "2027-01-01"
-- A clock past the last instant reads as the last instant.
#guard outcomeAt { epochNs := 10 ^ 30 } (expr (send (now "instant") "toString"))
  == "+275760-09-13T00:00:00Z"
-- Where the clock is not read, it makes no difference.
#guard outcomeAt clock2027 (expr (send zJan31 "toString")) == "1970-01-31T12:00:00+01:00[+01:00]"

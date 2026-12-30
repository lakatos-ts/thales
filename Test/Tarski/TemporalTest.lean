import Tarski.Eval
import Tarski.Format

/-! `Temporal.PlainTime` and `Temporal.Duration` (#161).

The arithmetic is `Js/Temporal`'s and is pinned in
`Test/Js/TemporalTest.lean`. What this file pins is the evaluator's side:
that a constructor validates before it allocates, that a property bag, a
string, and an instance all convert, that each option is read and refused
as the specification has it, and that a result prints the way
`toString` says.

Intl is outside the model, so the only calendar is `iso8601`, and a
`relativeTo` needs the calendar arithmetic `Temporal.PlainDate` brings:
until then a run that passes one ends as *unsupported*, which is the
`<abrupt>` below, rather than with an answer that ignored it.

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
-- A `relativeTo` is read and then refused as unsupported, not ignored.
#guard outcome (expr (static "Duration" "compare"
    [.strLit "PT1H", .strLit "PT2H", strs [("relativeTo", "2020-01-01")]])) == "<abrupt>"

#guard outcome (expr (send (static "Duration" "from" [.strLit "PT1.987S"]) "toString"
    [strs [("smallestUnit", "second")]])) == "PT1S"
-- Rounding carries into the seconds and stops there: the largest unit is the duration's own.
#guard outcome (expr (send (static "Duration" "from" [.strLit "PT59.96S"]) "toString"
    [bag [("fractionalSecondDigits", .numLit 1), ("roundingMode", .strLit "halfExpand")]]))
  == "PT60.0S"
#guard throws "RangeError" (send d36 "toString" [strs [("smallestUnit", "minute")]])
#guard outcome (expr (send d36 "toJSON")) == "PT36H30M0.5S"
#guard throws "TypeError" (send d36 "valueOf")

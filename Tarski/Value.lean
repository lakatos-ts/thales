import Js.Val
import Js.Temporal
import Js.BigInt
import Tarski.Ast

/-! The value domain, the heap, environments, and completions.

Bindings live in the heap, not in the environment, for two reasons: an
assignment inside a `while` body must be visible after the loop, and a
closure captures an `Env` by value while still seeing later writes to the
cells it names. A closure is therefore a list of names paired with cell
references, and two closures over the same block share the same cells.

A cell's value is optional, and `none` is the temporal dead zone: block
instantiation allocates every `let`, `const`, and function declaration's
cell before the block's first statement runs, so a name is in scope
before its declarator is reached and reading it there is a
`ReferenceError` rather than `undefined`. -/

namespace Tarski

open Js

-- The library derives `Repr` on `JsVal` but not `DecidableEq`, having no
-- use for it; the evaluator's tests compare whole results, so derive it
-- here rather than give the library an instance it does not need.
deriving instance DecidableEq for JsVal

/-- An object's identity. -/
abbrev Ref := Nat

/-- A variable binding's identity. -/
abbrev CellRef := Nat

/-- A Private Name's identity. A class evaluation allocates one cell per
`#name` its body declares and binds it under the spelling `"#name"` in
the class's scope, so `this.#v` resolves through `Env.lookup` exactly as
`this` does. The *cell* is the name: two evaluations of one class text
allocate two cells and so declare two different private names, which is
what the specification requires and what a counter in the heap could not
give. -/
abbrev PrivateName := CellRef

/-- A symbol's identity, spelled the way a Private Name's is: the *cell*
is the name. `Symbol()` allocates a cell for the symbol it answers, so
two calls give two symbols however they are described, and the heap
needs no counter of its own to say so. The cell is immutable and empty
and is never read; it exists to be distinct. -/
abbrev SymbolId := CellRef

/-- A Symbol: an identity and an optional description. The description
rides in the value rather than in the heap so that `formatValue` and
every message that prints a key stay pure functions of the value. -/
structure Symbol where
  id : SymbolId
  description : Option String := none
deriving Repr, DecidableEq, Inhabited

/-- SymbolDescriptiveString (20.4.3.3.1): what `String(sym)` and
`sym.toString()` answer, and what a message that names a symbol key
prints. An absent description prints as the empty one. -/
def Symbol.descriptiveString (s : Symbol) : String :=
  "Symbol(" ++ s.description.getD "" ++ ")"

/-- A JS value: a primitive from the library's tagged domain, a symbol,
or a reference into the heap's object table. Every primitive operation
the evaluator performs is the library's, so the primitive case carries
`JsVal` itself rather than a copy of it.

A symbol is the primitive the library has no tag for, and it is a
constructor here rather than a `JsVal` one because `JsVal`'s inhabitants
are values with no identity: two `Symbol("k")` calls differ, and nothing
in `Js/` can express that. It is not an object either — it has no
properties of its own, and reading one goes to `Symbol.prototype`. -/
inductive Value where
  | prim (v : JsVal)
  | obj (ref : Ref)
  | sym (s : Symbol)
deriving Repr, DecidableEq, Inhabited

/-- A property key: 6.1.7's Property Key, a String or a Symbol.

`BEq` is written out rather than derived so that `simp` unfolding a key
comparison meets a string comparison it already closes, and the `Coe`
lets every call site that spells a string key stand as it was. -/
inductive Key where
  | str (s : String)
  | sym (s : Symbol)
deriving Repr, Inhabited

/-- Key equality: strings by their text, symbols by their identity, and
`false` across the two. -/
def Key.beq : Key → Key → Bool
  | .str a, .str b => a == b
  | .sym a, .sym b => a.id == b.id
  | .str _, .sym _ => false
  | .sym _, .str _ => false

instance : BEq Key := ⟨Key.beq⟩

instance : Coe String Key := ⟨.str⟩

/-! A key comparison is the comparison of what is inside it. These four
are `@[simp]` rather than members of the evaluator's own set because they
are why retyping the property list from `String` to `Key` left every
proof where it was: without them `simp` meets an opaque `BEq Key`
instance at each of a property list's dozens of entries, and with them it
meets the `String` and `Nat` comparisons it already closes. -/

@[simp] theorem beq_key_str (a b : String) :
    (Key.str a == Key.str b) = (a == b) := rfl

@[simp] theorem beq_key_sym (a b : Symbol) :
    (Key.sym a == Key.sym b) = (a.id == b.id) := rfl

@[simp] theorem beq_key_str_sym (a : String) (b : Symbol) :
    (Key.str a == Key.sym b) = false := rfl

@[simp] theorem beq_key_sym_str (a : Symbol) (b : String) :
    (Key.sym a == Key.str b) = false := rfl

/-- A key's text, or `none` for a symbol: the question
`Object.getOwnPropertyNames`, `Object.keys`, `for`-`in`, and
`JSON.stringify` all ask, each of them being string-only by
specification. -/
def Key.str? : Key → Option String
  | .str s => some s
  | .sym _ => none

/-- SetFunctionName (10.2.9) step 1's name for a key: a string key is
itself, a symbol key with a description is that description in brackets,
and a symbol key **with none is the empty string** rather than `"[]"`. -/
def Key.functionName : Key → String
  | .str s => s
  | .sym { description := some d, .. } => "[" ++ d ++ "]"
  | .sym { description := none, .. } => ""

/-- A key's symbol, or `none` for a string. -/
def Key.sym? : Key → Option Symbol
  | .str _ => none
  | .sym s => some s

/-- How a key prints in a message: its text, or the symbol's descriptive
string. -/
instance : ToString Key where
  toString
    | .str s => s
    | .sym s => s.descriptiveString

/-- A scope chain, innermost first. Lookup takes the first match, so a
block's binding shadows an outer one of the same name without any
deletion. -/
abbrev Env := List (String × CellRef)

/-- What kind of function a closure is: whether it has a `this` of its
own, whether it may be constructed, and whether it carries a
`prototype`. An arrow pushes no `this` binding, so `this` inside one
resolves up the scope chain like any other name, which is the spec's own
mechanism; a method has a `this` but no `prototype` and no
`[[Construct]]`; a class constructor has all three and refuses to be
called without `new`. -/
inductive FuncKind where
  /-- A function declaration or expression. -/
  | ordinary
  /-- An arrow function. -/
  | arrow
  /-- A class method, getter, or setter. -/
  | method
  /-- A class constructor. `derived` is `[[ConstructorKind]]`: a derived
  constructor's `this` starts uninitialized and `super()` fills it in.
  `implicit` marks the default constructor a class without one gets,
  whose derived form forwards its arguments to the parent. -/
  | classCtor (derived : Bool) (implicit : Bool)
deriving Repr, DecidableEq, Inhabited

/-- One `[[PrivateElements]]` entry (6.2.10). A field holds a value, a
method its function, an accessor its two halves; the name that keys it
is the cell `PrivateName` names. -/
inductive PrivateElement where
  | field (v : Value)
  | method (f : Value)
  | accessor (get set : Option Value)
deriving Repr, Inhabited

/-- A function's code and the scope it closed over. -/
structure Closure where
  params : List Param
  body : List Stmt
  env : Env
  kind : FuncKind
  /-- `[[HomeObject]]`: the object `super.x` reads through, which is the
  prototype for an instance method and the constructor for a static one.
  `none` for every function that is not a class element, and that is what
  makes `super` outside a method a refusal. -/
  homeObject : Option Ref := none
  /-- `[[Fields]]`: the instance fields a class constructor initializes,
  in source order. Empty for every other closure. -/
  fields : List ClassField := []
  /-- `[[PrivateMethods]]`: the private methods and accessors a class
  constructor installs on each instance ahead of its fields, built once
  per class evaluation so every instance shares one function object. -/
  privateMethods : List (PrivateName × PrivateElement) := []
  /-- Whether a call binds an `arguments` object. ContainsArguments over
  the parameters and the body, computed once when the function object is
  made — `makeFunction` and `evalClass` are the only two that set it, and
  nothing sets it by hand. An arrow has no `arguments` of its own, so it
  is always `false` for one. Without `eval` and the `Function`
  constructor, which #6 excludes, a function that never spells the name
  cannot observe the object, so not allocating one is the specification's
  behaviour on every program this evaluator accepts. See
  `mentionsArguments` in `Tarski/Eval.lean`. -/
  needsArguments : Bool := false
deriving Repr, Inhabited

/-- The `Error` constructors the language has, in the order
`Tarski/Realm.lean` lays them out. `AggregateError` is absent by design
and not by omission: this is the set the evaluator itself throws and the
set `Project.lean`'s `errorKindOf` reads a thrown value against,
`AggregateError` is neither, and `ErrorKind.all`'s order fixes the
realm's first references and cells. It is a `NativeFn` of its own
instead. -/
inductive ErrorKind where
  | error
  | typeError
  | rangeError
  | referenceError
  | syntaxError
  | evalError
  | uriError
deriving Repr, DecidableEq, Inhabited

/-- The spelling of the kind's `name` property, which is also the
constructor's binding in the global environment. -/
def ErrorKind.name : ErrorKind → String
  | .error => "Error"
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .referenceError => "ReferenceError"
  | .syntaxError => "SyntaxError"
  | .evalError => "EvalError"
  | .uriError => "URIError"

/-- Every kind, in the order the realm's references are assigned. -/
def ErrorKind.all : List ErrorKind :=
  [.error, .typeError, .rangeError, .referenceError, .syntaxError, .evalError, .uriError]

/-- The `String` surface: `String`'s three statics and
`String.prototype`'s thirty-one methods, in the order `Tarski/Realm.lean`
lays them out, which is the order `StringFn.all` lists and `StringFn.ref`
counts in.

Three constructors are spelled with guillemets rather than plainly.
`«repeat»` is a Lean keyword. `«toString»` and `«toUpperCase»` are what
`scripts/check-boundary.sh` bans in method syntax under `Tarski/` — the
pattern that catches `Float.toString` and `.toUInt16` catches `.toString`
and `.toUpperCase` too — and the escape is cheaper than a constructor
whose name is not the method's.

The regex-taking members (`match`, `matchAll`, `search`), the iterator,
and Annex B's methods (`substr`, the HTML methods, `trimLeft`,
`trimRight`) are not here: a `RegExp` is outside #6, the iterator is
lakatos-ts/lakatos#394's, and Annex B is out of scope (#100; `Tarski/Test262/Plan.lean`
skips its tests). -/
inductive StringFn where
  /-- `String.fromCharCode`. -/
  | fromCharCode
  /-- `String.fromCodePoint`. -/
  | fromCodePoint
  /-- `String.raw`. -/
  | raw
  /-- `String.prototype.at`. -/
  | at
  /-- `String.prototype.charAt`. -/
  | charAt
  /-- `String.prototype.charCodeAt`. -/
  | charCodeAt
  /-- `String.prototype.codePointAt`. -/
  | codePointAt
  /-- `String.prototype.concat`. -/
  | concat
  /-- `String.prototype.endsWith`. -/
  | endsWith
  /-- `String.prototype.includes`. -/
  | includes
  /-- `String.prototype.indexOf`. -/
  | indexOf
  /-- `String.prototype.isWellFormed`. -/
  | isWellFormed
  /-- `String.prototype.lastIndexOf`. -/
  | lastIndexOf
  /-- `String.prototype.localeCompare`. -/
  | localeCompare
  /-- `String.prototype.normalize`. -/
  | normalize
  /-- `String.prototype.padEnd`. -/
  | padEnd
  /-- `String.prototype.padStart`. -/
  | padStart
  /-- `String.prototype.repeat`. -/
  | «repeat»
  /-- `String.prototype.replace`. -/
  | replace
  /-- `String.prototype.replaceAll`. -/
  | replaceAll
  /-- `String.prototype.slice`. -/
  | slice
  /-- `String.prototype.split`. -/
  | split
  /-- `String.prototype.startsWith`. -/
  | startsWith
  /-- `String.prototype.substring`. -/
  | substring
  /-- `String.prototype.toLocaleLowerCase`. -/
  | toLocaleLowerCase
  /-- `String.prototype.toLocaleUpperCase`. -/
  | toLocaleUpperCase
  /-- `String.prototype.toLowerCase`. -/
  | toLowerCase
  /-- `String.prototype.toString`. -/
  | «toString»
  /-- `String.prototype.toUpperCase`. -/
  | «toUpperCase»
  /-- `String.prototype.toWellFormed`. -/
  | toWellFormed
  /-- `String.prototype.trim`. -/
  | trim
  /-- `String.prototype.trimEnd`. -/
  | trimEnd
  /-- `String.prototype.trimStart`. -/
  | trimStart
  /-- `String.prototype.valueOf`. -/
  | valueOf
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order: the three statics and then the
thirty-one prototype methods, which is the order `String.prototype`'s
property list is in and the order `StringFn.ref` counts references in. -/
def StringFn.all : List StringFn :=
  [ .fromCharCode, .fromCodePoint, .raw,
    .at, .charAt, .charCodeAt, .codePointAt, .concat, .endsWith, .includes, .indexOf,
    .isWellFormed, .lastIndexOf, .localeCompare, .normalize, .padEnd, .padStart,
    .«repeat», .replace, .replaceAll, .slice, .split, .startsWith, .substring,
    .toLocaleLowerCase, .toLocaleUpperCase, .toLowerCase, .«toString», .«toUpperCase»,
    .toWellFormed, .trim, .trimEnd, .trimStart, .valueOf ]

/-! ## Temporal

The `Temporal` surface is one `NativeFn` constructor over `TemporalFn`,
which is in turn one constructor per class over that class's own
enumeration, for `StringFn`'s reason: `callNative`'s `match` grows by one
arm, and each class's dispatch is a definition small enough to keep its
equation lemmas. What an instance carries is a `TemporalSlot`, a record
from `Js/Temporal`. The only calendar is `iso8601` (Intl is outside the
model), so no slot records one.

`«from»` and `«with»` are Lean keywords, and `«round»`, `«toString»`, and
`«abs»` are spellings `scripts/check-boundary.sh` bans in method syntax
under `Tarski/`, as `StringFn` explains. -/

/-- `Temporal.PlainTime`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive PlainTimeFn where
  /-- `Temporal.PlainTime`. -/
  | ctor
  /-- `Temporal.PlainTime.from`. -/
  | «from»
  /-- `Temporal.PlainTime.compare`. -/
  | compare
  /-- `get Temporal.PlainTime.prototype.hour`. -/
  | getHour
  /-- `get Temporal.PlainTime.prototype.minute`. -/
  | getMinute
  /-- `get Temporal.PlainTime.prototype.second`. -/
  | getSecond
  /-- `get Temporal.PlainTime.prototype.millisecond`. -/
  | getMillisecond
  /-- `get Temporal.PlainTime.prototype.microsecond`. -/
  | getMicrosecond
  /-- `get Temporal.PlainTime.prototype.nanosecond`. -/
  | getNanosecond
  /-- `Temporal.PlainTime.prototype.add`. -/
  | add
  /-- `Temporal.PlainTime.prototype.subtract`. -/
  | subtract
  /-- `Temporal.PlainTime.prototype.with`. -/
  | «with»
  /-- `Temporal.PlainTime.prototype.until`. -/
  | until
  /-- `Temporal.PlainTime.prototype.since`. -/
  | since
  /-- `Temporal.PlainTime.prototype.round`. -/
  | «round»
  /-- `Temporal.PlainTime.prototype.equals`. -/
  | equals
  /-- `Temporal.PlainTime.prototype.toString`. -/
  | «toString»
  /-- `Temporal.PlainTime.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.PlainTime.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.PlainTime.prototype.valueOf`. -/
  | valueOf
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def PlainTimeFn.all : List PlainTimeFn :=
  [ .ctor, .«from», .compare, .getHour, .getMinute, .getSecond, .getMillisecond, .getMicrosecond, .getNanosecond, .add, .subtract, .«with», .until, .since, .«round», .equals, .«toString», .toLocaleString, .toJSON, .valueOf ]

/-- A member's `name` property. -/
def PlainTimeFn.name : PlainTimeFn → String
  | .ctor => "PlainTime"
  | .«from» => "from"
  | .compare => "compare"
  | .getHour => "get hour"
  | .getMinute => "get minute"
  | .getSecond => "get second"
  | .getMillisecond => "get millisecond"
  | .getMicrosecond => "get microsecond"
  | .getNanosecond => "get nanosecond"
  | .add => "add"
  | .subtract => "subtract"
  | .«with» => "with"
  | .until => "until"
  | .since => "since"
  | .«round» => "round"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"

/-- A member's `length` property. -/
def PlainTimeFn.length : PlainTimeFn → Nat
  | .ctor => 0
  | .«from» => 1
  | .compare => 2
  | .getHour => 0
  | .getMinute => 0
  | .getSecond => 0
  | .getMillisecond => 0
  | .getMicrosecond => 0
  | .getNanosecond => 0
  | .add => 1
  | .subtract => 1
  | .«with» => 1
  | .until => 1
  | .since => 1
  | .«round» => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0

/-- `Temporal.Duration`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive DurationFn where
  /-- `Temporal.Duration`. -/
  | ctor
  /-- `Temporal.Duration.from`. -/
  | «from»
  /-- `Temporal.Duration.compare`. -/
  | compare
  /-- `get Temporal.Duration.prototype.years`. -/
  | getYears
  /-- `get Temporal.Duration.prototype.months`. -/
  | getMonths
  /-- `get Temporal.Duration.prototype.weeks`. -/
  | getWeeks
  /-- `get Temporal.Duration.prototype.days`. -/
  | getDays
  /-- `get Temporal.Duration.prototype.hours`. -/
  | getHours
  /-- `get Temporal.Duration.prototype.minutes`. -/
  | getMinutes
  /-- `get Temporal.Duration.prototype.seconds`. -/
  | getSeconds
  /-- `get Temporal.Duration.prototype.milliseconds`. -/
  | getMilliseconds
  /-- `get Temporal.Duration.prototype.microseconds`. -/
  | getMicroseconds
  /-- `get Temporal.Duration.prototype.nanoseconds`. -/
  | getNanoseconds
  /-- `get Temporal.Duration.prototype.sign`. -/
  | getSign
  /-- `get Temporal.Duration.prototype.blank`. -/
  | getBlank
  /-- `Temporal.Duration.prototype.with`. -/
  | «with»
  /-- `Temporal.Duration.prototype.negated`. -/
  | negated
  /-- `Temporal.Duration.prototype.abs`. -/
  | «abs»
  /-- `Temporal.Duration.prototype.add`. -/
  | add
  /-- `Temporal.Duration.prototype.subtract`. -/
  | subtract
  /-- `Temporal.Duration.prototype.round`. -/
  | «round»
  /-- `Temporal.Duration.prototype.total`. -/
  | total
  /-- `Temporal.Duration.prototype.toString`. -/
  | «toString»
  /-- `Temporal.Duration.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.Duration.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.Duration.prototype.valueOf`. -/
  | valueOf
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def DurationFn.all : List DurationFn :=
  [ .ctor, .«from», .compare, .getYears, .getMonths, .getWeeks, .getDays, .getHours, .getMinutes, .getSeconds, .getMilliseconds, .getMicroseconds, .getNanoseconds, .getSign, .getBlank, .«with», .negated, .«abs», .add, .subtract, .«round», .total, .«toString», .toJSON, .toLocaleString, .valueOf ]

/-- A member's `name` property. -/
def DurationFn.name : DurationFn → String
  | .ctor => "Duration"
  | .«from» => "from"
  | .compare => "compare"
  | .getYears => "get years"
  | .getMonths => "get months"
  | .getWeeks => "get weeks"
  | .getDays => "get days"
  | .getHours => "get hours"
  | .getMinutes => "get minutes"
  | .getSeconds => "get seconds"
  | .getMilliseconds => "get milliseconds"
  | .getMicroseconds => "get microseconds"
  | .getNanoseconds => "get nanoseconds"
  | .getSign => "get sign"
  | .getBlank => "get blank"
  | .«with» => "with"
  | .negated => "negated"
  | .«abs» => "abs"
  | .add => "add"
  | .subtract => "subtract"
  | .«round» => "round"
  | .total => "total"
  | .«toString» => "toString"
  | .toJSON => "toJSON"
  | .toLocaleString => "toLocaleString"
  | .valueOf => "valueOf"

/-- A member's `length` property. -/
def DurationFn.length : DurationFn → Nat
  | .ctor => 0
  | .«from» => 1
  | .compare => 2
  | .getYears => 0
  | .getMonths => 0
  | .getWeeks => 0
  | .getDays => 0
  | .getHours => 0
  | .getMinutes => 0
  | .getSeconds => 0
  | .getMilliseconds => 0
  | .getMicroseconds => 0
  | .getNanoseconds => 0
  | .getSign => 0
  | .getBlank => 0
  | .«with» => 1
  | .negated => 0
  | .«abs» => 0
  | .add => 1
  | .subtract => 1
  | .«round» => 1
  | .total => 1
  | .«toString» => 0
  | .toJSON => 0
  | .toLocaleString => 0
  | .valueOf => 0

/-- `Temporal.PlainDate`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive PlainDateFn where
  /-- `Temporal.PlainDate`. -/
  | ctor
  /-- `Temporal.PlainDate.from`. -/
  | «from»
  /-- `Temporal.PlainDate.compare`. -/
  | compare
  /-- `get Temporal.PlainDate.prototype.calendarId`. -/
  | getCalendarId
  /-- `get Temporal.PlainDate.prototype.era`. -/
  | getEra
  /-- `get Temporal.PlainDate.prototype.eraYear`. -/
  | getEraYear
  /-- `get Temporal.PlainDate.prototype.year`. -/
  | getYear
  /-- `get Temporal.PlainDate.prototype.month`. -/
  | getMonth
  /-- `get Temporal.PlainDate.prototype.monthCode`. -/
  | getMonthCode
  /-- `get Temporal.PlainDate.prototype.day`. -/
  | getDay
  /-- `get Temporal.PlainDate.prototype.dayOfWeek`. -/
  | getDayOfWeek
  /-- `get Temporal.PlainDate.prototype.dayOfYear`. -/
  | getDayOfYear
  /-- `get Temporal.PlainDate.prototype.weekOfYear`. -/
  | getWeekOfYear
  /-- `get Temporal.PlainDate.prototype.yearOfWeek`. -/
  | getYearOfWeek
  /-- `get Temporal.PlainDate.prototype.daysInWeek`. -/
  | getDaysInWeek
  /-- `get Temporal.PlainDate.prototype.daysInMonth`. -/
  | getDaysInMonth
  /-- `get Temporal.PlainDate.prototype.daysInYear`. -/
  | getDaysInYear
  /-- `get Temporal.PlainDate.prototype.monthsInYear`. -/
  | getMonthsInYear
  /-- `get Temporal.PlainDate.prototype.inLeapYear`. -/
  | getInLeapYear
  /-- `Temporal.PlainDate.prototype.toPlainYearMonth`. -/
  | toPlainYearMonth
  /-- `Temporal.PlainDate.prototype.toPlainMonthDay`. -/
  | toPlainMonthDay
  /-- `Temporal.PlainDate.prototype.add`. -/
  | add
  /-- `Temporal.PlainDate.prototype.subtract`. -/
  | subtract
  /-- `Temporal.PlainDate.prototype.with`. -/
  | «with»
  /-- `Temporal.PlainDate.prototype.withCalendar`. -/
  | withCalendar
  /-- `Temporal.PlainDate.prototype.until`. -/
  | until
  /-- `Temporal.PlainDate.prototype.since`. -/
  | since
  /-- `Temporal.PlainDate.prototype.equals`. -/
  | equals
  /-- `Temporal.PlainDate.prototype.toPlainDateTime`. -/
  | toPlainDateTime
  /-- `Temporal.PlainDate.prototype.toZonedDateTime`. -/
  | toZonedDateTime
  /-- `Temporal.PlainDate.prototype.toString`. -/
  | «toString»
  /-- `Temporal.PlainDate.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.PlainDate.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.PlainDate.prototype.valueOf`. -/
  | valueOf
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def PlainDateFn.all : List PlainDateFn :=
  [ .ctor, .«from», .compare, .getCalendarId, .getEra, .getEraYear, .getYear, .getMonth, .getMonthCode, .getDay, .getDayOfWeek, .getDayOfYear, .getWeekOfYear, .getYearOfWeek, .getDaysInWeek, .getDaysInMonth, .getDaysInYear, .getMonthsInYear, .getInLeapYear, .toPlainYearMonth, .toPlainMonthDay, .add, .subtract, .«with», .withCalendar, .until, .since, .equals, .toPlainDateTime, .toZonedDateTime, .«toString», .toLocaleString, .toJSON, .valueOf ]

/-- A member's `name` property. -/
def PlainDateFn.name : PlainDateFn → String
  | .ctor => "PlainDate"
  | .«from» => "from"
  | .compare => "compare"
  | .getCalendarId => "get calendarId"
  | .getEra => "get era"
  | .getEraYear => "get eraYear"
  | .getYear => "get year"
  | .getMonth => "get month"
  | .getMonthCode => "get monthCode"
  | .getDay => "get day"
  | .getDayOfWeek => "get dayOfWeek"
  | .getDayOfYear => "get dayOfYear"
  | .getWeekOfYear => "get weekOfYear"
  | .getYearOfWeek => "get yearOfWeek"
  | .getDaysInWeek => "get daysInWeek"
  | .getDaysInMonth => "get daysInMonth"
  | .getDaysInYear => "get daysInYear"
  | .getMonthsInYear => "get monthsInYear"
  | .getInLeapYear => "get inLeapYear"
  | .toPlainYearMonth => "toPlainYearMonth"
  | .toPlainMonthDay => "toPlainMonthDay"
  | .add => "add"
  | .subtract => "subtract"
  | .«with» => "with"
  | .withCalendar => "withCalendar"
  | .until => "until"
  | .since => "since"
  | .equals => "equals"
  | .toPlainDateTime => "toPlainDateTime"
  | .toZonedDateTime => "toZonedDateTime"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"

/-- A member's `length` property. -/
def PlainDateFn.length : PlainDateFn → Nat
  | .ctor => 3
  | .«from» => 1
  | .compare => 2
  | .getCalendarId => 0
  | .getEra => 0
  | .getEraYear => 0
  | .getYear => 0
  | .getMonth => 0
  | .getMonthCode => 0
  | .getDay => 0
  | .getDayOfWeek => 0
  | .getDayOfYear => 0
  | .getWeekOfYear => 0
  | .getYearOfWeek => 0
  | .getDaysInWeek => 0
  | .getDaysInMonth => 0
  | .getDaysInYear => 0
  | .getMonthsInYear => 0
  | .getInLeapYear => 0
  | .toPlainYearMonth => 0
  | .toPlainMonthDay => 0
  | .add => 1
  | .subtract => 1
  | .«with» => 1
  | .withCalendar => 1
  | .until => 1
  | .since => 1
  | .equals => 1
  | .toPlainDateTime => 0
  | .toZonedDateTime => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0

/-- `Temporal.PlainDateTime`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive PlainDateTimeFn where
  /-- `Temporal.PlainDateTime`. -/
  | ctor
  /-- `Temporal.PlainDateTime.from`. -/
  | «from»
  /-- `Temporal.PlainDateTime.compare`. -/
  | compare
  /-- `get Temporal.PlainDateTime.prototype.calendarId`. -/
  | getCalendarId
  /-- `get Temporal.PlainDateTime.prototype.era`. -/
  | getEra
  /-- `get Temporal.PlainDateTime.prototype.eraYear`. -/
  | getEraYear
  /-- `get Temporal.PlainDateTime.prototype.year`. -/
  | getYear
  /-- `get Temporal.PlainDateTime.prototype.month`. -/
  | getMonth
  /-- `get Temporal.PlainDateTime.prototype.monthCode`. -/
  | getMonthCode
  /-- `get Temporal.PlainDateTime.prototype.day`. -/
  | getDay
  /-- `get Temporal.PlainDateTime.prototype.hour`. -/
  | getHour
  /-- `get Temporal.PlainDateTime.prototype.minute`. -/
  | getMinute
  /-- `get Temporal.PlainDateTime.prototype.second`. -/
  | getSecond
  /-- `get Temporal.PlainDateTime.prototype.millisecond`. -/
  | getMillisecond
  /-- `get Temporal.PlainDateTime.prototype.microsecond`. -/
  | getMicrosecond
  /-- `get Temporal.PlainDateTime.prototype.nanosecond`. -/
  | getNanosecond
  /-- `get Temporal.PlainDateTime.prototype.dayOfWeek`. -/
  | getDayOfWeek
  /-- `get Temporal.PlainDateTime.prototype.dayOfYear`. -/
  | getDayOfYear
  /-- `get Temporal.PlainDateTime.prototype.weekOfYear`. -/
  | getWeekOfYear
  /-- `get Temporal.PlainDateTime.prototype.yearOfWeek`. -/
  | getYearOfWeek
  /-- `get Temporal.PlainDateTime.prototype.daysInWeek`. -/
  | getDaysInWeek
  /-- `get Temporal.PlainDateTime.prototype.daysInMonth`. -/
  | getDaysInMonth
  /-- `get Temporal.PlainDateTime.prototype.daysInYear`. -/
  | getDaysInYear
  /-- `get Temporal.PlainDateTime.prototype.monthsInYear`. -/
  | getMonthsInYear
  /-- `get Temporal.PlainDateTime.prototype.inLeapYear`. -/
  | getInLeapYear
  /-- `Temporal.PlainDateTime.prototype.with`. -/
  | «with»
  /-- `Temporal.PlainDateTime.prototype.withPlainTime`. -/
  | withPlainTime
  /-- `Temporal.PlainDateTime.prototype.withCalendar`. -/
  | withCalendar
  /-- `Temporal.PlainDateTime.prototype.add`. -/
  | add
  /-- `Temporal.PlainDateTime.prototype.subtract`. -/
  | subtract
  /-- `Temporal.PlainDateTime.prototype.until`. -/
  | until
  /-- `Temporal.PlainDateTime.prototype.since`. -/
  | since
  /-- `Temporal.PlainDateTime.prototype.round`. -/
  | «round»
  /-- `Temporal.PlainDateTime.prototype.equals`. -/
  | equals
  /-- `Temporal.PlainDateTime.prototype.toString`. -/
  | «toString»
  /-- `Temporal.PlainDateTime.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.PlainDateTime.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.PlainDateTime.prototype.valueOf`. -/
  | valueOf
  /-- `Temporal.PlainDateTime.prototype.toZonedDateTime`. -/
  | toZonedDateTime
  /-- `Temporal.PlainDateTime.prototype.toPlainDate`. -/
  | toPlainDate
  /-- `Temporal.PlainDateTime.prototype.toPlainTime`. -/
  | toPlainTime
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def PlainDateTimeFn.all : List PlainDateTimeFn :=
  [ .ctor, .«from», .compare, .getCalendarId, .getEra, .getEraYear, .getYear, .getMonth, .getMonthCode, .getDay, .getHour, .getMinute, .getSecond, .getMillisecond, .getMicrosecond, .getNanosecond, .getDayOfWeek, .getDayOfYear, .getWeekOfYear, .getYearOfWeek, .getDaysInWeek, .getDaysInMonth, .getDaysInYear, .getMonthsInYear, .getInLeapYear, .«with», .withPlainTime, .withCalendar, .add, .subtract, .until, .since, .«round», .equals, .«toString», .toLocaleString, .toJSON, .valueOf, .toZonedDateTime, .toPlainDate, .toPlainTime ]

/-- A member's `name` property. -/
def PlainDateTimeFn.name : PlainDateTimeFn → String
  | .ctor => "PlainDateTime"
  | .«from» => "from"
  | .compare => "compare"
  | .getCalendarId => "get calendarId"
  | .getEra => "get era"
  | .getEraYear => "get eraYear"
  | .getYear => "get year"
  | .getMonth => "get month"
  | .getMonthCode => "get monthCode"
  | .getDay => "get day"
  | .getHour => "get hour"
  | .getMinute => "get minute"
  | .getSecond => "get second"
  | .getMillisecond => "get millisecond"
  | .getMicrosecond => "get microsecond"
  | .getNanosecond => "get nanosecond"
  | .getDayOfWeek => "get dayOfWeek"
  | .getDayOfYear => "get dayOfYear"
  | .getWeekOfYear => "get weekOfYear"
  | .getYearOfWeek => "get yearOfWeek"
  | .getDaysInWeek => "get daysInWeek"
  | .getDaysInMonth => "get daysInMonth"
  | .getDaysInYear => "get daysInYear"
  | .getMonthsInYear => "get monthsInYear"
  | .getInLeapYear => "get inLeapYear"
  | .«with» => "with"
  | .withPlainTime => "withPlainTime"
  | .withCalendar => "withCalendar"
  | .add => "add"
  | .subtract => "subtract"
  | .until => "until"
  | .since => "since"
  | .«round» => "round"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"
  | .toZonedDateTime => "toZonedDateTime"
  | .toPlainDate => "toPlainDate"
  | .toPlainTime => "toPlainTime"

/-- A member's `length` property. -/
def PlainDateTimeFn.length : PlainDateTimeFn → Nat
  | .ctor => 3
  | .«from» => 1
  | .compare => 2
  | .getCalendarId => 0
  | .getEra => 0
  | .getEraYear => 0
  | .getYear => 0
  | .getMonth => 0
  | .getMonthCode => 0
  | .getDay => 0
  | .getHour => 0
  | .getMinute => 0
  | .getSecond => 0
  | .getMillisecond => 0
  | .getMicrosecond => 0
  | .getNanosecond => 0
  | .getDayOfWeek => 0
  | .getDayOfYear => 0
  | .getWeekOfYear => 0
  | .getYearOfWeek => 0
  | .getDaysInWeek => 0
  | .getDaysInMonth => 0
  | .getDaysInYear => 0
  | .getMonthsInYear => 0
  | .getInLeapYear => 0
  | .«with» => 1
  | .withPlainTime => 0
  | .withCalendar => 1
  | .add => 1
  | .subtract => 1
  | .until => 1
  | .since => 1
  | .«round» => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0
  | .toZonedDateTime => 1
  | .toPlainDate => 0
  | .toPlainTime => 0

/-- `Temporal.PlainYearMonth`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive PlainYearMonthFn where
  /-- `Temporal.PlainYearMonth`. -/
  | ctor
  /-- `Temporal.PlainYearMonth.from`. -/
  | «from»
  /-- `Temporal.PlainYearMonth.compare`. -/
  | compare
  /-- `get Temporal.PlainYearMonth.prototype.calendarId`. -/
  | getCalendarId
  /-- `get Temporal.PlainYearMonth.prototype.era`. -/
  | getEra
  /-- `get Temporal.PlainYearMonth.prototype.eraYear`. -/
  | getEraYear
  /-- `get Temporal.PlainYearMonth.prototype.year`. -/
  | getYear
  /-- `get Temporal.PlainYearMonth.prototype.month`. -/
  | getMonth
  /-- `get Temporal.PlainYearMonth.prototype.monthCode`. -/
  | getMonthCode
  /-- `get Temporal.PlainYearMonth.prototype.daysInYear`. -/
  | getDaysInYear
  /-- `get Temporal.PlainYearMonth.prototype.daysInMonth`. -/
  | getDaysInMonth
  /-- `get Temporal.PlainYearMonth.prototype.monthsInYear`. -/
  | getMonthsInYear
  /-- `get Temporal.PlainYearMonth.prototype.inLeapYear`. -/
  | getInLeapYear
  /-- `Temporal.PlainYearMonth.prototype.with`. -/
  | «with»
  /-- `Temporal.PlainYearMonth.prototype.add`. -/
  | add
  /-- `Temporal.PlainYearMonth.prototype.subtract`. -/
  | subtract
  /-- `Temporal.PlainYearMonth.prototype.until`. -/
  | until
  /-- `Temporal.PlainYearMonth.prototype.since`. -/
  | since
  /-- `Temporal.PlainYearMonth.prototype.equals`. -/
  | equals
  /-- `Temporal.PlainYearMonth.prototype.toString`. -/
  | «toString»
  /-- `Temporal.PlainYearMonth.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.PlainYearMonth.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.PlainYearMonth.prototype.valueOf`. -/
  | valueOf
  /-- `Temporal.PlainYearMonth.prototype.toPlainDate`. -/
  | toPlainDate
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def PlainYearMonthFn.all : List PlainYearMonthFn :=
  [ .ctor, .«from», .compare, .getCalendarId, .getEra, .getEraYear, .getYear, .getMonth, .getMonthCode, .getDaysInYear, .getDaysInMonth, .getMonthsInYear, .getInLeapYear, .«with», .add, .subtract, .until, .since, .equals, .«toString», .toLocaleString, .toJSON, .valueOf, .toPlainDate ]

/-- A member's `name` property. -/
def PlainYearMonthFn.name : PlainYearMonthFn → String
  | .ctor => "PlainYearMonth"
  | .«from» => "from"
  | .compare => "compare"
  | .getCalendarId => "get calendarId"
  | .getEra => "get era"
  | .getEraYear => "get eraYear"
  | .getYear => "get year"
  | .getMonth => "get month"
  | .getMonthCode => "get monthCode"
  | .getDaysInYear => "get daysInYear"
  | .getDaysInMonth => "get daysInMonth"
  | .getMonthsInYear => "get monthsInYear"
  | .getInLeapYear => "get inLeapYear"
  | .«with» => "with"
  | .add => "add"
  | .subtract => "subtract"
  | .until => "until"
  | .since => "since"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"
  | .toPlainDate => "toPlainDate"

/-- A member's `length` property. -/
def PlainYearMonthFn.length : PlainYearMonthFn → Nat
  | .ctor => 2
  | .«from» => 1
  | .compare => 2
  | .getCalendarId => 0
  | .getEra => 0
  | .getEraYear => 0
  | .getYear => 0
  | .getMonth => 0
  | .getMonthCode => 0
  | .getDaysInYear => 0
  | .getDaysInMonth => 0
  | .getMonthsInYear => 0
  | .getInLeapYear => 0
  | .«with» => 1
  | .add => 1
  | .subtract => 1
  | .until => 1
  | .since => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0
  | .toPlainDate => 1

/-- `Temporal.PlainMonthDay`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive PlainMonthDayFn where
  /-- `Temporal.PlainMonthDay`. -/
  | ctor
  /-- `Temporal.PlainMonthDay.from`. -/
  | «from»
  /-- `get Temporal.PlainMonthDay.prototype.calendarId`. -/
  | getCalendarId
  /-- `get Temporal.PlainMonthDay.prototype.monthCode`. -/
  | getMonthCode
  /-- `get Temporal.PlainMonthDay.prototype.day`. -/
  | getDay
  /-- `Temporal.PlainMonthDay.prototype.with`. -/
  | «with»
  /-- `Temporal.PlainMonthDay.prototype.equals`. -/
  | equals
  /-- `Temporal.PlainMonthDay.prototype.toString`. -/
  | «toString»
  /-- `Temporal.PlainMonthDay.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.PlainMonthDay.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.PlainMonthDay.prototype.valueOf`. -/
  | valueOf
  /-- `Temporal.PlainMonthDay.prototype.toPlainDate`. -/
  | toPlainDate
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def PlainMonthDayFn.all : List PlainMonthDayFn :=
  [ .ctor, .«from», .getCalendarId, .getMonthCode, .getDay, .«with», .equals, .«toString», .toLocaleString, .toJSON, .valueOf, .toPlainDate ]

/-- A member's `name` property. -/
def PlainMonthDayFn.name : PlainMonthDayFn → String
  | .ctor => "PlainMonthDay"
  | .«from» => "from"
  | .getCalendarId => "get calendarId"
  | .getMonthCode => "get monthCode"
  | .getDay => "get day"
  | .«with» => "with"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"
  | .toPlainDate => "toPlainDate"

/-- A member's `length` property. -/
def PlainMonthDayFn.length : PlainMonthDayFn → Nat
  | .ctor => 2
  | .«from» => 1
  | .getCalendarId => 0
  | .getMonthCode => 0
  | .getDay => 0
  | .«with» => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0
  | .toPlainDate => 1

/-- `BigInt`'s members: the function, its two statics, and its
prototype's three methods, in the order the realm lays them out. -/
inductive BigIntFn where
  /-- `BigInt`. -/
  | ctor
  /-- `BigInt.asIntN`. -/
  | asIntN
  /-- `BigInt.asUintN`. -/
  | asUintN
  /-- `BigInt.prototype.toString`. -/
  | «toString»
  /-- `BigInt.prototype.valueOf`. -/
  | valueOf
  /-- `BigInt.prototype.toLocaleString`. -/
  | toLocaleString
deriving Repr, DecidableEq, Inhabited

/-- Every member, in realm order. -/
def BigIntFn.all : List BigIntFn :=
  [ .ctor, .asIntN, .asUintN, .«toString», .valueOf, .toLocaleString ]

/-- A member's `name` property. -/
def BigIntFn.name : BigIntFn → String
  | .ctor => "BigInt"
  | .asIntN => "asIntN"
  | .asUintN => "asUintN"
  | .«toString» => "toString"
  | .valueOf => "valueOf"
  | .toLocaleString => "toLocaleString"

/-- A member's `length` property. -/
def BigIntFn.length : BigIntFn → Nat
  | .ctor => 1
  | .asIntN => 2
  | .asUintN => 2
  | .«toString» => 0
  | .valueOf => 0
  | .toLocaleString => 0

/-- `Temporal.Instant`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive InstantFn where
  /-- `Temporal.Instant`. -/
  | ctor
  /-- `Temporal.Instant.from`. -/
  | «from»
  /-- `Temporal.Instant.fromEpochMilliseconds`. -/
  | fromEpochMilliseconds
  /-- `Temporal.Instant.fromEpochNanoseconds`. -/
  | fromEpochNanoseconds
  /-- `Temporal.Instant.compare`. -/
  | compare
  /-- `get Temporal.Instant.prototype.epochMilliseconds`. -/
  | getEpochMilliseconds
  /-- `get Temporal.Instant.prototype.epochNanoseconds`. -/
  | getEpochNanoseconds
  /-- `Temporal.Instant.prototype.add`. -/
  | add
  /-- `Temporal.Instant.prototype.subtract`. -/
  | subtract
  /-- `Temporal.Instant.prototype.until`. -/
  | until
  /-- `Temporal.Instant.prototype.since`. -/
  | since
  /-- `Temporal.Instant.prototype.round`. -/
  | «round»
  /-- `Temporal.Instant.prototype.equals`. -/
  | equals
  /-- `Temporal.Instant.prototype.toString`. -/
  | «toString»
  /-- `Temporal.Instant.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.Instant.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.Instant.prototype.valueOf`. -/
  | valueOf
  /-- `Temporal.Instant.prototype.toZonedDateTimeISO`. -/
  | toZonedDateTimeISO
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def InstantFn.all : List InstantFn :=
  [ .ctor, .«from», .fromEpochMilliseconds, .fromEpochNanoseconds, .compare,
    .getEpochMilliseconds, .getEpochNanoseconds, .add, .subtract, .until, .since, .«round»,
    .equals, .«toString», .toLocaleString, .toJSON, .valueOf, .toZonedDateTimeISO ]

/-- A member's `name` property. -/
def InstantFn.name : InstantFn → String
  | .ctor => "Instant"
  | .«from» => "from"
  | .fromEpochMilliseconds => "fromEpochMilliseconds"
  | .fromEpochNanoseconds => "fromEpochNanoseconds"
  | .compare => "compare"
  | .getEpochMilliseconds => "get epochMilliseconds"
  | .getEpochNanoseconds => "get epochNanoseconds"
  | .add => "add"
  | .subtract => "subtract"
  | .until => "until"
  | .since => "since"
  | .«round» => "round"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"
  | .toZonedDateTimeISO => "toZonedDateTimeISO"

/-- A member's `length` property. -/
def InstantFn.length : InstantFn → Nat
  | .ctor => 1
  | .«from» => 1
  | .fromEpochMilliseconds => 1
  | .fromEpochNanoseconds => 1
  | .compare => 2
  | .getEpochMilliseconds => 0
  | .getEpochNanoseconds => 0
  | .add => 1
  | .subtract => 1
  | .until => 1
  | .since => 1
  | .«round» => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0
  | .toZonedDateTimeISO => 1

/-- `Temporal.ZonedDateTime`'s members: the constructor, its statics, and its
prototype's accessors and methods, in the order the realm lays them out. -/
inductive ZonedDateTimeFn where
  /-- `Temporal.ZonedDateTime`. -/
  | ctor
  /-- `Temporal.ZonedDateTime.from`. -/
  | «from»
  /-- `Temporal.ZonedDateTime.compare`. -/
  | compare
  /-- `get Temporal.ZonedDateTime.prototype.calendarId`. -/
  | getCalendarId
  /-- `get Temporal.ZonedDateTime.prototype.timeZoneId`. -/
  | getTimeZoneId
  /-- `get Temporal.ZonedDateTime.prototype.era`. -/
  | getEra
  /-- `get Temporal.ZonedDateTime.prototype.eraYear`. -/
  | getEraYear
  /-- `get Temporal.ZonedDateTime.prototype.year`. -/
  | getYear
  /-- `get Temporal.ZonedDateTime.prototype.month`. -/
  | getMonth
  /-- `get Temporal.ZonedDateTime.prototype.monthCode`. -/
  | getMonthCode
  /-- `get Temporal.ZonedDateTime.prototype.day`. -/
  | getDay
  /-- `get Temporal.ZonedDateTime.prototype.hour`. -/
  | getHour
  /-- `get Temporal.ZonedDateTime.prototype.minute`. -/
  | getMinute
  /-- `get Temporal.ZonedDateTime.prototype.second`. -/
  | getSecond
  /-- `get Temporal.ZonedDateTime.prototype.millisecond`. -/
  | getMillisecond
  /-- `get Temporal.ZonedDateTime.prototype.microsecond`. -/
  | getMicrosecond
  /-- `get Temporal.ZonedDateTime.prototype.nanosecond`. -/
  | getNanosecond
  /-- `get Temporal.ZonedDateTime.prototype.epochMilliseconds`. -/
  | getEpochMilliseconds
  /-- `get Temporal.ZonedDateTime.prototype.epochNanoseconds`. -/
  | getEpochNanoseconds
  /-- `get Temporal.ZonedDateTime.prototype.dayOfWeek`. -/
  | getDayOfWeek
  /-- `get Temporal.ZonedDateTime.prototype.dayOfYear`. -/
  | getDayOfYear
  /-- `get Temporal.ZonedDateTime.prototype.weekOfYear`. -/
  | getWeekOfYear
  /-- `get Temporal.ZonedDateTime.prototype.yearOfWeek`. -/
  | getYearOfWeek
  /-- `get Temporal.ZonedDateTime.prototype.hoursInDay`. -/
  | getHoursInDay
  /-- `get Temporal.ZonedDateTime.prototype.daysInWeek`. -/
  | getDaysInWeek
  /-- `get Temporal.ZonedDateTime.prototype.daysInMonth`. -/
  | getDaysInMonth
  /-- `get Temporal.ZonedDateTime.prototype.daysInYear`. -/
  | getDaysInYear
  /-- `get Temporal.ZonedDateTime.prototype.monthsInYear`. -/
  | getMonthsInYear
  /-- `get Temporal.ZonedDateTime.prototype.inLeapYear`. -/
  | getInLeapYear
  /-- `get Temporal.ZonedDateTime.prototype.offsetNanoseconds`. -/
  | getOffsetNanoseconds
  /-- `get Temporal.ZonedDateTime.prototype.offset`. -/
  | getOffset
  /-- `Temporal.ZonedDateTime.prototype.with`. -/
  | «with»
  /-- `Temporal.ZonedDateTime.prototype.withPlainTime`. -/
  | withPlainTime
  /-- `Temporal.ZonedDateTime.prototype.withTimeZone`. -/
  | withTimeZone
  /-- `Temporal.ZonedDateTime.prototype.withCalendar`. -/
  | withCalendar
  /-- `Temporal.ZonedDateTime.prototype.add`. -/
  | add
  /-- `Temporal.ZonedDateTime.prototype.subtract`. -/
  | subtract
  /-- `Temporal.ZonedDateTime.prototype.until`. -/
  | until
  /-- `Temporal.ZonedDateTime.prototype.since`. -/
  | since
  /-- `Temporal.ZonedDateTime.prototype.round`. -/
  | «round»
  /-- `Temporal.ZonedDateTime.prototype.equals`. -/
  | equals
  /-- `Temporal.ZonedDateTime.prototype.toString`. -/
  | «toString»
  /-- `Temporal.ZonedDateTime.prototype.toLocaleString`. -/
  | toLocaleString
  /-- `Temporal.ZonedDateTime.prototype.toJSON`. -/
  | toJSON
  /-- `Temporal.ZonedDateTime.prototype.valueOf`. -/
  | valueOf
  /-- `Temporal.ZonedDateTime.prototype.startOfDay`. -/
  | startOfDay
  /-- `Temporal.ZonedDateTime.prototype.getTimeZoneTransition`. -/
  | getTimeZoneTransition
  /-- `Temporal.ZonedDateTime.prototype.toInstant`. -/
  | toInstant
  /-- `Temporal.ZonedDateTime.prototype.toPlainDate`. -/
  | toPlainDate
  /-- `Temporal.ZonedDateTime.prototype.toPlainTime`. -/
  | toPlainTime
  /-- `Temporal.ZonedDateTime.prototype.toPlainDateTime`. -/
  | toPlainDateTime
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def ZonedDateTimeFn.all : List ZonedDateTimeFn :=
  [ .ctor, .«from», .compare, .getCalendarId, .getTimeZoneId, .getEra, .getEraYear, .getYear,
    .getMonth, .getMonthCode, .getDay, .getHour, .getMinute, .getSecond, .getMillisecond,
    .getMicrosecond, .getNanosecond, .getEpochMilliseconds, .getEpochNanoseconds, .getDayOfWeek,
    .getDayOfYear, .getWeekOfYear, .getYearOfWeek, .getHoursInDay, .getDaysInWeek,
    .getDaysInMonth, .getDaysInYear, .getMonthsInYear, .getInLeapYear, .getOffsetNanoseconds,
    .getOffset, .«with», .withPlainTime, .withTimeZone, .withCalendar, .add, .subtract, .until,
    .since, .«round», .equals, .«toString», .toLocaleString, .toJSON, .valueOf, .startOfDay,
    .getTimeZoneTransition, .toInstant, .toPlainDate, .toPlainTime, .toPlainDateTime ]

/-- A member's `name` property. -/
def ZonedDateTimeFn.name : ZonedDateTimeFn → String
  | .ctor => "ZonedDateTime"
  | .«from» => "from"
  | .compare => "compare"
  | .getCalendarId => "get calendarId"
  | .getTimeZoneId => "get timeZoneId"
  | .getEra => "get era"
  | .getEraYear => "get eraYear"
  | .getYear => "get year"
  | .getMonth => "get month"
  | .getMonthCode => "get monthCode"
  | .getDay => "get day"
  | .getHour => "get hour"
  | .getMinute => "get minute"
  | .getSecond => "get second"
  | .getMillisecond => "get millisecond"
  | .getMicrosecond => "get microsecond"
  | .getNanosecond => "get nanosecond"
  | .getEpochMilliseconds => "get epochMilliseconds"
  | .getEpochNanoseconds => "get epochNanoseconds"
  | .getDayOfWeek => "get dayOfWeek"
  | .getDayOfYear => "get dayOfYear"
  | .getWeekOfYear => "get weekOfYear"
  | .getYearOfWeek => "get yearOfWeek"
  | .getHoursInDay => "get hoursInDay"
  | .getDaysInWeek => "get daysInWeek"
  | .getDaysInMonth => "get daysInMonth"
  | .getDaysInYear => "get daysInYear"
  | .getMonthsInYear => "get monthsInYear"
  | .getInLeapYear => "get inLeapYear"
  | .getOffsetNanoseconds => "get offsetNanoseconds"
  | .getOffset => "get offset"
  | .«with» => "with"
  | .withPlainTime => "withPlainTime"
  | .withTimeZone => "withTimeZone"
  | .withCalendar => "withCalendar"
  | .add => "add"
  | .subtract => "subtract"
  | .until => "until"
  | .since => "since"
  | .«round» => "round"
  | .equals => "equals"
  | .«toString» => "toString"
  | .toLocaleString => "toLocaleString"
  | .toJSON => "toJSON"
  | .valueOf => "valueOf"
  | .startOfDay => "startOfDay"
  | .getTimeZoneTransition => "getTimeZoneTransition"
  | .toInstant => "toInstant"
  | .toPlainDate => "toPlainDate"
  | .toPlainTime => "toPlainTime"
  | .toPlainDateTime => "toPlainDateTime"

/-- A member's `length` property. -/
def ZonedDateTimeFn.length : ZonedDateTimeFn → Nat
  | .ctor => 2
  | .«from» => 1
  | .compare => 2
  | .getCalendarId => 0
  | .getTimeZoneId => 0
  | .getEra => 0
  | .getEraYear => 0
  | .getYear => 0
  | .getMonth => 0
  | .getMonthCode => 0
  | .getDay => 0
  | .getHour => 0
  | .getMinute => 0
  | .getSecond => 0
  | .getMillisecond => 0
  | .getMicrosecond => 0
  | .getNanosecond => 0
  | .getEpochMilliseconds => 0
  | .getEpochNanoseconds => 0
  | .getDayOfWeek => 0
  | .getDayOfYear => 0
  | .getWeekOfYear => 0
  | .getYearOfWeek => 0
  | .getHoursInDay => 0
  | .getDaysInWeek => 0
  | .getDaysInMonth => 0
  | .getDaysInYear => 0
  | .getMonthsInYear => 0
  | .getInLeapYear => 0
  | .getOffsetNanoseconds => 0
  | .getOffset => 0
  | .«with» => 1
  | .withPlainTime => 0
  | .withTimeZone => 1
  | .withCalendar => 1
  | .add => 1
  | .subtract => 1
  | .until => 1
  | .since => 1
  | .«round» => 1
  | .equals => 1
  | .«toString» => 0
  | .toLocaleString => 0
  | .toJSON => 0
  | .valueOf => 0
  | .startOfDay => 0
  | .getTimeZoneTransition => 1
  | .toInstant => 0
  | .toPlainDate => 0
  | .toPlainTime => 0
  | .toPlainDateTime => 0

/-- `Temporal.Now`'s members, in the order the realm lays them out. It is a
namespace object, so there is no constructor among them. -/
inductive NowFn where
  /-- `Temporal.Now.timeZoneId`. -/
  | timeZoneId
  /-- `Temporal.Now.instant`. -/
  | instant
  /-- `Temporal.Now.plainDateTimeISO`. -/
  | plainDateTimeISO
  /-- `Temporal.Now.zonedDateTimeISO`. -/
  | zonedDateTimeISO
  /-- `Temporal.Now.plainDateISO`. -/
  | plainDateISO
  /-- `Temporal.Now.plainTimeISO`. -/
  | plainTimeISO
deriving Repr, DecidableEq, Inhabited

/-- Every member, in the realm's order. -/
def NowFn.all : List NowFn :=
  [ .timeZoneId, .instant, .plainDateTimeISO, .zonedDateTimeISO, .plainDateISO, .plainTimeISO ]

/-- A member's `name` property. -/
def NowFn.name : NowFn → String
  | .timeZoneId => "timeZoneId"
  | .instant => "instant"
  | .plainDateTimeISO => "plainDateTimeISO"
  | .zonedDateTimeISO => "zonedDateTimeISO"
  | .plainDateISO => "plainDateISO"
  | .plainTimeISO => "plainTimeISO"

/-- A member's `length` property. -/
def NowFn.length : NowFn → Nat
  | .timeZoneId => 0
  | .instant => 0
  | .plainDateTimeISO => 0
  | .zonedDateTimeISO => 0
  | .plainDateISO => 0
  | .plainTimeISO => 0

/-- A `Temporal` member: its class and which member of it. -/
inductive TemporalFn where
  | plainTime (f : PlainTimeFn)
  | duration (f : DurationFn)
  | plainDate (f : PlainDateFn)
  | plainDateTime (f : PlainDateTimeFn)
  | plainYearMonth (f : PlainYearMonthFn)
  | plainMonthDay (f : PlainMonthDayFn)
  | instant (f : InstantFn)
  | zonedDateTime (f : ZonedDateTimeFn)
  | now (f : NowFn)
deriving Repr, DecidableEq, Inhabited

/-- What a `Temporal` instance carries in place of the specification's
`[[InitializedTemporal…]]` slot and its data. A date-bearing slot is an
ISO date; a year-month's day and a month-day's year are the reference
values the specification keeps. An instant is its `[[EpochNanoseconds]]`,
and a zoned date-time is that and a time zone that needs no database
(#176). -/
inductive TemporalSlot where
  | plainTime (time : Js.Temporal.IsoTime)
  | duration (duration : Js.Temporal.Duration)
  | plainDate (date : Js.Temporal.IsoDate)
  | plainDateTime (dateTime : Js.Temporal.IsoDateTime)
  | plainYearMonth (date : Js.Temporal.IsoDate)
  | plainMonthDay (date : Js.Temporal.IsoDate)
  | instant (epochNs : Int)
  | zonedDateTime (epochNs : Int) (timeZone : Js.Temporal.TimeZone)
deriving Repr, DecidableEq, Inhabited

/-- A built-in function's body: an identity Lean dispatches on, not a
`Closure`. A built-in is not self-hosted for two reasons — a native
constructor must be able to construct when called without `new`, which
no AST spells, and `[[ErrorData]]`-style internal behaviour has no source
form at all. Later slices add constructors here and an arm to
`callNative` for each.

**Every name here is prefixed by the intrinsic it belongs to** —
`mathAbs`, not `abs`; `numberIsNaN`, not `isNaN` — and not only for
readability: `scripts/check-boundary.sh` matches method-syntax `Float`
operations by name, so a constructor called `.abs`, `.floor`, `.sqrt`,
`.round`, `.ceil`, `.pow`, `.exp`, `.isNaN`, or `.isFinite` would trip
the arithmetic boundary wherever it was projected. -/
inductive NativeFn where
  /-- One of the `Error` constructors. -/
  | errorCtor (kind : ErrorKind)
  /-- `Error.prototype.toString`. -/
  | errorToString
  /-- `String`: ToString of its argument when it is called, and the
  wrapper object when it is `new`ed. `constructNative` is what `new`
  does. -/
  | stringCtor
  /-- One of `String`'s statics or one of `String.prototype`'s methods.
  The surface is **one** `NativeFn` constructor over a sub-enum rather
  than thirty-four constructors of its own, because `NativeFn` is already
  at the ceiling `Tarski/Simp.lean` documents: a `match` over sixty
  constructors with a body that size has no equation lemmas, which is why
  `callReflectNative` was split out of `callNative`, and thirty-four more
  arms would put the dispatch past it again. -/
  | string (f : StringFn)
  /-- `Object`, the constructor. -/
  | objectCtor
  /-- `Object.is`. -/
  | objectIs
  /-- `Object.keys`. -/
  | objectKeys
  /-- `Object.prototype.hasOwnProperty`. -/
  | objectHasOwnProperty
  /-- `Array`, the constructor. -/
  | arrayCtor
  /-- `Array.isArray`. -/
  | arrayIsArray
  /-- `Array.prototype.push`, generic over an array-like (23.1.3.23). -/
  | arrayPush
  /-- `Array.prototype.join`, generic over an array-like (23.1.3.18). -/
  | arrayJoin
  /-- `print`, the test262 host's one output binding. `EvalM` has no IO,
  so ToString of the first argument is appended to the intrinsic array
  `%PrintLog%` and the binary writes the log out after the run. -/
  | print
  /-- `console.log`, the second host output binding and the one
  `tarski <file.ts>` forwards to stdout. `print`'s twin: ToString of **every**
  argument, joined by one space, appended as one line to `%PrintLog%`, so
  a run's output is a single sequence in program order however it was
  written. Two differences from Node, both named in the README as limits
  of `exe`: Node inspects an object where this takes its ToString, and
  Node prints `-0` where ToString gives `0`. -/
  | consoleLog
  /-- `Number`, as a converter and as a wrapper constructor. -/
  | numberCtor
  /-- `Number.isFinite`. -/
  | numberIsFinite
  /-- `Number.isInteger`. -/
  | numberIsInteger
  /-- `Number.isNaN`. -/
  | numberIsNaN
  /-- `Number.isSafeInteger`. -/
  | numberIsSafeInteger
  /-- `Number.prototype.toString`. -/
  | numberToString
  /-- `Number.prototype.valueOf`. -/
  | numberValueOf
  /-- `Number.prototype.toFixed`. -/
  | numberToFixed
  /-- `Number.prototype.toExponential`. -/
  | numberToExponential
  /-- `Number.prototype.toPrecision`. -/
  | numberToPrecision
  /-- `Number.prototype.toLocaleString`, which is `toString()` here:
  there is no locale, ECMA-402 being outside this epic, and the method
  exists so that the tests that read its descriptor fail on the
  descriptor rather than on its absence. -/
  | numberToLocaleString
  /-- The global `parseFloat`, which is also `Number.parseFloat` — one
  function object bound in two places, as the specification has it. -/
  | parseFloat
  /-- The global `parseInt`, which is also `Number.parseInt`. -/
  | parseInt
  /-- The global `isNaN` (19.2.3), which coerces its argument through
  ToNumber where `Number.isNaN` does not. Prefixed `global`, not
  `number`, because it is a different object from `numberIsNaN`. -/
  | globalIsNaN
  /-- The global `isFinite` (19.2.2), likewise. -/
  | globalIsFinite
  /-- `Boolean`, as a converter and as a wrapper constructor. -/
  | booleanCtor
  /-- `Boolean.prototype.toString`. -/
  | booleanToString
  /-- `Boolean.prototype.valueOf`. -/
  | booleanValueOf
  /-- `Math.abs`. -/
  | mathAbs
  /-- `Math.ceil`. -/
  | mathCeil
  /-- `Math.floor`. -/
  | mathFloor
  /-- `Math.fround`. -/
  | mathFround
  /-- `Math.round`. -/
  | mathRound
  /-- `Math.sign`. -/
  | mathSign
  /-- `Math.sqrt`. -/
  | mathSqrt
  /-- `Math.trunc`. -/
  | mathTrunc
  /-- `Math.max`, variadic over the library's binary `tsMax`. -/
  | mathMax
  /-- `Math.min`, variadic over the library's binary `tsMin`. -/
  | mathMin
  /-- `Math.pow`, the library's `tsPow` — the same definition `**` is. -/
  | mathPow
  /-- `Math.clz32`, the library's `tsClz32` over ToUint32. -/
  | mathClz32
  /-- `Math.imul`, the library's `tsImul` over ToUint32. -/
  | mathImul
  /-- `%ThrowTypeError%` (10.2.4.1): the one function per realm that does
  nothing but throw a `TypeError`. It is both halves of a strict
  `arguments` object's `callee` accessor, which is why it must be a
  single object rather than a closure made per call. It has no
  `[[Construct]]`. -/
  | throwTypeError
  /-- `Object.prototype.toString`. -/
  | objectProtoToString
  /-- `Object.prototype.valueOf`. -/
  | objectProtoValueOf
  /-- `Object.prototype.toLocaleString`, which Invokes `this.toString()`
  as 20.1.3.5 has it. -/
  | objectProtoToLocaleString
  /-- `Object.prototype.isPrototypeOf`. -/
  | objectProtoIsPrototypeOf
  /-- `Object.prototype.propertyIsEnumerable`. -/
  | objectProtoPropertyIsEnumerable
  /-- `Object.assign`. -/
  | objectAssign
  /-- `Object.create`. -/
  | objectCreate
  /-- `Object.defineProperties`. -/
  | objectDefineProperties
  /-- `Object.defineProperty`. -/
  | objectDefineProperty
  /-- `Object.entries`. -/
  | objectEntries
  /-- `Object.freeze`. -/
  | objectFreeze
  /-- `Object.getOwnPropertyDescriptor`. -/
  | objectGetOwnPropertyDescriptor
  /-- `Object.getOwnPropertyDescriptors`. -/
  | objectGetOwnPropertyDescriptors
  /-- `Object.getOwnPropertyNames`. -/
  | objectGetOwnPropertyNames
  /-- `Object.getPrototypeOf`. -/
  | objectGetPrototypeOf
  /-- `Object.hasOwn`. -/
  | objectHasOwn
  /-- `Object.isExtensible`. -/
  | objectIsExtensible
  /-- `Object.isFrozen`. -/
  | objectIsFrozen
  /-- `Object.isSealed`. -/
  | objectIsSealed
  /-- `Object.preventExtensions`. -/
  | objectPreventExtensions
  /-- `Object.seal`. -/
  | objectSeal
  /-- `Object.setPrototypeOf`. -/
  | objectSetPrototypeOf
  /-- `Object.values`. -/
  | objectValues
  /-- `%Function.prototype%` itself, which is callable and answers
  `undefined` whatever it is given (20.2.3). -/
  | functionProto
  /-- The `Function` constructor. The *object* exists, because every
  `call`/`apply`/`bind` spelling and every test that reads a function's
  prototype chain goes through it; calling it is out of the epic's scope
  (`eval` by another name), so the decoder refuses `Function(...)` by
  name and an alias meets this arm's `TypeError`. -/
  | functionCtor
  /-- `Function.prototype.call`. -/
  | functionCall
  /-- `Function.prototype.apply`. -/
  | functionApply
  /-- `Function.prototype.bind`. -/
  | functionBind
  /-- `Function.prototype.toString`. -/
  | functionToString
  /-- `Symbol`, the constructor. It has a `[[Construct]]` that throws:
  `isConstructor(Symbol)` is true and `class X extends Symbol` is
  well-formed, while `new Symbol()` is a `TypeError` (20.4.1). -/
  | symbolCtor
  /-- `Symbol.for`. -/
  | symbolFor
  /-- `Symbol.keyFor`. -/
  | symbolKeyFor
  /-- `Symbol.prototype.toString`. -/
  | symbolProtoToString
  /-- `Symbol.prototype.valueOf`. -/
  | symbolProtoValueOf
  /-- `get Symbol.prototype.description`. -/
  | symbolDescription
  /-- `Symbol.prototype[@@toPrimitive]`. -/
  | symbolToPrimitive
  /-- `JSON.parse`. -/
  | jsonParse
  /-- `JSON.stringify`. -/
  | jsonStringify
  /-- The `AggregateError` constructor. -/
  | aggregateErrorCtor
  /-- `Function.prototype[@@hasInstance]`. -/
  | functionHasInstance
  /-- `Object.getOwnPropertySymbols`. -/
  | objectGetOwnPropertySymbols
  /-- `Error.isError`. -/
  | errorIsError
  /-- `%IteratorPrototype%[@@iterator]` (27.1.2.1), which answers its own
  receiver — what makes every iterator that inherits from it iterable. -/
  | iteratorProtoIterator
  /-- `get %IteratorPrototype%[@@toStringTag]`, which answers
  `"Iterator"` whatever its receiver. -/
  | iteratorProtoToStringTagGet
  /-- `set %IteratorPrototype%[@@toStringTag]`:
  SetterThatIgnoresPrototypeProperties, so the tag is assignable through
  an inheriting object as a writable data property's would be. -/
  | iteratorProtoToStringTagSet
  -- The `Iterator` global (27.1.3), `callNative`'s
  -- `callIteratorHelperNative` group.
  /-- `Iterator` (27.1.3.1.1), the abstract constructor: a call refuses,
  and so does a `new` whose NewTarget is `Iterator` itself. -/
  | iteratorCtor
  /-- `get Iterator.prototype.constructor` (27.1.4.1), which answers
  `Iterator`. -/
  | iteratorProtoConstructorGet
  /-- `set Iterator.prototype.constructor`:
  SetterThatIgnoresPrototypeProperties, as the tag's setter is. -/
  | iteratorProtoConstructorSet
  /-- `Iterator.from` (27.1.3.2.1). -/
  | iteratorFrom
  /-- `%WrapForValidIteratorPrototype%.next` (27.1.3.2.1.1.1). -/
  | iteratorWrapNext
  /-- `%WrapForValidIteratorPrototype%.return` (27.1.3.2.1.1.2). -/
  | iteratorWrapReturn
  /-- `Iterator.prototype.toArray` (27.1.4.13). -/
  | iteratorToArray
  /-- `Iterator.prototype.forEach` (27.1.4.7). -/
  | iteratorForEach
  /-- `Iterator.prototype.some` (27.1.4.11). -/
  | iteratorSome
  /-- `Iterator.prototype.every` (27.1.4.3). -/
  | iteratorEvery
  /-- `Iterator.prototype.find` (27.1.4.5). -/
  | iteratorFind
  /-- `Iterator.prototype.reduce` (27.1.4.10). -/
  | iteratorReduce
  -- The lazy helpers (27.1.4) and `%IteratorHelperPrototype%` (27.1.2.1),
  -- `callNative`'s `callIteratorLazyNative` group.
  /-- `Iterator.prototype.map` (27.1.4.8). -/
  | iteratorMap
  /-- `Iterator.prototype.filter` (27.1.4.4). -/
  | iteratorFilter
  /-- `Iterator.prototype.take` (27.1.4.12). -/
  | iteratorTake
  /-- `Iterator.prototype.drop` (27.1.4.2). -/
  | iteratorDrop
  /-- `Iterator.prototype.flatMap` (27.1.4.6). -/
  | iteratorFlatMap
  /-- `%IteratorHelperPrototype%.next` (27.1.2.1.1). -/
  | iteratorHelperNext
  /-- `%IteratorHelperPrototype%.return` (27.1.2.1.2). -/
  | iteratorHelperReturn
  /-- `Iterator.concat` (27.1.3.1). -/
  | iteratorConcat
  /-- `Iterator.prototype.includes`, a proposal: SameValueZero against
  each value after the first `skippedElements`. -/
  | iteratorIncludes
  /-- `Iterator.prototype.join`, a proposal: `Array.prototype.join` over
  an iterator. -/
  | iteratorJoin
  /-- `Iterator.prototype.chunks`, a proposal: the values `n` at a time. -/
  | iteratorChunks
  /-- `Iterator.prototype.windows`, a proposal: every run of `n`
  consecutive values. -/
  | iteratorWindows
  /-- `Iterator.zip` (27.1.3). -/
  | iteratorZip
  /-- `Iterator.zipKeyed` (27.1.3). -/
  | iteratorZipKeyed
  /-- `Iterator.prototype[@@dispose]` (27.1.4.14). -/
  | iteratorProtoDispose
  /-- `%ArrayIteratorPrototype%.next` (23.1.5.2.1). -/
  | arrayIteratorNext
  /-- `Array.prototype.keys` (23.1.3.19). -/
  | arrayKeys
  /-- `Array.prototype.values` (23.1.3.38). `Array.prototype[@@iterator]`
  is this same function object (23.1.3.40). -/
  | arrayValues
  /-- `Array.prototype.entries` (23.1.3.5). -/
  | arrayEntries
  /-- `Object.fromEntries` (20.1.2.7). -/
  | objectFromEntries
  /-- `Object.groupBy` (20.1.2.9). -/
  | objectGroupBy
  /-- `String.prototype[@@iterator]` (22.1.3.36). -/
  | stringProtoIterator
  /-- `%StringIteratorPrototype%.next` (22.1.5.1.1). -/
  | stringIteratorNext
  -- The rest of the `Array` surface, 23.1.2 and 23.1.3, every one of
  -- them generic over an array-like as the specification has it.
  -- `callNative` routes the whole group to `callArrayNative`, for the
  -- reason it routes the `Object` and `Function` group to
  -- `callReflectNative`.
  /-- `Array.from` (23.1.2.1). The iterable path is lakatos-ts/lakatos#394's; an array-like is read by index here. -/
  | arrayFrom
  /-- `Array.of` (23.1.2.3). -/
  | arrayOf
  /-- `Array.prototype.at` (23.1.3.1). -/
  | arrayAt
  /-- `Array.prototype.concat` (23.1.3.2). -/
  | arrayConcat
  /-- `Array.prototype.copyWithin` (23.1.3.4). -/
  | arrayCopyWithin
  /-- `Array.prototype.every` (23.1.3.6). -/
  | arrayEvery
  /-- `Array.prototype.fill` (23.1.3.7). -/
  | arrayFill
  /-- `Array.prototype.filter` (23.1.3.8). -/
  | arrayFilter
  /-- `Array.prototype.find` (23.1.3.9). -/
  | arrayFind
  /-- `Array.prototype.findIndex` (23.1.3.10). -/
  | arrayFindIndex
  /-- `Array.prototype.flat` (23.1.3.13). -/
  | arrayFlat
  /-- `Array.prototype.flatMap` (23.1.3.14). -/
  | arrayFlatMap
  /-- `Array.prototype.forEach` (23.1.3.15). -/
  | arrayForEach
  /-- `Array.prototype.includes` (23.1.3.16). -/
  | arrayIncludes
  /-- `Array.prototype.indexOf` (23.1.3.17). -/
  | arrayIndexOf
  /-- `Array.prototype.lastIndexOf` (23.1.3.20). -/
  | arrayLastIndexOf
  /-- `Array.prototype.map` (23.1.3.21). -/
  | arrayMap
  /-- `Array.prototype.pop` (23.1.3.22). -/
  | arrayPop
  /-- `Array.prototype.reduce` (23.1.3.24). -/
  | arrayReduce
  /-- `Array.prototype.reduceRight` (23.1.3.25). -/
  | arrayReduceRight
  /-- `Array.prototype.reverse` (23.1.3.26). -/
  | arrayReverse
  /-- `Array.prototype.shift` (23.1.3.27). -/
  | arrayShift
  /-- `Array.prototype.slice` (23.1.3.28). -/
  | arraySlice
  /-- `Array.prototype.some` (23.1.3.29). -/
  | arraySome
  /-- `Array.prototype.sort` (23.1.3.30). -/
  | arraySort
  /-- `Array.prototype.splice` (23.1.3.31). -/
  | arraySplice
  /-- `Array.prototype.toLocaleString` (23.1.3.32). It Invokes each element's own `toLocaleString`; ECMA-402 is outside this epic. -/
  | arrayToLocaleString
  /-- `Array.prototype.toString` (23.1.3.36). -/
  | arrayToString
  /-- `Array.prototype.unshift` (23.1.3.37). -/
  | arrayUnshift
  -- ES2023's six (#56): `find` and `findIndex` counting down, and the
  -- four change-by-copy members, each its ES2022 twin written into a
  -- fresh array made by ArrayCreate rather than ArraySpeciesCreate.
  /-- `Array.prototype.findLast` (23.1.3.11). -/
  | arrayFindLast
  /-- `Array.prototype.findLastIndex` (23.1.3.12). -/
  | arrayFindLastIndex
  /-- `Array.prototype.toReversed` (23.1.3.34). -/
  | arrayToReversed
  /-- `Array.prototype.toSorted` (23.1.3.35). -/
  | arrayToSorted
  /-- `Array.prototype.toSpliced` (23.1.3.36). -/
  | arrayToSpliced
  /-- `Array.prototype.with` (23.1.3.39). -/
  | arrayWith
  /-- `get Array[@@species]` (23.1.2.5). It answers its receiver, which
  is how a subclass constructor becomes its own species. -/
  | arraySpecies
  /-- A member of the `Temporal` namespace's classes. One constructor over
  `TemporalFn`, as `string` is over `StringFn`. -/
  | temporal (f : TemporalFn)
  /-- A member of the `BigInt` surface, one constructor over `BigIntFn`. -/
  | bigint (f : BigIntFn)
deriving Repr, DecidableEq, Inhabited

/-- A bound function exotic object's three internal slots plus the one
fact about its target a walk would otherwise have to recompute.
BoundFunctionCreate (10.4.1.3) decides `[[Construct]]`'s presence once,
from a target whose constructibility never changes, so it is data here
rather than a read of the heap. -/
structure BoundFunction where
  /-- `[[BoundTargetFunction]]`. -/
  target : Ref
  /-- `[[BoundThis]]`. -/
  boundThis : Value
  /-- `[[BoundArguments]]`, prepended to every call's arguments. -/
  boundArgs : List Value
  /-- Whether the target had a `[[Construct]]` when `bind` ran. -/
  constructs : Bool
deriving Repr, Inhabited

/-- `[[Call]]`: user code, a built-in, or a bound function. -/
inductive Callable where
  | closure (c : Closure)
  | native (f : NativeFn)
  /-- A bound function exotic object (10.4.1): calling it calls the
  target with the bound `this` and the bound arguments in front. -/
  | bound (b : BoundFunction)
deriving Repr, Inhabited

/-- An Iterator Record (7.4.1) without `[[Done]]`: the iterator object
and its `next`, which GetIterator reads **once**, so replacing `next`
after the loop has started changes nothing. *Done* is not a field here
but a code path — see `Tarski/Eval.lean`'s header. It is here, and
decidable, because an `Iterator.from` wrapper keeps one in a slot. -/
structure IteratorRecord where
  /-- `[[Iterator]]`. -/
  iterator : Value
  /-- `[[NextMethod]]`. -/
  next : Value
deriving Repr, DecidableEq, Inhabited

/-- `Iterator.zip`'s `mode`: what a round does when an iterator runs
out. -/
inductive ZipMode where
  /-- End there. -/
  | shortest
  /-- Go on until all have, filling in from the padding. -/
  | longest
  /-- All must end in the same round. -/
  | strict
deriving Repr, DecidableEq, Inhabited

/-- An Iterator Helper's `[[GeneratorState]]` (27.1.2.1). The
specification writes each lazy helper as a generator body; there are no
generators here, so the four states a generator object can be in are
kept as data and each helper's body is a step function over
`HelperState`. -/
inductive HelperPhase where
  /-- Made, and `next` not yet called: `return` closes the underlying
  iterator without running anything. -/
  | suspendedStart
  /-- Stopped at a yield, having answered a value. -/
  | suspendedYield
  /-- Inside a `next` or `return` call: a second one, from a callback or
  from the underlying iterator, is a `TypeError`. -/
  | running
  /-- Finished, by running out, by `return`, or by a throw: every `next`
  answers a finished result and `return` does nothing. -/
  | completed
deriving Repr, DecidableEq, Inhabited

/-- What a lazy helper's closure captures in the specification, per
helper: the underlying Iterator Record and whatever the body's local
variables hold at a yield. A `remaining` of `none` is `+∞`. -/
inductive HelperState where
  /-- `map`: the mapper and the index of the next value. -/
  | map (underlying : IteratorRecord) (mapper : Value) (counter : Nat)
  /-- `filter`: the predicate and the index of the next value, kept or not. -/
  | filter (underlying : IteratorRecord) (predicate : Value) (counter : Nat)
  /-- `take`: how many values are still to be answered. -/
  | take (underlying : IteratorRecord) (remaining : Option Nat)
  /-- `drop`: how many values are still to be skipped. -/
  | drop (underlying : IteratorRecord) (remaining : Option Nat)
  /-- `flatMap`: the mapper, the index of the next outer value, and the
  inner iterator being drained, when one is open. -/
  | flatMap (underlying : IteratorRecord) (mapper : Value) (counter : Nat)
      (inner : Option IteratorRecord)
  /-- `Iterator.concat`: the iterables not yet opened, each as the
  `@@iterator` method read when `concat` was called and the object it
  was read from, and the inner iterator being drained, when one is open.
  It has no underlying iterator: what it holds is opened as it goes. -/
  | concat (remaining : List (Value × Value)) (inner : Option IteratorRecord)
  /-- `chunks`: the chunk size. The buffer is empty at every yield, so it
  is not here. `finished` is set by the short last chunk: the iterator
  had run out when that chunk was answered. -/
  | chunks (underlying : IteratorRecord) (size : Nat) (finished : Bool)
  /-- `windows`: the window size, whether a short window is answered for
  an iterator that never fills one, and the window last answered, which
  the next one slides from. `finished` is `chunks`'s. -/
  | windows (underlying : IteratorRecord) (size : Nat) (allowPartial : Bool)
      (buffer : List Value) (finished : Bool)
  /-- `Iterator.zip` and `zipKeyed`: the iterators, `none` where one ran
  out under `longest`; the padding, one value per iterator; and
  `zipKeyed`'s keys, `none` for `zip`, whose results are arrays. The
  keys are held as the values they are — a String or a Symbol — because
  a `Key` has no decidable equality for this type to derive its own
  from. The open iterators are the ones still here. -/
  | zip (iters : List (Option IteratorRecord)) (mode : ZipMode) (padding : List Value)
      (keys : Option (List Value))
deriving Repr, DecidableEq, Inhabited

/-- `[[ArrayLikeIterationKind]]` (23.1.5.1): which of the three things an
Array Iterator answers per step. -/
inductive IterKind where
  /-- `Array.prototype.keys`: the index. -/
  | keys
  /-- `Array.prototype.values`, which `Array.prototype[@@iterator]` *is*
  (23.1.3.40): the element. -/
  | values
  /-- `Array.prototype.entries`: a fresh two-element array. -/
  | entries
deriving Repr, DecidableEq, Inhabited

/-- How exotic an object is. `ordinary` is every object with no
internal behaviour of its own; `array` is the Array exotic object, and
its `length` lives here rather than among the properties for three
reasons: it is then never enumerated by `Object.keys`, never shadowed by
an ordinary write, and truncation is one field write rather than a scan
plus a property update. **`length`'s one variable attribute lives beside
its value** for that same reason: `[[Writable]]` is the only attribute a
`length` can change, `Object.defineProperty(xs, "length", …)` is the only
thing that changes it, and a second place for one property's state would
be a place to forget. `number` and `boolean` are the Number and Boolean
wrapper objects, carrying `[[NumberData]]` and `[[BooleanData]]` the same
way — a field, not a property, so `Object.keys(new Number(1))` is empty
and no write can forge one. `error` is `[[ErrorData]]`, which has no
other home and which `Object.prototype.toString` reads as `Error`;
`arguments` is the unmapped arguments object, ordinary in every respect
but the `[[ParameterMap]]` slot, which is what that same `toString`
reads to answer `[object Arguments]`, so the kind *is* that slot.
`hasOwn`, `ownKeys`, and `truncate` treat `arguments` as ordinary. A kind
with a `Float` in it still derives `DecidableEq`, because propositional
equality on `Float` is SameValue (`Js/Val.lean` says so), which is the
right test for a `[[NumberData]]`. `symbol` is the Symbol wrapper object
`Object(sym)` builds, carrying `[[SymbolData]]`. `string` is
`[[StringData]]`, and it is the **opposite** arrangement from the array's:
a String exotic object's index properties are synthesized from the slot,
because they are unbounded data an object should not copy, while its
`length` is a real own `constant` property, because StringCreate
(10.4.3.4) defines it once with DefinePropertyOrThrow and it can never
change — which is also what puts it first among the non-index keys.
`arrayIterator` is the Array Iterator's three slots (23.1.5.1) —
`[[IteratedArrayLike]]`, `[[ArrayLikeNextIndex]]`, and
`[[ArrayLikeIterationKind]]` — and `stringIterator` the String
Iterator's two (22.1.5.1), each with a `none` for the `undefined` the
specification writes into the first when the walk runs out; they are
fields for the same reason a `length` is. `iteratorWrap` is the
`[[Iterated]]` slot of the object `Iterator.from` wraps a foreign
iterator in (27.1.3.2.1.1): the record whose `next` and `return` the
wrapper forwards to. `iteratorHelper` is an Iterator Helper's
`[[GeneratorState]]` and the state its body is suspended in. -/
inductive ObjKind where
  | ordinary
  | array (length : Nat) (lengthWritable : Bool)
  | number (value : Float)
  | boolean (value : Bool)
  | string (value : JsString)
  | arguments
  | error
  | symbol (value : Symbol)
  | arrayIterator (iterated : Option Value) (kind : IterKind) (index : Nat)
  | stringIterator (iterated : Option Js.JsString) (index : Nat)
  | iteratorWrap (iterated : IteratorRecord)
  | iteratorHelper (phase : HelperPhase) (state : HelperState)
  /-- What a literal with no model evaluates to when it can still be
  named, stored, and passed without one: a regular expression. `kind` is
  the node kind it stood for. Reading or writing a property of it ends
  the run with `Completion.unsupported`, so the object is harmless until
  something asks it to be a regular expression. -/
  | opaque (kind : String)
  /-- A `Temporal` instance and the record it holds. -/
  | temporal (slot : TemporalSlot)
  /-- A BigInt object's `[[BigIntData]]`: what `Object(1n)` makes. -/
  | bigint (value : Int)
deriving Repr, DecidableEq, Inhabited

/-- An accessor property's two functions. Named `getter` and `setter`
rather than `get` and `set` because those two spellings are the state
monad's, and a field projection of either name would shadow one wherever
an `Obj` was open. Both are `Option`: a property may have only a getter,
only a setter, or — after a `get x` and a `set x` on one name — both. -/
structure Accessor where
  /-- `[[Get]]`. A read of a getter-less accessor property is
  `undefined`. -/
  getter : Option Value := none
  /-- `[[Set]]`. A write to a setter-less accessor property is a
  `TypeError` in strict mode. -/
  setter : Option Value := none
deriving Repr, DecidableEq, Inhabited

/-- A property's value half: 6.1.7.1's two descriptor kinds. A property
is one or the other and never both, which is why this is a sum rather
than four optional fields. -/
inductive PropSlot where
  /-- A data property: `[[Value]]` and `[[Writable]]`. -/
  | data (value : Value) (writable : Bool)
  /-- An accessor property: `[[Get]]` and `[[Set]]`. -/
  | accessor (a : Accessor)
deriving Repr, DecidableEq, Inhabited

/-- An own property: 6.1.7.1's attribute table, with the two attributes
every property has beside the ones its kind has. -/
structure Property where
  /-- The value half, and which kind of property this is. -/
  slot : PropSlot
  /-- `[[Enumerable]]`: whether `for`-`in` and `Object.keys` see it. -/
  enumerable : Bool
  /-- `[[Configurable]]`: whether it may be deleted or redefined. -/
  configurable : Bool
deriving Repr, DecidableEq, Inhabited

/-- A data property with every attribute set: CreateDataProperty's
result, and so what an object literal's member, an array's element, a
public class field, and an ordinary write all build. -/
@[reducible] def Property.ordinary (v : Value) : Property :=
  { slot := .data v true, enumerable := true, configurable := true }

/-- Writable and configurable but not enumerable: the attributes every
built-in method has, and the ones `constructor` on a prototype, `name`
and `message` on an `Error.prototype`, a class method, and the `message`
an `Error` constructor sets all carry. -/
@[reducible] def Property.method (v : Value) : Property :=
  { slot := .data v true, enumerable := false, configurable := true }

/-- Configurable and nothing else: a function's `length` and `name`, so
that `f.name = "x"` refuses in strict mode while
`Object.defineProperty(f, "name", …)` succeeds — which is exactly what
test262's `propertyHelper.js` verifies on every built-in. -/
@[reducible] def Property.attribute (v : Value) : Property :=
  { slot := .data v false, enumerable := false, configurable := true }

/-- No attribute at all: `Number.EPSILON`, `Math.PI`, a constructor's
`prototype`. -/
@[reducible] def Property.constant (v : Value) : Property :=
  { slot := .data v false, enumerable := false, configurable := false }

/-- Writable and nothing else: an ordinary function's own `prototype`
property (10.2.5 MakeConstructor), which a script may replace but not
delete or make enumerable. -/
@[reducible] def Property.functionPrototype (v : Value) : Property :=
  { slot := .data v true, enumerable := false, configurable := false }

/-- A data property's value; `none` for an accessor. -/
def Property.value? : Property → Option Value
  | { slot := .data v _, .. } => some v
  | { slot := .accessor _, .. } => none

/-- A data property's `[[Writable]]`; `none` for an accessor. -/
def Property.writable? : Property → Option Bool
  | { slot := .data _ w, .. } => some w
  | { slot := .accessor _, .. } => none

/-- An accessor property's two halves; `none` for a data property. -/
def Property.accessor? : Property → Option Accessor
  | { slot := .accessor a, .. } => some a
  | { slot := .data _ _, .. } => none

/-- Whether the property is an accessor property. -/
def Property.isAccessor (p : Property) : Bool :=
  match p.slot with
  | .accessor _ => true
  | .data _ _ => false

/-- An ordinary object: a prototype link, its own properties in
insertion order, whether it may grow, and — for a function — what
calling it does. -/
structure Obj where
  /-- `[[Prototype]]`. `none` is the null prototype. -/
  proto : Option Ref := none
  /-- Own properties, in insertion order, **data and accessor together**:
  a key names at most one property, which is what makes redefining a
  getter as a data property the specification's replacement rather than
  two properties of one name, and what lets `ownKeys` interleave the two
  kinds as OrdinaryOwnPropertyKeys requires. An array's elements are
  here, under their index keys; its `length` is not. -/
  properties : List (Key × Property) := []
  /-- `[[Call]]`. An object with one is a function. -/
  callable : Option Callable := none
  /-- The exotic-object classification. Defaulted, so an ordinary
  object's literal says nothing about it. -/
  kind : ObjKind := .ordinary
  /-- `[[Extensible]]`. A field rather than a property because
  `Object.preventExtensions` changes a *state*: no key names it, and
  nothing a script writes can forge one. -/
  extensible : Bool := true
  /-- `[[PrivateElements]]`. These are not properties: no key names them,
  `Object.keys` cannot see them, and a prototype walk never reaches them. -/
  privates : List (PrivateName × PrivateElement) := []
deriving Repr, Inhabited

/-- A variable binding. `mutable` is `false` for `const`, which is what
makes assignment to a `const` a runtime refusal rather than a silent
write. `value` is `none` between the cell's allocation and its
initializer — the temporal dead zone. -/
structure Cell where
  mutable : Bool
  value : Option Value := none
deriving Repr, Inhabited

/-- The host's clock as a run sees it: what `Temporal.Now` reads, and
the only thing in a run that is not the program's doing. It is one
reading for the whole run, so a run is a function of its program and
this, and time does not pass inside one. The default is the epoch in
`UTC`, which is what a proof and a test run under; the `tarski` binary
puts the host's time in. There is no time zone database, so the system
time zone is `UTC` or a fixed offset like any other. -/
structure Clock where
  /-- HostSystemUTCEpochNanoseconds. -/
  epochNs : Int := 0
  /-- SystemTimeZoneIdentifier, as the zone it names. -/
  timeZone : Js.Temporal.TimeZone := .utc
deriving Repr, DecidableEq, Inhabited

/-- The state of a run: variable bindings and objects, which the program
changes, and the host's clock, which it only reads. -/
structure Heap where
  cells : Array Cell := #[]
  objects : Array Obj := #[]
  clock : Clock := {}
deriving Repr, Inhabited

/-- An abrupt completion — the evaluator's error channel. Each of the
three jumps carries the completion record's `[[Value]]`: a `break` or a
`continue` carries the running completion value of the statement lists it
is crossing, which is what UpdateEmpty fills in the spec and what
`evalStmt`'s threaded accumulator computes here, so
`while (true) { 2; break; }` completes with `2`. A `label` of `none` is
the unlabelled form. -/
inductive Completion where
  | throw (value : Value)
  | «return» (value : Value)
  | «break» (label : Option String) (value : Option Value)
  | «continue» (label : Option String) (value : Option Value)
  /-- Not a completion of the specification's: the run reached an
  `Expr.unsupported`, and `kind` is what it stood for. No `catch` takes
  it and no loop or label owns it, so it leaves the script, and the
  binary reports the run as unsupported. -/
  | unsupported (kind : String)
deriving Repr, DecidableEq, Inhabited

/-- The heap with no realm in it: no intrinsics, no global bindings.
`Tarski/Realm.lean`'s `Heap.initial` is what a script actually starts
from; this is what that one is built on top of, and what a proof about
the object operations alone uses. -/
def Heap.empty : Heap := {}

/-- Allocate a binding, answering its reference and the grown heap. -/
def Heap.alloc (h : Heap) (c : Cell) : CellRef × Heap :=
  (h.cells.size, { h with cells := h.cells.push c })

/-- Read a binding. `none` is impossible for a reference the evaluator
handed out: every `CellRef` in an `Env` indexes a cell that was allocated
before it was named. -/
def Heap.read (h : Heap) (r : CellRef) : Option Cell :=
  h.cells[r]?

/-- Write a binding's value, leaving its mutability alone. Out-of-range
references leave the heap unchanged, by the same impossibility. -/
def Heap.write (h : Heap) (r : CellRef) (v : Value) : Heap :=
  match h.cells[r]? with
  | some c => { h with cells := h.cells.set! r { c with value := some v } }
  | none => h

/-- Allocate an object, answering its reference and the grown heap. -/
def Heap.allocObj (h : Heap) (o : Obj) : Ref × Heap :=
  (h.objects.size, { h with objects := h.objects.push o })

/-- Read an object. -/
def Heap.readObj (h : Heap) (r : Ref) : Option Obj :=
  h.objects[r]?

/-- Replace an object. Out-of-range references leave the heap unchanged,
as `Heap.write` does. -/
def Heap.writeObj (h : Heap) (r : Ref) (o : Obj) : Heap :=
  match h.objects[r]? with
  | some _ => { h with objects := h.objects.set! r o }
  | none => h

/-- `Object.is` on values: the library's `sameValue` on primitives —
which is what makes `Object.is(NaN, NaN)` true and `Object.is(0, -0)`
false — reference identity on objects, and `false` across the two. It
lives here rather than in `Eval` because `Obj.applyDescriptor` is a pure
function and 10.1.6.3 asks the question twice. -/
def sameValueValue : Value → Value → Bool
  | .prim a, .prim b => JsVal.sameValue a b
  | .obj r₁, .obj r₂ => r₁ == r₂
  | .sym a, .sym b => a.id == b.id
  | .prim _, .obj _ => false
  | .prim _, .sym _ => false
  | .obj _, .prim _ => false
  | .obj _, .sym _ => false
  | .sym _, .prim _ => false
  | .sym _, .obj _ => false

/-- Find a key in a property list. -/
def propGet : List (Key × Property) → Key → Option Property
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else propGet rest key

/-- Create or overwrite a key in a property list. An existing key keeps
its place in the insertion order; a new one goes last. -/
def propSet : List (Key × Property) → Key → Property → List (Key × Property)
  | [], key, v => [(key, v)]
  | (k, w) :: rest, key, v =>
    if k == key then (key, v) :: rest else (k, w) :: propSet rest key v

/-- Drop a key from a property list, keeping the rest in order. -/
def propDrop : List (Key × Property) → Key → List (Key × Property)
  | [], _ => []
  | (k, v) :: rest, key => if k == key then rest else (k, v) :: propDrop rest key

/-- An own property, attributes and all, or `none` if the object does
not have one under that key. An array's `length` is not here: it lives in
the kind, and `Eval.findProperty` synthesizes its descriptor. -/
def Obj.getOwnProperty (o : Obj) (key : Key) : Option Property :=
  propGet o.properties key

/-- An own *data* property's value, or `none` if the object has no own
property under that key or has an accessor there. Walking the prototype
chain is `Eval`'s business: it runs user code, so it cannot be a pure
function of the heap. -/
def Obj.getOwn (o : Obj) (key : Key) : Option Value :=
  match o.getOwnProperty key with
  | some p => p.value?
  | none => none

/-- An own accessor property, or `none` if the object has no own
property under that key or has a data property there. -/
def Obj.getOwnAccessor (o : Obj) (key : Key) : Option Accessor :=
  match o.getOwnProperty key with
  | some p => p.accessor?
  | none => none

/-- Define an own property with the attributes given. A *definition*,
not a write: an accessor of the same name is replaced rather than
called, which is what makes a class field ignore a prototype setter. An
existing key keeps its place in the insertion order. -/
def Obj.define (o : Obj) (key : Key) (p : Property) : Obj :=
  { o with properties := propSet o.properties key p }

/-- Define one half of an accessor property, merging into an accessor
already under that key so that a `get x` and a `set x` make one property
with two halves, and replacing a data property outright. An absent half
leaves whatever is there standing, which is
ValidateAndApplyPropertyDescriptor's own rule: a descriptor without a
`[[Set]]` field does not erase one. -/
def Obj.defineAccessorHalf (o : Obj) (key : Key) (getter setter : Option Value)
    (enumerable configurable : Bool) : Obj :=
  let a : Accessor :=
    match o.getOwnAccessor key with
    | some old =>
      { getter := match getter with | some _ => getter | none => old.getter,
        setter := match setter with | some _ => setter | none => old.setter }
    | none => { getter, setter }
  o.define key { slot := .accessor a, enumerable, configurable }

/-- OrdinarySet's write half: an existing *data* property keeps its
attributes and takes the value, and a key that is not there becomes an
ordinary data property. The writability and extensibility checks are
`Eval.setProp`'s, which has the `TypeError`s to throw. -/
def Obj.setOwn (o : Obj) (key : Key) (v : Value) : Obj :=
  match o.getOwnProperty key with
  | some p => o.define key { p with slot := .data v (p.writable?.getD true) }
  | none => o.define key (Property.ordinary v)

/-- `[[Delete]]`'s write half: drop the key. The configurability check is
`Eval.deleteProp`'s. -/
def Obj.remove (o : Obj) (key : Key) : Obj :=
  { o with properties := propDrop o.properties key }

/-- Find a private element. -/
def privateGet : List (PrivateName × PrivateElement) → PrivateName → Option PrivateElement
  | [], _ => none
  | (k, v) :: rest, key => if k == key then some v else privateGet rest key

/-- Overwrite a private element that is already there. -/
def privateSet : List (PrivateName × PrivateElement) → PrivateName → PrivateElement
    → List (PrivateName × PrivateElement)
  | [], _, _ => []
  | (k, w) :: rest, key, v =>
    if k == key then (key, v) :: rest else (k, w) :: privateSet rest key v

/-- A private element, or `none` when the object's class did not declare
it — which is the whole of the brand check. -/
def Obj.getPrivate (o : Obj) (k : PrivateName) : Option PrivateElement :=
  privateGet o.privates k

/-- Write a private element that is already there. Only a field's value
ever changes after it is added. -/
def Obj.setPrivate (o : Obj) (k : PrivateName) (v : PrivateElement) : Obj :=
  { o with privates := privateSet o.privates k v }

/-- PrivateFieldAdd's and PrivateMethodOrAccessorAdd's half that cannot
fail: append the element. The already-present check is `Eval`'s, which
has the `TypeError` to throw. -/
def Obj.addPrivate (o : Obj) (k : PrivateName) (v : PrivateElement) : Obj :=
  { o with privates := o.privates ++ [(k, v)] }

/-- Resolve a name in a scope chain: the innermost binding wins. -/
def Env.lookup : Env → String → Option CellRef
  | [], _ => none
  | (n, r) :: rest, name => if n == name then some r else Env.lookup rest name

/-- A `Nat` as a Number. This is the one widening the evaluator performs
itself, and it is exact below 2^53: `Nat.toFloat` is `Float.ofNat`, a
definition with no `extern`, so the kernel reduces it.
`scripts/check-boundary.sh`'s header names this spelling; the conversions
in the other direction go through the library's ToIntegerOrInfinity. -/
@[reducible] def natToFloat (n : Nat) : Float := n.toFloat

/-- A length or an index as a JS value. -/
def Value.ofNat (n : Nat) : Value := .prim (.num (natToFloat n))

/-- An integer as the Number nearest it. Zero is `+0`: the integers have
one zero. -/
def floatOfInt (n : Int) : Float :=
  if n < 0 then -(natToFloat n.natAbs) else natToFloat n.toNat

/-- `Value.ofNat` with a sign: how a `Temporal` field or a duration's
count becomes a value. -/
def Value.ofInt (n : Int) : Value := .prim (.num (floatOfInt n))

/-- The Number nearest the rational `num / den` (`den` positive),
correctly rounded: how `Temporal.Duration.prototype.total` answers a
quotient too fine for either operand's own conversion. The quotient is
taken to 55 significant bits with a sticky bit below them, so the one
rounding `natToFloat` performs is the rounding of the exact value, and
the scaling back is by a power of two, which is exact. -/
def floatOfRat (num den : Int) : Float :=
  let n := num.natAbs
  let d := den.natAbs
  if n == 0 || d == 0 then 0.0
  else
    -- Scale so the integer quotient has 55 or 56 bits.
    let want := 55 + d.log2
    let up := if n.log2 < want then want - n.log2 else 0
    let down := if n.log2 > want + 1 then n.log2 - want - 1 else 0
    let scaledN := n * 2 ^ up
    let scaledD := d * 2 ^ down
    let q := scaledN / scaledD
    let q := if scaledN % scaledD != 0 then q ||| 1 else q
    let x := natToFloat q * natToFloat (2 ^ down) / natToFloat (2 ^ up)
    if (num < 0) != (den < 0) then -x else x

/-- Fold a run of decimal digits onto an accumulator, refusing anything
that is not one. Core's `String.toNat?` accepts digit separators
(`"1_0".toNat? = some 10`), which is not what an array index is, so the
parse is written out here. -/
def digitsToNat : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if c.isDigit then digitsToNat rest (acc * 10 + (c.toNat - '0'.toNat)) else none

/-- A property key read as an array index: CanonicalNumericIndexString
restricted to the indices an array may hold. Non-empty, digits only, no
leading zero unless the string is `"0"`, and below 2^32 - 1, so that
`xs["01"]` and `xs["1.0"]` are ordinary string keys that do not grow a
`length`. -/
def arrayIndex? (key : String) : Option Nat :=
  match key.toList with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | cs =>
    match digitsToNat cs 0 with
    | some n => if n < 4294967295 then some n else none
    | none => none

/-- A *key* read as an array index: a symbol is never one. -/
def Key.arrayIndex? : Key → Option Nat
  | .str s => _root_.Tarski.arrayIndex? s
  | .sym _ => none

/-- Whether an object is an Array exotic object. -/
def Obj.isArray (o : Obj) : Bool :=
  match o.kind with
  | .array _ _ => true
  | _ => false

/-- Whether an object is a String exotic object. -/
def Obj.isString (o : Obj) : Bool :=
  match o.kind with
  | .string _ => true
  | _ => false

/-- `[[StringData]]`, or `none` for anything that is not a String
exotic object. -/
def Obj.stringData? (o : Obj) : Option JsString :=
  match o.kind with
  | .string s => some s
  | _ => none

/-- A String exotic object's own index property (10.4.3.5): the one-unit
string at the index, enumerable, neither writable nor configurable. The
`none` arm is unreachable — every caller has already checked the index
against the length — and answers `undefined` rather than inventing a
`get!`. -/
def Obj.stringIndexProperty (s : JsString) (i : Nat) : Property :=
  { slot := .data (.prim (.str ((s.unitAt? i).getD (JsString.ofString "")))) false,
    enumerable := true, configurable := false }

/-- An array's live `length` and its `[[Writable]]`, or `none` for
anything that is not an Array exotic object. -/
def Obj.arrayLength? (o : Obj) : Option (Nat × Bool) :=
  match o.kind with
  | .array n w => some (n, w)
  | _ => none

/-- `[[GetOwnProperty]]` (10.1.5.1, plus 10.4.2.1 and 10.4.3.5 for the
two exotic cases): the own property under a key, **with an array's
`length` and a String object's indices synthesized** — each an own
property that does not live in the property list. A String object's
`length` is not synthesized: it is a real `constant` property, because
StringCreate defines it once and it can never change.

This is the one `[[GetOwnProperty]]`: `getFrom`, `findProperty`,
`deleteProp`, and `applyDescriptor` all read it, so the array's `length`
and the string's indices are answered in one place. -/
def Obj.ownProperty (o : Obj) (key : Key) : Option Property :=
  match o.kind with
  | .array n w =>
    if key == Key.str "length" then
      some { slot := .data (Value.ofNat n) w, enumerable := false, configurable := false }
    else o.getOwnProperty key
  | .string s =>
    match key.arrayIndex? with
    | some i => if i < s.length then some (Obj.stringIndexProperty s i) else o.getOwnProperty key
    | none => o.getOwnProperty key
  | _ => o.getOwnProperty key

/-- `[[GetOwnProperty]]` reduced to a yes or no, which is all
`Object.prototype.hasOwnProperty` and `Object.hasOwn` ask. -/
def Obj.hasOwn (o : Obj) (key : Key) : Bool :=
  (o.ownProperty key).isSome

/-- SetIntegrityLevel (7.3.15) as a pure function: the object stops being
extensible and every own property stops being configurable, and under
`frozen` every own *data* property stops being writable too — an array's
`length` among them, which is why the kind's bit is set here. -/
def Obj.setIntegrity (o : Obj) (frozen : Bool) : Obj :=
  { o with
    extensible := false,
    kind := match o.kind with
      | .array n w => .array n (if frozen then false else w)
      | k => k,
    properties := o.properties.map (fun p =>
      (p.1,
        { p.2 with
          configurable := false,
          slot := match p.2.slot with
            | .data v w => .data v (if frozen then false else w)
            | a => a })) }

/-- TestIntegrityLevel (7.3.16), the question `Object.isFrozen` and
`Object.isSealed` ask. -/
def Obj.testIntegrity (o : Obj) (frozen : Bool) : Bool :=
  !o.extensible
    && (match o.kind with
        | .array _ w => !(frozen && w)
        | _ => true)
    && o.properties.all (fun p =>
        !p.2.configurable
          && (!frozen ||
              match p.2.slot with
              | .data _ w => !w
              | .accessor _ => true))

/-- `Obj.truncate`'s loop: the doomed index keys from the top down, each
dropped while it is configurable. The first non-configurable one stops
the scan and fixes the length at one past it, which is 10.4.2.4 steps
12–14 exactly. -/
def truncateDrop (props : List (Key × Property)) (reached : Nat) :
    List (Nat × Key) → List (Key × Property) × Nat
  | [] => (props, reached)
  | (i, k) :: rest =>
    match propGet props k with
    | some p =>
      if p.configurable then truncateDrop (propDrop props k) reached rest
      else (props, i + 1)
    | none => truncateDrop props reached rest

/-- ArraySetLength's shortening half (10.4.2.4 steps 12–14): drop every
element at an index at or past the new length, **from the top down and
stopping at the first non-configurable one**, and answer the length the
scan actually reached. Growing is the same operation with nothing to
drop. `length`'s own `[[Writable]]` is not touched here: the caller
decides whether the write was allowed at all. -/
def Obj.truncate (o : Obj) (n : Nat) : Obj × Nat :=
  let w := match o.kind with
    | .array _ lw => lw
    | _ => true
  let doomed :=
    (o.properties.filterMap (fun p =>
      match Key.arrayIndex? p.1 with
      | some i => if n ≤ i then some (i, p.1) else none
      | none => none)).mergeSort (fun a b => decide (b.1 ≤ a.1))
  let (props, reached) := truncateDrop o.properties n doomed
  ({ o with kind := .array reached w, properties := props }, reached)

/-- OrdinaryOwnPropertyKeys (10.1.11.1) in full: the index keys in
ascending numeric order, then every other string key in insertion order,
then **the symbol keys in insertion order** — data and accessor
properties interleaved, because they are one list. An array's `length`
joins after the index keys and before the rest: it is an own property,
so `Object.getOwnPropertyNames([1])` is `["0", "length"]`, even though it
does not live in the property list. A String object's index keys come
first for the same reason and can never collide with the property list's,
an index below the length being unwritable. -/
def Obj.ownKeys (o : Obj) : List Key :=
  let keys := o.properties.map (·.1)
  let synthesized : List Key := match o.kind with
    | .string s => (List.range s.length).map (fun i => Key.str (Nat.repr i))
    | _ => []
  let indexed := keys.filterMap (fun k => k.arrayIndex?.map (fun i => (i, k)))
  synthesized ++ (indexed.mergeSort (fun a b => decide (a.1 ≤ b.1))).map (·.2)
    ++ (if o.isArray then [Key.str "length"] else [])
    ++ keys.filter (fun k => k.arrayIndex?.isNone && k.str?.isSome)
    ++ keys.filter (fun k => k.sym?.isSome)

/-- The own *string* keys, in `ownKeys` order: what
`Object.getOwnPropertyNames` answers. -/
def Obj.stringKeys (o : Obj) : List String :=
  o.ownKeys.filterMap Key.str?

/-- The own *symbol* keys, in `ownKeys` order: what
`Object.getOwnPropertySymbols` answers. -/
def Obj.symbolKeys (o : Obj) : List Symbol :=
  o.ownKeys.filterMap Key.sym?

/-- The own keys `Object.keys` and `for`-`in` see: the string keys
filtered by `[[Enumerable]]` — through `ownProperty`, so a String
object's synthesized indices are seen. EnumerableOwnProperties and
EnumerateObjectProperties are string-only by specification, so a
symbol-keyed property is never here however enumerable it is. An array's
`length` is non-enumerable, so it never appears either. -/
def Obj.enumerableKeys (o : Obj) : List String :=
  o.stringKeys.filter (fun k =>
    match o.ownProperty (.str k) with
    | some p => p.enumerable
    | none => false)

/-- A list of values as index-keyed ordinary data properties, numbered
from `start`. -/
def indexProps (start : Nat) : List Value → List (Key × Property)
  | [] => []
  | v :: rest => (.str (Nat.repr start), Property.ordinary v) :: indexProps (start + 1) rest

/-- ArrayCreate's object: the elements under their index keys, the
length — writable, as ArrayCreate leaves it — in the kind, and the given
prototype. -/
def Obj.array (proto : Option Ref) (elements : List Value) : Obj :=
  { kind := .array elements.length true, proto, properties := indexProps 0 elements }

/-- StringCreate (10.4.3.4): the String exotic object around a string.
Its `length` is a real own property — non-writable, non-enumerable,
non-configurable — defined once, which is what puts it after the indices
and before everything else in `ownKeys`; the indices themselves are
synthesized from the slot. `@[reducible]`, so `String.prototype` keeps
`Heap.initial` a literal to `simp`. -/
@[reducible] def Obj.stringWrapper (proto : Option Ref) (s : JsString) : Obj :=
  { proto, kind := .string s,
    properties := [("length", Property.constant (Value.ofNat s.length))] }

/-- A *partial* Property Descriptor (6.2.6): every field may be absent,
and absence is not the same as `undefined`. `{ get: undefined }` is an
accessor descriptor whose `[[Get]]` is `undefined`, while `{}` has no
`[[Get]]` at all, so an absent field is `none` and a present one is
`some` of whatever was there. -/
structure Descriptor where
  /-- `[[Value]]`. -/
  value : Option Value := none
  /-- `[[Get]]`. -/
  getter : Option Value := none
  /-- `[[Set]]`. -/
  setter : Option Value := none
  /-- `[[Writable]]`. -/
  writable : Option Bool := none
  /-- `[[Enumerable]]`. -/
  enumerable : Option Bool := none
  /-- `[[Configurable]]`. -/
  configurable : Option Bool := none
deriving Repr, DecidableEq, Inhabited

/-- A descriptor's accessor half as an `Accessor` stores it: a `[[Get]]`
or `[[Set]]` of `undefined` is stored as **absent**, because the two are
the same property — a read of either answers `undefined` rather than
calling one, and a write to either refuses. The *descriptor* still
distinguishes them, which is what makes `{ get: undefined }` an accessor
descriptor and `{}` a generic one. -/
def accessorHalf : Option Value → Option Value
  | some (.prim .undef) => none
  | h => h

/-- IsAccessorDescriptor (6.2.6.1). -/
def Descriptor.isAccessor (d : Descriptor) : Bool :=
  d.getter.isSome || d.setter.isSome

/-- IsDataDescriptor (6.2.6.2). -/
def Descriptor.isData (d : Descriptor) : Bool :=
  d.value.isSome || d.writable.isSome

/-- IsGenericDescriptor (6.2.6.3): neither of the other two. -/
def Descriptor.isGeneric (d : Descriptor) : Bool :=
  !d.isAccessor && !d.isData

/-- Whether the descriptor mentions nothing at all, which 10.1.6.3 step 3
accepts outright. -/
def Descriptor.isEmpty (d : Descriptor) : Bool :=
  d.value.isNone && d.getter.isNone && d.setter.isNone &&
    d.writable.isNone && d.enumerable.isNone && d.configurable.isNone

/-- FromPropertyDescriptor's other direction: a property read as the
fully populated descriptor 6.2.6 says it is. -/
def Property.toDescriptor (p : Property) : Descriptor :=
  match p.slot with
  | .data v w =>
    { value := some v, writable := some w,
      enumerable := some p.enumerable, configurable := some p.configurable }
  | .accessor a =>
    { getter := some (a.getter.getD (.prim .undef)),
      setter := some (a.setter.getD (.prim .undef)),
      enumerable := some p.enumerable, configurable := some p.configurable }

/-- Whether a descriptor field that is present differs from the value
already there, under SameValue — 10.1.6.3's repeated test. -/
def descriptorKeeps (field : Option Value) (current : Option Value) : Bool :=
  match field with
  | none => true
  | some v => sameValueValue v (current.getD (.prim .undef))

/-- 10.1.6.3 steps 5–7 as a **predicate** on the property already there:
whether a redefinition is allowed at all. A non-configurable property
will not become configurable, will not flip its enumerability, will not
change kind, will not take a different value while non-writable, will not
become writable, and will not exchange either accessor half.

It is lifted out of `applyDescriptor` because a String exotic object's
index property is not in the property list and so has to be validated
against without being replaced: 10.4.3.5's `[[DefineOwnProperty]]` is
exactly "accept an identical redefinition, refuse anything else". -/
def Property.accepts (cur : Property) (d : Descriptor) : Bool :=
  !(!cur.configurable &&
    (d.configurable == some true ||
      (d.enumerable.isSome && d.enumerable != some cur.enumerable) ||
      (!d.isGeneric && d.isAccessor != cur.isAccessor) ||
      (match cur.slot with
       | .accessor a =>
         !(descriptorKeeps d.getter a.getter && descriptorKeeps d.setter a.setter)
       | .data v w =>
         !w && (d.writable == some true || !descriptorKeeps d.value (some v)))))

/-- `applyDescriptor` for everything that is not a String object's own
index: OrdinaryDefineOwnProperty over the property list. -/
def Obj.applyOrdinaryDescriptor (o : Obj) (key : Key) (d : Descriptor) : Option Obj :=
  match o.getOwnProperty key with
  | none =>
    if !o.extensible then none
    else
      let p : Property :=
        if d.isAccessor then
          { slot := .accessor
              { getter := accessorHalf d.getter, setter := accessorHalf d.setter },
            enumerable := d.enumerable.getD false,
            configurable := d.configurable.getD false }
        else
          { slot := .data (d.value.getD (.prim .undef)) (d.writable.getD false),
            enumerable := d.enumerable.getD false,
            configurable := d.configurable.getD false }
      some (o.define key p)
  | some cur =>
    if d.isEmpty then some o
    else
      if !cur.accepts d then none
      else
        let enumerable := d.enumerable.getD cur.enumerable
        let configurable := d.configurable.getD cur.configurable
        let slot : PropSlot :=
          match cur.slot, d.isAccessor, d.isData with
          -- A data property redefined as an accessor, and the mirror:
          -- the attributes the descriptor does not name come from the old
          -- property, but the value half starts fresh.
          | .data _ _, true, _ =>
            .accessor { getter := accessorHalf d.getter, setter := accessorHalf d.setter }
          | .accessor _, _, true => .data (d.value.getD (.prim .undef)) (d.writable.getD false)
          | .data v w, _, _ => .data (d.value.getD v) (d.writable.getD w)
          | .accessor a, _, _ =>
            .accessor
              { getter := match d.getter with | some g => accessorHalf (some g) | none => a.getter,
                setter := match d.setter with | some s => accessorHalf (some s) | none => a.setter }
        some (o.define key { slot, enumerable, configurable })

/-- ValidateAndApplyPropertyDescriptor (10.1.6.3) as a **pure function**
on an object: `none` is the specification's `false` — the change is
refused — and `some o` is the object with the property replaced or
appended.

The refusals are the table's: a non-configurable property will not
become configurable, will not flip its enumerability, will not change
kind, will not take a different value while non-writable, will not
become writable, and will not exchange either accessor half; and a key
that is not there cannot be added to a non-extensible object. An absent
field defaults to `false` or `undefined` on a new key and leaves the
existing attribute standing on an old one.

The throw belongs to the one caller that has a `TypeError` to raise, so
the whole table is `#guard`-testable without a heap
(`Test/Tarski/DescriptorTest.lean`). -/
def Obj.applyDescriptor (o : Obj) (key : Key) (d : Descriptor) : Option Obj :=
  match o.kind, key.arrayIndex? with
  -- 10.4.3.5: a String exotic object's index property is synthesized
  -- from `[[StringData]]`, so there is nothing to replace. An identical
  -- redefinition is the specification's no-op and anything else is
  -- refused.
  | .string s, some i =>
    if i < s.length then
      (if (Obj.stringIndexProperty s i).accepts d then some o else none)
    else o.applyOrdinaryDescriptor key d
  | _, _ => o.applyOrdinaryDescriptor key d

end Tarski

import Js.Number.Constants
import Tarski.Value

/-! The realm: the intrinsics a script starts with, at fixed heap
references.

`Heap.initial` is a literal. Every intrinsic's reference is a constant
this file names, so `throwJsError` can allocate an error with the right
prototype without reading the heap to find one, a proof carries the realm
as data `simp` can compute with, and `Test/Tarski/RealmTest.lean` can pin
the literal against the constants so the two cannot drift apart.

| Reference | Intrinsic                                                |
| --------- | -------------------------------------------------------- |
| 0–6       | the seven `Error` prototypes, in `ErrorKind.all`'s order |
| 7–13      | the seven `Error` constructors, in the same order        |
| 14        | `Error.prototype.toString`                               |
| 15        | `Object.prototype`                                       |
| 16        | `Object`                                                 |
| 17–19     | `Object.prototype.hasOwnProperty`, `Object.is`, `Object.keys` |
| 20        | `Array.prototype`                                        |
| 21        | `Array`                                                  |
| 22–24     | `Array.prototype.push`, `Array.prototype.join`, `Array.isArray` |
| 25        | `String`                                                 |
| 26        | `%PrintLog%`, the array `print` appends to                |
| 27        | `print`                                                  |
| 28        | `$262`                                                   |
| 29        | `Number.prototype`, itself a Number object of value `+0` |
| 30        | `Number`                                                 |
| 31–32     | `Number.prototype.toString`, `Number.prototype.valueOf`  |
| 33–36     | `Number.isFinite`, `isInteger`, `isNaN`, `isSafeInteger` |
| 37        | `Boolean.prototype`, itself a Boolean object of value `false` |
| 38        | `Boolean`                                                |
| 39–40     | `Boolean.prototype.toString`, `Boolean.prototype.valueOf` |
| 41        | `Math`                                                   |
| 42–49     | `Math.abs`, `ceil`, `floor`, `fround`, `round`, `sign`, `sqrt`, `trunc` |
| 50–52     | `Math.max`, `Math.min`, `Math.pow`                       |
| 53–54     | `parseFloat`, `parseInt`                                  |
| 55–58     | `Number.prototype.toFixed`, `toExponential`, `toPrecision`, `toLocaleString` |
| 59        | `%ThrowTypeError%`                                       |
| 60        | `console`                                                 |
| 61        | `console.log`                                             |
| 62        | `Function.prototype`, itself callable and answering `undefined` |
| 63        | `Function`                                               |
| 64–67     | `Function.prototype.call`, `apply`, `bind`, `toString`    |
| 68–72     | `Object.prototype.toString`, `valueOf`, `toLocaleString`, `isPrototypeOf`, `propertyIsEnumerable` |
| 73–90     | `Object.assign`, `create`, `defineProperties`, `defineProperty`, `entries`, `freeze`, `getOwnPropertyDescriptor`, `getOwnPropertyDescriptors`, `getOwnPropertyNames`, `getPrototypeOf`, `hasOwn`, `isExtensible`, `isFrozen`, `isSealed`, `preventExtensions`, `seal`, `setPrototypeOf`, `values` |
| 91        | `%TemplateMap%`, the realm's `[[TemplateMap]]`            |
| 92        | `Symbol.prototype`                                       |
| 93        | `Symbol`                                                 |
| 94–95     | `Symbol.for`, `Symbol.keyFor`                            |
| 96–99     | `Symbol.prototype.toString`, `valueOf`, `get description`, `[@@toPrimitive]` |
| 100       | `%SymbolRegistry%`, the registry `Symbol.for` writes      |
| 101       | `JSON`                                                   |
| 102–103   | `JSON.parse`, `JSON.stringify`                           |
| 104–105   | `AggregateError.prototype`, `AggregateError`             |
| 106       | `Function.prototype[@@hasInstance]`                       |
| 107       | `Object.getOwnPropertySymbols`                            |
| 108       | `Error.isError`                                          |
| 109       | `String.prototype`, itself a String object of `""`        |
| 110–112   | `String.fromCharCode`, `String.fromCodePoint`, `String.raw` |
| 113–143   | `String.prototype.at`, `charAt`, `charCodeAt`, `codePointAt`, `concat`, `endsWith`, `includes`, `indexOf`, `isWellFormed`, `lastIndexOf`, `localeCompare`, `normalize`, `padEnd`, `padStart`, `repeat`, `replace`, `replaceAll`, `slice`, `split`, `startsWith`, `substring`, `toLocaleLowerCase`, `toLocaleUpperCase`, `toLowerCase`, `toString`, `toUpperCase`, `toWellFormed`, `trim`, `trimEnd`, `trimStart`, `valueOf` |
| 144–145   | `%IteratorPrototype%`, `%IteratorPrototype%[@@iterator]` |
| 146–147   | `%ArrayIteratorPrototype%`, its `next`                    |
| 148–150   | `Array.prototype.keys`, `values`, `entries`               |
| 151–152   | `Object.fromEntries`, `Object.groupBy`                    |
| 153–154   | `%StringIteratorPrototype%`, its `next`                   |
| 155       | `String.prototype[@@iterator]`                            |
| 156–157   | `Array.from`, `Array.of`                                  |
| 158–184   | `Array.prototype.at`, `concat`, `copyWithin`, `every`, `fill`, `filter`, `find`, `findIndex`, `flat`, `flatMap`, `forEach`, `includes`, `indexOf`, `lastIndexOf`, `map`, `pop`, `reduce`, `reduceRight`, `reverse`, `shift`, `slice`, `some`, `sort`, `splice`, `toLocaleString`, `toString`, `unshift` |
| 185       | `get Array[@@species]`                                    |
| 186–187   | `isNaN`, `isFinite`, the global predicates                |
| 188–193   | `Array.prototype.findLast`, `findLastIndex`, `toReversed`, `toSorted`, `toSpliced`, `with` — ES2023's six, after everything that came before |
| 194–195   | `Math.clz32`, `Math.imul`                                 |
| 196–197   | `get` and `set %IteratorPrototype%[@@toStringTag]`        |
| 198–199   | `Iterator`, `Iterator.from`                               |
| 200–201   | `get` and `set Iterator.prototype.constructor`            |
| 202–204   | `%WrapForValidIteratorPrototype%`, its `next` and `return` |
| 205–210   | `Iterator.prototype.toArray`, `forEach`, `some`, `every`, `find`, `reduce` |
| 211–213   | `%IteratorHelperPrototype%`, its `next` and `return`       |
| 214–218   | `Iterator.prototype.map`, `filter`, `take`, `drop`, `flatMap` |
| 219       | `Iterator.concat`                                         |
| 220–221   | `Iterator.prototype.includes`, `join`, two proposals       |
| 222–223   | `Iterator.prototype.chunks`, `windows`, two more           |
| 224–225   | `Iterator.zip`, `Iterator.zipKeyed`                        |
| 226       | `Iterator.prototype[@@dispose]`                           |
| 227       | `Temporal`, the namespace object                          |
| 228–229   | `Temporal.PlainTime`, its prototype                       |
| 230–248   | `Temporal.PlainTime`'s members, in `PlainTimeFn.all`'s order |
| 249–250   | `Temporal.Duration`, its prototype                        |
| 251–275   | `Temporal.Duration`'s members, in `DurationFn.all`'s order |
| 276–277   | `Temporal.PlainDate`, its prototype                       |
| 278–310   | `Temporal.PlainDate`'s members, in `PlainDateFn.all`'s order |
| 311–352   | `Temporal.PlainDateTime`, its prototype, its members     |
| 353–377   | `Temporal.PlainYearMonth`, its prototype, its members    |
| 378–390   | `Temporal.PlainMonthDay`, its prototype, its members     |
| 391–397   | `BigInt`, its prototype, `asIntN`, `asUintN`, and the prototype's `toString`, `valueOf`, `toLocaleString` |
| 398–416   | `Temporal.Instant`, its prototype, its members            |
| 417–468   | `Temporal.ZonedDateTime`, its prototype, its members      |
| 469–475   | `Temporal.Now`, a namespace object, and its members       |

Four hundred and seventy-six objects, then, and forty-three cells. The
first twenty-four global bindings are cells 0–23: the seven `Error`
constructors, then `Object`, `Array`, `String`, `print`, `$262`,
`Number`, `Boolean`, `Math`, `NaN`, `Infinity`, `parseFloat`,
`parseInt`, `console`, `Function`, `Symbol`, `JSON`, and
`AggregateError`. Cells 24–36 are bound to no name at all: they are the
thirteen **well-known symbols' identities**, allocated so that
`Symbol.iterator` is one fixed symbol per realm and so that a symbol's
identity is a cell here exactly as a `Symbol()` call's is. They are
immutable and empty and are never read. Cells 37–38 are the global
`isNaN` and `isFinite`, after the symbols because cells, like
references, are only ever appended, and cell 39 is `Iterator` for the
same reason. Cell 40 is a fourteenth symbol identity, `Symbol.dispose`'s,
apart from the other thirteen because it came after them. Cell 41 is
`Temporal` and cell 42 `BigInt`.

`Temporal` is a namespace object like `Math`: ordinary, not callable,
tagged `"Temporal"`. Each class under it is a constructor, a prototype
with no slot of its own, and one function object per static, accessor,
and method. `Temporal.Instant` and `Temporal.ZonedDateTime` are appended
after `BigInt`, which their `epochNanoseconds` is, and `Temporal.Now` is
a namespace object under the namespace object (#176). Intl is outside
the model, so the one calendar is `iso8601` and a time zone is `UTC` or
a fixed offset.

`Symbol` is the third primitive (`Tarski/Value.lean`), and the thirteen
well-known symbols are *values* here: `@@toPrimitive`, `@@toStringTag`,
`@@hasInstance`, and `@@iterator` have their semantics in the evaluator,
and the other nine wait for the protocols that read them. `@@species`
and `@@isConcatSpreadable` are two of the nine no longer waiting:
`ArraySpeciesCreate` and `concat` read them (lakatos-ts/lakatos#390).

`%IteratorPrototype%` is `Iterator.prototype`: the global `Iterator`
(#150) names it, at a reference appended long after the prototype's own.
`Iterator` is **abstract** — a call refuses, and so does a `new` whose
NewTarget is `Iterator` itself — so the only instances are a subclass's.
`%ArrayIteratorPrototype%`, `%WrapForValidIteratorPrototype%`, and
`%IteratorHelperPrototype%` are **unbound intrinsics**: nothing in source
names any of them, and they are reached only through an iterator
(`[].values()`, an `Iterator.from` wrapper, a lazy helper's result) and
`Object.getPrototypeOf`. `%IteratorPrototype%`'s
`@@iterator` answers its own receiver, which is what makes every
iterator that inherits from it iterable, and its `@@toStringTag` is an
**accessor** — a getter answering `"Iterator"` and a setter that is
SetterThatIgnoresPrototypeProperties — where every other tag in the
realm is a data property (#67); `%ArrayIteratorPrototype%`'s
`@@toStringTag` is `"Array Iterator"`, which is where
`[object Array Iterator]` comes from, there being no `builtinTag` row
for it. Its `constructor` is an accessor of the same shape, answering `Iterator`.
`Array.prototype[@@iterator]` *is* `Array.prototype.values`
(23.1.3.40) — one object, not two — and an `arguments` object's
`@@iterator` is that same object (10.4.4.6 step 8). `%SymbolRegistry%` is an intrinsic with no binding,
like `%PrintLog%`: `Symbol.for`'s string keys to its symbols, which is
what makes `Symbol.for("q") === Symbol.for("q")`.

`JSON` is an ordinary object with no `[[Call]]`, so `JSON()` is `not a
function`; its grammar and its serializer are `Tarski/Json.lean` and
`Tarski/Eval.lean`'s `callJsonNative`. `AggregateError` is a native of
its own rather than an eighth `ErrorKind`: `ErrorKind` is the set the
evaluator itself throws, and its order fixes references 0–13 and cells
0–6.

`parseFloat` and `parseInt` are **one function object each**, bound
globally and read as `Number.parseFloat` and `Number.parseInt`, so
`Number.parseInt === parseInt` is true, as the specification requires.
The global `isNaN` and `isFinite` are **not** `Number.isNaN` and
`Number.isFinite`: the globals coerce through ToNumber (19.2.3, 19.2.2)
where the `Number.` predicates answer `false` for a non-Number, so they
are two objects each and `Number.isNaN === isNaN` is false.

`Number`, `Boolean`, and `Math` are writable cells like every other
global function binding. `NaN` and `Infinity` are **not**: they are the
specification's non-writable value properties of the global object, so
their cells hold `Js.Number.NaN` and `Js.Number.POSITIVE_INFINITY` with
`mutable := false`, which is what makes `NaN = 1` the same strict-mode
`TypeError` an assignment to a `const` is. A local declaration may still
shadow either name, as it may shadow `Object`.

Every numeric constant on `Number` and on `Math` is the library's own
definition under its source spelling — `Js.Number.EPSILON`,
`Js.Math.PI` — so the realm names the same doubles a `Theorem` does
rather than a second copy of them. `Number.prototype` and
`Boolean.prototype` are themselves wrapper objects, of `+0` and `false`,
as the specification has them: it costs one field each and test262
observes it (`Number.prototype.valueOf()` is `0`). `Math` has no
`[[Call]]` and no `[[Construct]]`, so `Math()` is `not a function`, and
its `@@toStringTag` is `"Math"`. `String.prototype` is itself a String
exotic object of the empty string, as 22.1.3 has it, so
`Object.prototype.toString.call(String.prototype)` is `[object String]`;
every one of its methods is generic — RequireObjectCoercible then
ToString — but `toString` and `valueOf`, which want a String primitive or
a String object.

`print` and `$262` are the two host-defined bindings test262 requires of
an implementation. `print` has no IO to do: it appends ToString of its
argument to `%PrintLog%`, an ordinary intrinsic array, and
`Tarski/Main.lean` writes that log out when the run is over. `$262`'s
hooks — `evalScript`, `createRealm`, `detachArrayBuffer`, `gc`, `agent`,
`global`, `AbstractModuleSource` — are refused by the decoder (see
`Tarski/Decode.lean`), so a test that calls one is *unsupported* rather
than failed; the object itself exists, empty, so that `typeof $262` is
`"object"` and `$262.IsHTMLDDA` reads `undefined`, which is what the
suite asks of a host that does not provide it. There is still no global
*object*: `globalThis`, a top-level `this`, and `$262.global` are #41's,
because a global object whose properties *are* these cells is a change to
`Env` and `hoistVars` that no part of the intrinsics' surface needs.

`console` is not test262's; it is `tarski <file.ts>`'s, the binding an
ordinary program writes its output through. Its `log` appends to the
*same* `%PrintLog%` `print` does, so a run's stdout is one sequence in
program order however the two were mixed, and it holds no other member:
`console.error`, `console.warn`, and the rest are outside lakatos-ts/lakatos#386.

`Object.prototype` carries its whole required surface: `toString`,
`valueOf`, `toLocaleString`, `isPrototypeOf`, `propertyIsEnumerable`,
and `hasOwnProperty`, so `{} + 1` is `"[object Object]1"`. The
`__proto__` accessor and the four `__defineGetter__` accessors are
Normative Optional (20.1.3.8, 20.1.3.9): Annex B, which is out of scope
(#100), so they are not here and test262's directories for them are
skipped. `Object.prototype` has no `@@toStringTag` of its own — the tag
is `Object.prototype.toString`'s own read of one. Object literals, function `prototype` objects,
`Error.prototype`, and `Array.prototype` all link to it, and
`Object.prototype` itself is null-prototyped.

**Every function object here links to `Function.prototype`**, and so does
every function a script makes: that is what `f.call`, `f.bind`, and
`(function () {}) instanceof Function` all read through.
`Function.prototype` is itself a function — callable, answering
`undefined` whatever it is handed, as 20.2.3 requires — and its own
`[[Prototype]]` is `Object.prototype`. The `Function` constructor exists
as an object because 163 tests reach `Function.prototype` through it;
*calling* it is `eval` by another name and so outside this epic, which
the decoder refuses by name and `callNative` refuses through an alias.

`Array.prototype` is itself an Array exotic object of length 0, as the
spec has it, which is why `Array.isArray(Array.prototype)` is true. It
carries the whole of 23.1.3 but the four iterator members — `keys`,
`values`, `entries`, and `@@iterator`, which are lakatos-ts/lakatos#394's — and
`@@unscopables` (23.1.3.38), which is filed as a follow-up; `Array`
carries `from`, `isArray`, `of`, and the `@@species` accessor.

**Every property here carries its specified attributes.** `Obj.builtin`
is the shape 17.1 gives every built-in function — a non-writable,
non-enumerable, configurable `length` and `name`, in that order, so
`Object.getOwnPropertyNames(Math.abs)` is `["length", "name"]` — and a
constructor adds its `prototype` (no attribute at all) and its statics
(writable and configurable, never enumerable) after them. A prototype's
`constructor`, an `Error.prototype`'s `name` and `message`, and every
`Math` and `Number` method are the same non-enumerable shape; every
`Math` and `Number` *constant* has no attribute at all, which is what
makes `Math.PI = 1` a strict-mode `TypeError`. The constructors are
`@[reducible]`, so `Heap.initial` is still a literal to `simp`. -/

namespace Tarski

open Js

/-- The kind's `prototype` object: 0–6, in `ErrorKind.all`'s order. -/
def ErrorKind.protoRef : ErrorKind → Ref
  | .error => 0
  | .typeError => 1
  | .rangeError => 2
  | .referenceError => 3
  | .syntaxError => 4
  | .evalError => 5
  | .uriError => 6

/-- The kind's constructor object: 7–13, just past the prototypes. -/
def ErrorKind.ctorRef (k : ErrorKind) : Ref := 7 + k.protoRef

/-- `Error.prototype.toString`, the one intrinsic of the `Error`
hierarchy that is not a constructor or a prototype. -/
def errorToStringRef : Ref := 14

/-- `Object.prototype`: the root of every ordinary prototype chain. -/
def objectProtoRef : Ref := 15

/-- `Object`. -/
def objectCtorRef : Ref := 16

/-- `Object.prototype.hasOwnProperty`. -/
def objectHasOwnPropertyRef : Ref := 17

/-- `Object.is`. -/
def objectIsRef : Ref := 18

/-- `Object.keys`. -/
def objectKeysRef : Ref := 19

/-- `Array.prototype`, itself an array of length 0. -/
def arrayProtoRef : Ref := 20

/-- `Array`. -/
def arrayCtorRef : Ref := 21

/-- `Array.prototype.push`. -/
def arrayPushRef : Ref := 22

/-- `Array.prototype.join`. -/
def arrayJoinRef : Ref := 23

/-- `Array.isArray`. -/
def arrayIsArrayRef : Ref := 24

/-- `String`, the constructor: a converter when it is called and the
wrapper object when it is `new`ed. -/
def stringCtorRef : Ref := 25

/-- `%PrintLog%`, the array `print` appends to. It is an intrinsic with
no binding: the log is realm data the binary reads, not a value a script
can reach. -/
def printLogRef : Ref := 26

/-- `print`, the test262 host's output binding. -/
def printRef : Ref := 27

/-- `$262`, the test262 host object. Empty: its hooks are refused by the
decoder, so nothing here implements one. -/
def hostRef : Ref := 28

/-- `Number.prototype`, itself a Number object whose `[[NumberData]]` is
`+0`. -/
def numberProtoRef : Ref := 29

/-- `Number`. -/
def numberCtorRef : Ref := 30

/-- `Number.prototype.toString`. -/
def numberToStringRef : Ref := 31

/-- `Number.prototype.valueOf`. -/
def numberValueOfRef : Ref := 32

/-- `Number.isFinite`. -/
def numberIsFiniteRef : Ref := 33

/-- `Number.isInteger`. -/
def numberIsIntegerRef : Ref := 34

/-- `Number.isNaN`. -/
def numberIsNaNRef : Ref := 35

/-- `Number.isSafeInteger`. -/
def numberIsSafeIntegerRef : Ref := 36

/-- `Boolean.prototype`, itself a Boolean object whose `[[BooleanData]]`
is `false`. -/
def booleanProtoRef : Ref := 37

/-- `Boolean`. -/
def booleanCtorRef : Ref := 38

/-- `Boolean.prototype.toString`. -/
def booleanToStringRef : Ref := 39

/-- `Boolean.prototype.valueOf`. -/
def booleanValueOfRef : Ref := 40

/-- `Math`. Not a function: it has no `[[Call]]`. -/
def mathRef : Ref := 41

/-- `Math.abs`. -/
def mathAbsRef : Ref := 42

/-- `Math.ceil`. -/
def mathCeilRef : Ref := 43

/-- `Math.floor`. -/
def mathFloorRef : Ref := 44

/-- `Math.fround`. -/
def mathFroundRef : Ref := 45

/-- `Math.round`. -/
def mathRoundRef : Ref := 46

/-- `Math.sign`. -/
def mathSignRef : Ref := 47

/-- `Math.sqrt`. -/
def mathSqrtRef : Ref := 48

/-- `Math.trunc`. -/
def mathTruncRef : Ref := 49

/-- `Math.max`. -/
def mathMaxRef : Ref := 50

/-- `Math.min`. -/
def mathMinRef : Ref := 51

/-- `Math.pow`. -/
def mathPowRef : Ref := 52

/-- `parseFloat`, the one object both the global binding and
`Number.parseFloat` name. -/
def parseFloatRef : Ref := 53

/-- `parseInt`, the one object both the global binding and
`Number.parseInt` name. -/
def parseIntRef : Ref := 54

/-- `Number.prototype.toFixed`. -/
def numberToFixedRef : Ref := 55

/-- `Number.prototype.toExponential`. -/
def numberToExponentialRef : Ref := 56

/-- `Number.prototype.toPrecision`. -/
def numberToPrecisionRef : Ref := 57

/-- `Number.prototype.toLocaleString`. -/
def numberToLocaleStringRef : Ref := 58

/-- `%ThrowTypeError%` (10.2.4.1), the getter and the setter of a strict
`arguments` object's `callee` and of `Function.prototype`'s `caller` and
`arguments`. One object per realm, as the specification has it, which is
what makes every half of those accessors the same function. It is
frozen: not extensible, its `length` and `name` neither writable nor
configurable. It has no global binding: nothing in source can name it. -/
def throwTypeErrorRef : Ref := 59
/-- `%Function.prototype%`: callable, answering `undefined`, and the
`[[Prototype]]` of every function object in the realm and of every
function a script makes. -/
def functionProtoRef : Ref := 62

/-- `Function`. The object exists; calling it does not (see
`NativeFn.functionCtor`). -/
def functionCtorRef : Ref := 63

/-- `Function.prototype.call`. -/
def functionCallRef : Ref := 64

/-- `Function.prototype.apply`. -/
def functionApplyRef : Ref := 65

/-- `Function.prototype.bind`. -/
def functionBindRef : Ref := 66

/-- `Function.prototype.toString`. -/
def functionToStringRef : Ref := 67

/-- `Object.prototype.toString`. -/
def objectProtoToStringRef : Ref := 68

/-- `Object.prototype.valueOf`. -/
def objectProtoValueOfRef : Ref := 69

/-- `Object.prototype.toLocaleString`. -/
def objectProtoToLocaleStringRef : Ref := 70

/-- `Object.prototype.isPrototypeOf`. -/
def objectProtoIsPrototypeOfRef : Ref := 71

/-- `Object.prototype.propertyIsEnumerable`. -/
def objectProtoPropertyIsEnumerableRef : Ref := 72

/-- `Object.assign`. -/
def objectAssignRef : Ref := 73

/-- `Object.create`. -/
def objectCreateRef : Ref := 74

/-- `Object.defineProperties`. -/
def objectDefinePropertiesRef : Ref := 75

/-- `Object.defineProperty`. -/
def objectDefinePropertyRef : Ref := 76

/-- `Object.entries`. -/
def objectEntriesRef : Ref := 77

/-- `Object.freeze`. -/
def objectFreezeRef : Ref := 78

/-- `Object.getOwnPropertyDescriptor`. -/
def objectGetOwnPropertyDescriptorRef : Ref := 79

/-- `Object.getOwnPropertyDescriptors`. -/
def objectGetOwnPropertyDescriptorsRef : Ref := 80

/-- `Object.getOwnPropertyNames`. -/
def objectGetOwnPropertyNamesRef : Ref := 81

/-- `Object.getPrototypeOf`. -/
def objectGetPrototypeOfRef : Ref := 82

/-- `Object.hasOwn`. -/
def objectHasOwnRef : Ref := 83

/-- `Object.isExtensible`. -/
def objectIsExtensibleRef : Ref := 84

/-- `Object.isFrozen`. -/
def objectIsFrozenRef : Ref := 85

/-- `Object.isSealed`. -/
def objectIsSealedRef : Ref := 86

/-- `Object.preventExtensions`. -/
def objectPreventExtensionsRef : Ref := 87

/-- `Object.seal`. -/
def objectSealRef : Ref := 88

/-- `Object.setPrototypeOf`. -/
def objectSetPrototypeOfRef : Ref := 89

/-- `Object.values`. -/
def objectValuesRef : Ref := 90

/-- `Symbol.prototype`. -/
def symbolProtoRef : Ref := 92

/-- `Symbol`. -/
def symbolCtorRef : Ref := 93

/-- `Symbol.for`. -/
def symbolForRef : Ref := 94

/-- `Symbol.keyFor`. -/
def symbolKeyForRef : Ref := 95

/-- `Symbol.prototype.toString`. -/
def symbolProtoToStringRef : Ref := 96

/-- `Symbol.prototype.valueOf`. -/
def symbolProtoValueOfRef : Ref := 97

/-- `get Symbol.prototype.description`. -/
def symbolDescriptionRef : Ref := 98

/-- `Symbol.prototype[@@toPrimitive]`. -/
def symbolToPrimitiveRef : Ref := 99

/-- `%SymbolRegistry%`, the GlobalSymbolRegistry (20.4.2.2's table) as an
object: `Symbol.for`'s string keys to the symbols it has handed out. It
is null-prototyped and bound to no name, so nothing a script does can
reach it or shadow one of its keys. -/
def symbolRegistryRef : Ref := 100

/-- `JSON`. -/
def jsonRef : Ref := 101

/-- `JSON.parse`. -/
def jsonParseRef : Ref := 102

/-- `JSON.stringify`. -/
def jsonStringifyRef : Ref := 103

/-- `AggregateError.prototype`. -/
def aggregateErrorProtoRef : Ref := 104

/-- `AggregateError`. -/
def aggregateErrorCtorRef : Ref := 105

/-- `Function.prototype[@@hasInstance]`. -/
def functionHasInstanceRef : Ref := 106

/-- `Object.getOwnPropertySymbols`. -/
def objectGetOwnPropertySymbolsRef : Ref := 107

/-- `Error.isError`. -/
def errorIsErrorRef : Ref := 108

/-- `%IteratorPrototype%` (27.1.2), which every iterator here inherits
from and which nothing in source can name. -/
def iteratorProtoRef : Ref := 144

/-- `%IteratorPrototype%[@@iterator]` (27.1.2.1). -/
def iteratorProtoIteratorRef : Ref := 145

/-- `%ArrayIteratorPrototype%` (23.1.5.2). -/
def arrayIteratorProtoRef : Ref := 146

/-- `%ArrayIteratorPrototype%.next` (23.1.5.2.1). -/
def arrayIteratorNextRef : Ref := 147

/-- `Array.prototype.keys`. -/
def arrayKeysRef : Ref := 148

/-- `Array.prototype.values`, which is `Array.prototype[@@iterator]` and
an `arguments` object's `@@iterator` too. -/
def arrayValuesRef : Ref := 149

/-- `Array.prototype.entries`. -/
def arrayEntriesRef : Ref := 150

/-- `Object.fromEntries`. -/
def objectFromEntriesRef : Ref := 151

/-- `Object.groupBy`. -/
def objectGroupByRef : Ref := 152

/-- `%StringIteratorPrototype%` (22.1.5.1). -/
def stringIteratorProtoRef : Ref := 153

/-- `%StringIteratorPrototype%.next` (22.1.5.1.1). -/
def stringIteratorNextRef : Ref := 154

/-- `String.prototype[@@iterator]` (22.1.3.36). -/
def stringProtoIteratorRef : Ref := 155

/-- The cell the first well-known symbol's identity lives in; the
thirteen run from here to 36, in 6.1.5.1's table order. -/
def wellKnownSymbolCellBase : CellRef := 24

/-- The well-known symbols (6.1.5.1): thirteen in the table's order, and
then `Symbol.dispose`, appended. They are *values* in this slice:
`@@toPrimitive`, `@@toStringTag`, and `@@hasInstance` have their
semantics in the evaluator, and the rest wait for the protocols that
read them. `Symbol.dispose` is here for `Iterator.prototype[@@dispose]`
alone: `using` and the rest of explicit resource management are not
modeled, and `Symbol.asyncDispose` is absent with them. -/
inductive WellKnownSymbol where
  | asyncIterator
  | hasInstance
  | isConcatSpreadable
  | iterator
  | «match»
  | matchAll
  | replace
  | search
  | species
  | split
  | toPrimitive
  | toStringTag
  | unscopables
  | dispose
deriving Repr, DecidableEq, Inhabited

/-- The symbol's spelling as a property of `Symbol`. -/
def WellKnownSymbol.name : WellKnownSymbol → String
  | .asyncIterator => "asyncIterator"
  | .hasInstance => "hasInstance"
  | .isConcatSpreadable => "isConcatSpreadable"
  | .iterator => "iterator"
  | .«match» => "match"
  | .matchAll => "matchAll"
  | .replace => "replace"
  | .search => "search"
  | .species => "species"
  | .split => "split"
  | .toPrimitive => "toPrimitive"
  | .toStringTag => "toStringTag"
  | .unscopables => "unscopables"
  | .dispose => "dispose"

/-- Its `[[Description]]`, which is its name with `Symbol.` in front. -/
def WellKnownSymbol.description (w : WellKnownSymbol) : String :=
  "Symbol." ++ w.name

/-- Its identity: a fixed cell, one per symbol, so that a well-known
symbol is a literal `simp` can compute with. -/
def WellKnownSymbol.id : WellKnownSymbol → SymbolId
  | .asyncIterator => 24
  | .hasInstance => 25
  | .isConcatSpreadable => 26
  | .iterator => 27
  | .«match» => 28
  | .matchAll => 29
  | .replace => 30
  | .search => 31
  | .species => 32
  | .split => 33
  | .toPrimitive => 34
  | .toStringTag => 35
  | .unscopables => 36
  | .dispose => 40

/-- The symbol itself. -/
def WellKnownSymbol.symbol (w : WellKnownSymbol) : Symbol :=
  { id := w.id, description := some w.description }

/-- The symbol as a property key. -/
def WellKnownSymbol.key (w : WellKnownSymbol) : Key :=
  .sym w.symbol

/-- Every well-known symbol: the table's order, then `dispose`. -/
def WellKnownSymbol.all : List WellKnownSymbol :=
  [ .asyncIterator, .hasInstance, .isConcatSpreadable, .iterator, .«match», .matchAll,
    .replace, .search, .species, .split, .toPrimitive, .toStringTag, .unscopables,
    .dispose ]
/-- `Array.from`. -/
def arrayFromRef : Ref := 156

/-- `Array.of`. -/
def arrayOfRef : Ref := 157

/-- `Array.prototype.at`. -/
def arrayAtRef : Ref := 158

/-- `Array.prototype.concat`. -/
def arrayConcatRef : Ref := 159

/-- `Array.prototype.copyWithin`. -/
def arrayCopyWithinRef : Ref := 160

/-- `Array.prototype.every`. -/
def arrayEveryRef : Ref := 161

/-- `Array.prototype.fill`. -/
def arrayFillRef : Ref := 162

/-- `Array.prototype.filter`. -/
def arrayFilterRef : Ref := 163

/-- `Array.prototype.find`. -/
def arrayFindRef : Ref := 164

/-- `Array.prototype.findIndex`. -/
def arrayFindIndexRef : Ref := 165

/-- `Array.prototype.flat`. -/
def arrayFlatRef : Ref := 166

/-- `Array.prototype.flatMap`. -/
def arrayFlatMapRef : Ref := 167

/-- `Array.prototype.forEach`. -/
def arrayForEachRef : Ref := 168

/-- `Array.prototype.includes`. -/
def arrayIncludesRef : Ref := 169

/-- `Array.prototype.indexOf`. -/
def arrayIndexOfRef : Ref := 170

/-- `Array.prototype.lastIndexOf`. -/
def arrayLastIndexOfRef : Ref := 171

/-- `Array.prototype.map`. -/
def arrayMapRef : Ref := 172

/-- `Array.prototype.pop`. -/
def arrayPopRef : Ref := 173

/-- `Array.prototype.reduce`. -/
def arrayReduceRef : Ref := 174

/-- `Array.prototype.reduceRight`. -/
def arrayReduceRightRef : Ref := 175

/-- `Array.prototype.reverse`. -/
def arrayReverseRef : Ref := 176

/-- `Array.prototype.shift`. -/
def arrayShiftRef : Ref := 177

/-- `Array.prototype.slice`. -/
def arraySliceRef : Ref := 178

/-- `Array.prototype.some`. -/
def arraySomeRef : Ref := 179

/-- `Array.prototype.sort`. -/
def arraySortRef : Ref := 180

/-- `Array.prototype.splice`. -/
def arraySpliceRef : Ref := 181

/-- `Array.prototype.toLocaleString`. -/
def arrayToLocaleStringRef : Ref := 182

/-- `Array.prototype.toString`. -/
def arrayToStringRef : Ref := 183

/-- `Array.prototype.unshift`. -/
def arrayUnshiftRef : Ref := 184

/-- `get Array[@@species]` (23.1.2.5), the accessor that answers its
receiver. It is what makes `ArraySpeciesCreate` build a subclass: a
`class A extends Array` inherits this getter from `Array`, so reading
`A[@@species]` answers `A`. -/
def arraySpeciesGetterRef : Ref := 185

/-- The global `isNaN` (19.2.3), which coerces its argument where
`Number.isNaN` does not; a function object of its own, with no alias on
`Number`. -/
def isNaNRef : Ref := 186

/-- The global `isFinite` (19.2.2), likewise. -/
def isFiniteRef : Ref := 187

/-- `Array.prototype.findLast`. -/
def arrayFindLastRef : Ref := 188

/-- `Array.prototype.findLastIndex`. -/
def arrayFindLastIndexRef : Ref := 189

/-- `Array.prototype.toReversed`. -/
def arrayToReversedRef : Ref := 190

/-- `Array.prototype.toSorted`. -/
def arrayToSortedRef : Ref := 191

/-- `Array.prototype.toSpliced`. -/
def arrayToSplicedRef : Ref := 192

/-- `Array.prototype.with`. -/
def arrayWithRef : Ref := 193

/-- `Math.clz32`. -/
def mathClz32Ref : Ref := 194

/-- `Math.imul`. -/
def mathImulRef : Ref := 195

/-- `get %IteratorPrototype%[@@toStringTag]`. -/
def iteratorProtoToStringTagGetRef : Ref := 196

/-- `set %IteratorPrototype%[@@toStringTag]`. -/
def iteratorProtoToStringTagSetRef : Ref := 197

/-- A built-in function object with extra own properties after its
`length` and `name`: 17.1's shape, which is what makes
`Object.getOwnPropertyNames(Object)` start `["length", "name",
"prototype"]`. `@[reducible]`, so `Heap.initial` is still a literal to
`simp`. -/
@[reducible] def Obj.builtinWith (f : NativeFn) (name : String) (length : Nat)
    (props : List (Key × Property)) : Obj :=
  { proto := some functionProtoRef,
    callable := some (.native f),
    properties :=
      ("length", Property.attribute (Value.ofNat length)) ::
      ("name", Property.attribute (.prim (.str name))) :: props }

/-- A built-in function object with nothing but its `length` and
`name`. -/
@[reducible] def Obj.builtin (f : NativeFn) (name : String) (length : Nat) : Obj :=
  Obj.builtinWith f name length []

/-- `console`, the host object `tarski <file.ts>` writes through. -/
def consoleRef : Ref := 60

/-- `console.log`. -/
def consoleLogRef : Ref := 61

/-- `%TemplateMap%`, the realm's `[[TemplateMap]]` (9.3): the per-realm
registry GetTemplateObject caches template objects in, as an object whose
own keys are the decoder's site numbers and whose values are the template
objects. It has no global binding — nothing in source can name it, as
nothing can name `%ThrowTypeError%` — and it is an object rather than a
field of `Heap` because the heap's shape is a value-domain decision this
slice does not reopen. -/
def templateMapRef : Ref := 91

/-- `String.prototype`, itself a String object whose `[[StringData]]` is
the empty string, as 22.1.3 has it — so
`Object.prototype.toString.call(String.prototype)` is `[object String]`
and `String.prototype.length` is `0`. -/
def stringProtoRef : Ref := 109

/-- Each `String` member's object: the three statics at 93–95 and
`String.prototype`'s thirty-one methods at 96–126, in `StringFn.all`'s
order. Written as a match rather than as an index into `StringFn.all`, so
that every reference is a literal to `simp`. -/
def StringFn.ref : StringFn → Ref
  | .fromCharCode => 110
  | .fromCodePoint => 111
  | .raw => 112
  | .at => 113
  | .charAt => 114
  | .charCodeAt => 115
  | .codePointAt => 116
  | .concat => 117
  | .endsWith => 118
  | .includes => 119
  | .indexOf => 120
  | .isWellFormed => 121
  | .lastIndexOf => 122
  | .localeCompare => 123
  | .normalize => 124
  | .padEnd => 125
  | .padStart => 126
  | .«repeat» => 127
  | .replace => 128
  | .replaceAll => 129
  | .slice => 130
  | .split => 131
  | .startsWith => 132
  | .substring => 133
  | .toLocaleLowerCase => 134
  | .toLocaleUpperCase => 135
  | .toLowerCase => 136
  | .«toString» => 137
  | .«toUpperCase» => 138
  | .toWellFormed => 139
  | .trim => 140
  | .trimEnd => 141
  | .trimStart => 142
  | .valueOf => 143

/-- The cell the kind's global binding lives in: 0–6, in the same
order. -/
def ErrorKind.cellRef : ErrorKind → CellRef
  | .error => 0
  | .typeError => 1
  | .rangeError => 2
  | .referenceError => 3
  | .syntaxError => 4
  | .evalError => 5
  | .uriError => 6

/-- The cell `Object` is bound in. -/
def objectCellRef : CellRef := 7

/-- The cell `Array` is bound in. -/
def arrayCellRef : CellRef := 8

/-- The cell `String` is bound in. -/
def stringCellRef : CellRef := 9

/-- The cell `print` is bound in. -/
def printCellRef : CellRef := 10

/-- The cell `$262` is bound in. -/
def hostCellRef : CellRef := 11

/-- The cell `Number` is bound in. -/
def numberCellRef : CellRef := 12

/-- The cell `Boolean` is bound in. -/
def booleanCellRef : CellRef := 13

/-- The cell `Math` is bound in. -/
def mathCellRef : CellRef := 14

/-- The cell `NaN` is bound in. Immutable: the global `NaN` is a
non-writable value property, so assigning to it is a strict-mode
`TypeError`. -/
def nanCellRef : CellRef := 15

/-- The cell `Infinity` is bound in, immutable for the reason `NaN`'s
is. -/
def infinityCellRef : CellRef := 16

/-- The cell `parseFloat` is bound in, writable like every other global
function binding. -/
def parseFloatCellRef : CellRef := 17

/-- The cell `parseInt` is bound in. -/
def parseIntCellRef : CellRef := 18

/-- The cell `console` is bound in, writable like every other global
object binding. -/
def consoleCellRef : CellRef := 19

/-- The cell `Function` is bound in. -/
def functionCellRef : CellRef := 20

/-- The cell `Symbol` is bound in. -/
def symbolCellRef : CellRef := 21

/-- The cell `JSON` is bound in. -/
def jsonCellRef : CellRef := 22

/-- The cell `AggregateError` is bound in. -/
def aggregateErrorCellRef : CellRef := 23

/-- The cell the global `isNaN` is bound in, writable like every other
global function binding. It comes after the well-known symbols' cells
because cells are only ever appended. -/
def isNaNCellRef : CellRef := 37

/-- The cell the global `isFinite` is bound in. -/
def isFiniteCellRef : CellRef := 38

/-- `Iterator` (27.1.3.1), whose `prototype` is `%IteratorPrototype%`. -/
def iteratorCtorRef : Ref := 198

/-- `Iterator.from` (27.1.3.2.1). -/
def iteratorFromRef : Ref := 199

/-- `get Iterator.prototype.constructor` (27.1.4.1). -/
def iteratorProtoConstructorGetRef : Ref := 200

/-- `set Iterator.prototype.constructor`. -/
def iteratorProtoConstructorSetRef : Ref := 201

/-- `%WrapForValidIteratorPrototype%` (27.1.3.2.1.1), the prototype of the
object `Iterator.from` wraps a foreign iterator in. -/
def iteratorWrapProtoRef : Ref := 202

/-- `%WrapForValidIteratorPrototype%.next`. -/
def iteratorWrapNextRef : Ref := 203

/-- `%WrapForValidIteratorPrototype%.return`. -/
def iteratorWrapReturnRef : Ref := 204

/-- `Iterator.prototype.toArray` (27.1.4.13). -/
def iteratorToArrayRef : Ref := 205

/-- `Iterator.prototype.forEach` (27.1.4.7). -/
def iteratorForEachRef : Ref := 206

/-- `Iterator.prototype.some` (27.1.4.11). -/
def iteratorSomeRef : Ref := 207

/-- `Iterator.prototype.every` (27.1.4.3). -/
def iteratorEveryRef : Ref := 208

/-- `Iterator.prototype.find` (27.1.4.5). -/
def iteratorFindRef : Ref := 209

/-- `Iterator.prototype.reduce` (27.1.4.10). -/
def iteratorReduceRef : Ref := 210

/-- `%IteratorHelperPrototype%` (27.1.2.1), the prototype of the object
every lazy helper answers. -/
def iteratorHelperProtoRef : Ref := 211

/-- `%IteratorHelperPrototype%.next` (27.1.2.1.1). -/
def iteratorHelperNextRef : Ref := 212

/-- `%IteratorHelperPrototype%.return` (27.1.2.1.2). -/
def iteratorHelperReturnRef : Ref := 213

/-- `Iterator.prototype.map` (27.1.4.8). -/
def iteratorMapRef : Ref := 214

/-- `Iterator.prototype.filter` (27.1.4.4). -/
def iteratorFilterRef : Ref := 215

/-- `Iterator.prototype.take` (27.1.4.12). -/
def iteratorTakeRef : Ref := 216

/-- `Iterator.prototype.drop` (27.1.4.2). -/
def iteratorDropRef : Ref := 217

/-- `Iterator.prototype.flatMap` (27.1.4.6). -/
def iteratorFlatMapRef : Ref := 218

/-- `Iterator.concat` (27.1.3.1). -/
def iteratorConcatRef : Ref := 219

/-- `Iterator.prototype.includes`, a proposal. -/
def iteratorIncludesRef : Ref := 220

/-- `Iterator.prototype.join`, a proposal. -/
def iteratorJoinRef : Ref := 221

/-- `Iterator.prototype.chunks`, a proposal. -/
def iteratorChunksRef : Ref := 222

/-- `Iterator.prototype.windows`, a proposal. -/
def iteratorWindowsRef : Ref := 223

/-- `Iterator.zip` (27.1.3). -/
def iteratorZipRef : Ref := 224

/-- `Iterator.zipKeyed` (27.1.3). -/
def iteratorZipKeyedRef : Ref := 225

/-- `Iterator.prototype[@@dispose]` (27.1.4.14). -/
def iteratorProtoDisposeRef : Ref := 226

/-- The cell `Iterator` is bound in, after the global predicates'
because cells are only ever appended. -/
def iteratorCellRef : CellRef := 39

/-- `Temporal`, the namespace object. -/
def temporalRef : Ref := 227

/-- `Temporal.PlainTime.prototype`. -/
def plainTimeProtoRef : Ref := 229

/-- Each `Temporal.PlainTime` member's object: the constructor at 228, and the
statics, accessors, and methods at 230–248 in `PlainTimeFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def PlainTimeFn.ref : PlainTimeFn → Ref
  | .ctor => 228
  | .«from» => 230
  | .compare => 231
  | .getHour => 232
  | .getMinute => 233
  | .getSecond => 234
  | .getMillisecond => 235
  | .getMicrosecond => 236
  | .getNanosecond => 237
  | .add => 238
  | .subtract => 239
  | .«with» => 240
  | .until => 241
  | .since => 242
  | .«round» => 243
  | .equals => 244
  | .«toString» => 245
  | .toLocaleString => 246
  | .toJSON => 247
  | .valueOf => 248

/-- `Temporal.Duration.prototype`. -/
def durationProtoRef : Ref := 250

/-- Each `Temporal.Duration` member's object: the constructor at 249, and the
statics, accessors, and methods at 251–275 in `DurationFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def DurationFn.ref : DurationFn → Ref
  | .ctor => 249
  | .«from» => 251
  | .compare => 252
  | .getYears => 253
  | .getMonths => 254
  | .getWeeks => 255
  | .getDays => 256
  | .getHours => 257
  | .getMinutes => 258
  | .getSeconds => 259
  | .getMilliseconds => 260
  | .getMicroseconds => 261
  | .getNanoseconds => 262
  | .getSign => 263
  | .getBlank => 264
  | .«with» => 265
  | .negated => 266
  | .«abs» => 267
  | .add => 268
  | .subtract => 269
  | .«round» => 270
  | .total => 271
  | .«toString» => 272
  | .toJSON => 273
  | .toLocaleString => 274
  | .valueOf => 275

/-- `Temporal.PlainDate.prototype`. -/
def plainDateProtoRef : Ref := 277

/-- Each `Temporal.PlainDate` member's object: the constructor at 276, and the
statics, accessors, and methods at 278–310 in `PlainDateFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def PlainDateFn.ref : PlainDateFn → Ref
  | .ctor => 276
  | .«from» => 278
  | .compare => 279
  | .getCalendarId => 280
  | .getEra => 281
  | .getEraYear => 282
  | .getYear => 283
  | .getMonth => 284
  | .getMonthCode => 285
  | .getDay => 286
  | .getDayOfWeek => 287
  | .getDayOfYear => 288
  | .getWeekOfYear => 289
  | .getYearOfWeek => 290
  | .getDaysInWeek => 291
  | .getDaysInMonth => 292
  | .getDaysInYear => 293
  | .getMonthsInYear => 294
  | .getInLeapYear => 295
  | .toPlainYearMonth => 296
  | .toPlainMonthDay => 297
  | .add => 298
  | .subtract => 299
  | .«with» => 300
  | .withCalendar => 301
  | .until => 302
  | .since => 303
  | .equals => 304
  | .toPlainDateTime => 305
  | .toZonedDateTime => 306
  | .«toString» => 307
  | .toLocaleString => 308
  | .toJSON => 309
  | .valueOf => 310

/-- `Temporal.PlainDateTime.prototype`. -/
def plainDateTimeProtoRef : Ref := 312

/-- Each `Temporal.PlainDateTime` member's object: the constructor at 311, and the
statics, accessors, and methods at 313–352 in `PlainDateTimeFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def PlainDateTimeFn.ref : PlainDateTimeFn → Ref
  | .ctor => 311
  | .«from» => 313
  | .compare => 314
  | .getCalendarId => 315
  | .getEra => 316
  | .getEraYear => 317
  | .getYear => 318
  | .getMonth => 319
  | .getMonthCode => 320
  | .getDay => 321
  | .getHour => 322
  | .getMinute => 323
  | .getSecond => 324
  | .getMillisecond => 325
  | .getMicrosecond => 326
  | .getNanosecond => 327
  | .getDayOfWeek => 328
  | .getDayOfYear => 329
  | .getWeekOfYear => 330
  | .getYearOfWeek => 331
  | .getDaysInWeek => 332
  | .getDaysInMonth => 333
  | .getDaysInYear => 334
  | .getMonthsInYear => 335
  | .getInLeapYear => 336
  | .«with» => 337
  | .withPlainTime => 338
  | .withCalendar => 339
  | .add => 340
  | .subtract => 341
  | .until => 342
  | .since => 343
  | .«round» => 344
  | .equals => 345
  | .«toString» => 346
  | .toLocaleString => 347
  | .toJSON => 348
  | .valueOf => 349
  | .toZonedDateTime => 350
  | .toPlainDate => 351
  | .toPlainTime => 352

/-- `Temporal.PlainYearMonth.prototype`. -/
def plainYearMonthProtoRef : Ref := 354

/-- Each `Temporal.PlainYearMonth` member's object: the constructor at 353, and the
statics, accessors, and methods at 355–377 in `PlainYearMonthFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def PlainYearMonthFn.ref : PlainYearMonthFn → Ref
  | .ctor => 353
  | .«from» => 355
  | .compare => 356
  | .getCalendarId => 357
  | .getEra => 358
  | .getEraYear => 359
  | .getYear => 360
  | .getMonth => 361
  | .getMonthCode => 362
  | .getDaysInYear => 363
  | .getDaysInMonth => 364
  | .getMonthsInYear => 365
  | .getInLeapYear => 366
  | .«with» => 367
  | .add => 368
  | .subtract => 369
  | .until => 370
  | .since => 371
  | .equals => 372
  | .«toString» => 373
  | .toLocaleString => 374
  | .toJSON => 375
  | .valueOf => 376
  | .toPlainDate => 377

/-- `Temporal.PlainMonthDay.prototype`. -/
def plainMonthDayProtoRef : Ref := 379

/-- Each `Temporal.PlainMonthDay` member's object: the constructor at 378, and the
statics, accessors, and methods at 380–390 in `PlainMonthDayFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def PlainMonthDayFn.ref : PlainMonthDayFn → Ref
  | .ctor => 378
  | .«from» => 380
  | .getCalendarId => 381
  | .getMonthCode => 382
  | .getDay => 383
  | .«with» => 384
  | .equals => 385
  | .«toString» => 386
  | .toLocaleString => 387
  | .toJSON => 388
  | .valueOf => 389
  | .toPlainDate => 390

/-- `Temporal.Instant.prototype`. -/
def instantProtoRef : Ref := 399

/-- Each `Temporal.Instant` member's object: the constructor at 398, and the
statics, accessors, and methods at 400–416 in `InstantFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def InstantFn.ref : InstantFn → Ref
  | .ctor => 398
  | .«from» => 400
  | .fromEpochMilliseconds => 401
  | .fromEpochNanoseconds => 402
  | .compare => 403
  | .getEpochMilliseconds => 404
  | .getEpochNanoseconds => 405
  | .add => 406
  | .subtract => 407
  | .until => 408
  | .since => 409
  | .«round» => 410
  | .equals => 411
  | .«toString» => 412
  | .toLocaleString => 413
  | .toJSON => 414
  | .valueOf => 415
  | .toZonedDateTimeISO => 416

/-- `Temporal.ZonedDateTime.prototype`. -/
def zonedDateTimeProtoRef : Ref := 418

/-- Each `Temporal.ZonedDateTime` member's object: the constructor at 417, and the
statics, accessors, and methods at 419–468 in `ZonedDateTimeFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def ZonedDateTimeFn.ref : ZonedDateTimeFn → Ref
  | .ctor => 417
  | .«from» => 419
  | .compare => 420
  | .getCalendarId => 421
  | .getTimeZoneId => 422
  | .getEra => 423
  | .getEraYear => 424
  | .getYear => 425
  | .getMonth => 426
  | .getMonthCode => 427
  | .getDay => 428
  | .getHour => 429
  | .getMinute => 430
  | .getSecond => 431
  | .getMillisecond => 432
  | .getMicrosecond => 433
  | .getNanosecond => 434
  | .getEpochMilliseconds => 435
  | .getEpochNanoseconds => 436
  | .getDayOfWeek => 437
  | .getDayOfYear => 438
  | .getWeekOfYear => 439
  | .getYearOfWeek => 440
  | .getHoursInDay => 441
  | .getDaysInWeek => 442
  | .getDaysInMonth => 443
  | .getDaysInYear => 444
  | .getMonthsInYear => 445
  | .getInLeapYear => 446
  | .getOffsetNanoseconds => 447
  | .getOffset => 448
  | .«with» => 449
  | .withPlainTime => 450
  | .withTimeZone => 451
  | .withCalendar => 452
  | .add => 453
  | .subtract => 454
  | .until => 455
  | .since => 456
  | .«round» => 457
  | .equals => 458
  | .«toString» => 459
  | .toLocaleString => 460
  | .toJSON => 461
  | .valueOf => 462
  | .startOfDay => 463
  | .getTimeZoneTransition => 464
  | .toInstant => 465
  | .toPlainDate => 466
  | .toPlainTime => 467
  | .toPlainDateTime => 468

/-- `Temporal.Now`, a namespace object. -/
def nowRef : Ref := 469

/-- Each `Temporal.Now` member's object, at 470–475 in `NowFn.all`'s order. A
match rather than an index, so that every reference is a literal to `simp`. -/
def NowFn.ref : NowFn → Ref
  | .timeZoneId => 470
  | .instant => 471
  | .plainDateTimeISO => 472
  | .zonedDateTimeISO => 473
  | .plainDateISO => 474
  | .plainTimeISO => 475

/-- Each `Temporal` member's object. -/
def TemporalFn.ref : TemporalFn → Ref
  | .plainTime f => f.ref
  | .duration f => f.ref
  | .plainDate f => f.ref
  | .plainDateTime f => f.ref
  | .plainYearMonth f => f.ref
  | .plainMonthDay f => f.ref
  | .instant f => f.ref
  | .zonedDateTime f => f.ref
  | .now f => f.ref

/-- The cell `Temporal` is bound in, appended. -/
def temporalCellRef : CellRef := 41

/-- `BigInt.prototype`, appended (#168). -/
def bigintProtoRef : Ref := 392

/-- Each `BigInt` member's object: the function at 391 and the rest at
393–397 in `BigIntFn.all`'s order. A match rather than an index, so that
every reference is a literal to `simp`. -/
def BigIntFn.ref : BigIntFn → Ref
  | .ctor => 391
  | .asIntN => 393
  | .asUintN => 394
  | .«toString» => 395
  | .valueOf => 396
  | .toLocaleString => 397

/-- The cell `BigInt` is bound in, appended. -/
def bigintCellRef : CellRef := 42

/-- The scope a script's own declarations are instantiated on top of:
`ErrorKind.all.map (fun k => (k.name, k.cellRef))`, written out so that
`simp` sees a literal list. There is no global *object* (#41), so a
binding here is an ordinary cell and `globalThis` is absent. -/
def globalEnv : Env :=
  [ ("Error", 0),
    ("TypeError", 1),
    ("RangeError", 2),
    ("ReferenceError", 3),
    ("SyntaxError", 4),
    ("EvalError", 5),
    ("URIError", 6),
    ("Object", 7),
    ("Array", 8),
    ("String", 9),
    ("print", 10),
    ("$262", 11),
    ("Number", 12),
    ("Boolean", 13),
    ("Math", 14),
    ("NaN", 15),
    ("Infinity", 16),
    ("parseFloat", 17),
    ("parseInt", 18),
    ("console", 19),
    ("Function", 20),
    ("Symbol", 21),
    ("JSON", 22),
    ("AggregateError", 23),
    ("isNaN", 37),
    ("isFinite", 38),
    ("Iterator", 39),
    ("Temporal", 41),
    ("BigInt", 42) ]

/-- The heap a script starts from: the realm, laid out at the references
above. -/
def Heap.initial : Heap where
  -- The seven global constructor bindings, cells 0–6. They are writable:
  -- a script may assign to `Error`, as it may to any global function
  -- binding.
  cells :=
    #[ { mutable := true, value := some (.obj 7) },   -- Error
       { mutable := true, value := some (.obj 8) },   -- TypeError
       { mutable := true, value := some (.obj 9) },   -- RangeError
       { mutable := true, value := some (.obj 10) },  -- ReferenceError
       { mutable := true, value := some (.obj 11) },  -- SyntaxError
       { mutable := true, value := some (.obj 12) },  -- EvalError
       { mutable := true, value := some (.obj 13) },  -- URIError
       { mutable := true, value := some (.obj 16) },  -- Object
       { mutable := true, value := some (.obj 21) },  -- Array
       { mutable := true, value := some (.obj 25) },  -- String
       { mutable := true, value := some (.obj 27) },  -- print
       { mutable := true, value := some (.obj 28) },  -- $262
       { mutable := true, value := some (.obj 30) },  -- Number
       { mutable := true, value := some (.obj 38) },  -- Boolean
       { mutable := true, value := some (.obj 41) },  -- Math
       -- `NaN` and `Infinity` are value properties of the global object,
       -- and non-writable ones: immutable cells, so `NaN = 1` throws.
       { mutable := false, value := some (.prim (.num Number.NaN)) },
       { mutable := false,
         value := some (.prim (.num Number.POSITIVE_INFINITY)) },
       { mutable := true, value := some (.obj 53) },  -- parseFloat
       { mutable := true, value := some (.obj 54) },  -- parseInt
       { mutable := true, value := some (.obj 60) },  -- console
       { mutable := true, value := some (.obj 63) },  -- Function
       { mutable := true, value := some (.obj 93) },  -- Symbol
       { mutable := true, value := some (.obj 101) }, -- JSON
       { mutable := true, value := some (.obj 105) }, -- AggregateError
       -- 24–36: the thirteen well-known symbols' identities, in
       -- 6.1.5.1's order. A symbol's identity *is* a cell, so these are
       -- allocated like any other; nothing ever reads or writes one.
       { mutable := false, value := none },           -- Symbol.asyncIterator
       { mutable := false, value := none },           -- Symbol.hasInstance
       { mutable := false, value := none },           -- Symbol.isConcatSpreadable
       { mutable := false, value := none },           -- Symbol.iterator
       { mutable := false, value := none },           -- Symbol.match
       { mutable := false, value := none },           -- Symbol.matchAll
       { mutable := false, value := none },           -- Symbol.replace
       { mutable := false, value := none },           -- Symbol.search
       { mutable := false, value := none },           -- Symbol.species
       { mutable := false, value := none },           -- Symbol.split
       { mutable := false, value := none },           -- Symbol.toPrimitive
       { mutable := false, value := none },           -- Symbol.toStringTag
       { mutable := false, value := none },           -- Symbol.unscopables
       -- 37–38: the two global predicates, bound after the symbols
       -- because cells are only ever appended.
       { mutable := true, value := some (.obj 186) }, -- isNaN
       { mutable := true, value := some (.obj 187) }, -- isFinite
       -- 39: `Iterator`, appended.
       { mutable := true, value := some (.obj 198) }, -- Iterator
       -- 40: the fourteenth well-known symbol's identity, appended.
       { mutable := false, value := none },          -- Symbol.dispose
       -- 41: `Temporal`, appended.
       { mutable := true, value := some (.obj 227) }, -- Temporal
       -- 42: `BigInt`, appended.
       { mutable := true, value := some (.obj 391) } ] -- BigInt
  objects :=
    #[ -- 0: Error.prototype. `toString` is on it because the binary's
       -- uncaught-error report runs that algorithm anyway. It is an
       -- ordinary object, not an `error` one: `[[ErrorData]]` is on the
       -- instances, so `Object.prototype.toString.call(Error.prototype)`
       -- is `[object Object]`, which is what the suite checks.
       { proto := some 15,
         properties :=
           [ ("constructor", Property.method (.obj 7)),
             ("name", Property.method (.prim (.str "Error"))),
             ("message", Property.method (.prim (.str ""))),
             ("toString", Property.method (.obj 14)) ] },
       -- 1: TypeError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 8)),
             ("name", Property.method (.prim (.str "TypeError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 2: RangeError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 9)),
             ("name", Property.method (.prim (.str "RangeError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 3: ReferenceError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 10)),
             ("name", Property.method (.prim (.str "ReferenceError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 4: SyntaxError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 11)),
             ("name", Property.method (.prim (.str "SyntaxError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 5: EvalError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 12)),
             ("name", Property.method (.prim (.str "EvalError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 6: URIError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 13)),
             ("name", Property.method (.prim (.str "URIError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 7: Error. A subclass constructor's `[[Prototype]]` is `Error`
       -- itself, which is what `TypeError instanceof Error`-shaped
       -- lookups walk; `Error`'s own is `Function.prototype`.
       Obj.builtinWith (.errorCtor .error) "Error" 1
         [ ("prototype", Property.constant (.obj 0)),
           ("isError", Property.method (.obj 108)) ],
       -- 8: TypeError
       { Obj.builtinWith (.errorCtor .typeError) "TypeError" 1
           [("prototype", Property.constant (.obj 1))] with proto := some 7 },
       -- 9: RangeError
       { Obj.builtinWith (.errorCtor .rangeError) "RangeError" 1
           [("prototype", Property.constant (.obj 2))] with proto := some 7 },
       -- 10: ReferenceError
       { Obj.builtinWith (.errorCtor .referenceError) "ReferenceError" 1
           [("prototype", Property.constant (.obj 3))] with proto := some 7 },
       -- 11: SyntaxError
       { Obj.builtinWith (.errorCtor .syntaxError) "SyntaxError" 1
           [("prototype", Property.constant (.obj 4))] with proto := some 7 },
       -- 12: EvalError
       { Obj.builtinWith (.errorCtor .evalError) "EvalError" 1
           [("prototype", Property.constant (.obj 5))] with proto := some 7 },
       -- 13: URIError
       { Obj.builtinWith (.errorCtor .uriError) "URIError" 1
           [("prototype", Property.constant (.obj 6))] with proto := some 7 },
       -- 14: Error.prototype.toString
       Obj.builtin .errorToString "toString" 0,
       -- 15: Object.prototype. The root of every ordinary chain, and
       -- itself null-prototyped. All of 20.1.3 but its two Normative
       -- Optional clauses, the Annex B accessors (#100), is here.
       { proto := none,
         properties :=
           [ ("constructor", Property.method (.obj 16)),
             ("hasOwnProperty", Property.method (.obj 17)),
             ("isPrototypeOf", Property.method (.obj 71)),
             ("propertyIsEnumerable", Property.method (.obj 72)),
             ("toLocaleString", Property.method (.obj 70)),
             ("toString", Property.method (.obj 68)),
             ("valueOf", Property.method (.obj 69)) ] },
       -- 16: Object, the whole of 20.1.2.
       Obj.builtinWith .objectCtor "Object" 1
         [ ("prototype", Property.constant (.obj 15)),
           ("assign", Property.method (.obj 73)),
           ("create", Property.method (.obj 74)),
           ("defineProperties", Property.method (.obj 75)),
           ("defineProperty", Property.method (.obj 76)),
           ("entries", Property.method (.obj 77)),
           ("freeze", Property.method (.obj 78)),
           ("fromEntries", Property.method (.obj 151)),
           ("getOwnPropertyDescriptor", Property.method (.obj 79)),
           ("getOwnPropertyDescriptors", Property.method (.obj 80)),
           ("getOwnPropertyNames", Property.method (.obj 81)),
           ("getOwnPropertySymbols", Property.method (.obj 107)),
           ("getPrototypeOf", Property.method (.obj 82)),
           ("groupBy", Property.method (.obj 152)),
           ("hasOwn", Property.method (.obj 83)),
           ("is", Property.method (.obj 18)),
           ("isExtensible", Property.method (.obj 84)),
           ("isFrozen", Property.method (.obj 85)),
           ("isSealed", Property.method (.obj 86)),
           ("keys", Property.method (.obj 19)),
           ("preventExtensions", Property.method (.obj 87)),
           ("seal", Property.method (.obj 88)),
           ("setPrototypeOf", Property.method (.obj 89)),
           ("values", Property.method (.obj 90)) ],
       -- 17: Object.prototype.hasOwnProperty
       Obj.builtin .objectHasOwnProperty "hasOwnProperty" 1,
       -- 18: Object.is
       Obj.builtin .objectIs "is" 2,
       -- 19: Object.keys
       Obj.builtin .objectKeys "keys" 1,
       -- 20: Array.prototype, an array of length 0. The whole of 23.1.3
       -- but `@@unscopables` (#63), in the section's own order, and
       -- `@@iterator` is `values` itself (23.1.3.40) rather than a
       -- second function object.
       { proto := some 15,
         properties :=
           [ (Key.str "at", Property.method (.obj 158)),
             (Key.str "concat", Property.method (.obj 159)),
             (Key.str "constructor", Property.method (.obj 21)),
             (Key.str "copyWithin", Property.method (.obj 160)),
             (Key.str "entries", Property.method (.obj 150)),
             (Key.str "every", Property.method (.obj 161)),
             (Key.str "fill", Property.method (.obj 162)),
             (Key.str "filter", Property.method (.obj 163)),
             (Key.str "find", Property.method (.obj 164)),
             (Key.str "findIndex", Property.method (.obj 165)),
             (Key.str "findLast", Property.method (.obj 188)),
             (Key.str "findLastIndex", Property.method (.obj 189)),
             (Key.str "flat", Property.method (.obj 166)),
             (Key.str "flatMap", Property.method (.obj 167)),
             (Key.str "forEach", Property.method (.obj 168)),
             (Key.str "includes", Property.method (.obj 169)),
             (Key.str "indexOf", Property.method (.obj 170)),
             (Key.str "join", Property.method (.obj 23)),
             (Key.str "keys", Property.method (.obj 148)),
             (Key.str "lastIndexOf", Property.method (.obj 171)),
             (Key.str "map", Property.method (.obj 172)),
             (Key.str "pop", Property.method (.obj 173)),
             (Key.str "push", Property.method (.obj 22)),
             (Key.str "reduce", Property.method (.obj 174)),
             (Key.str "reduceRight", Property.method (.obj 175)),
             (Key.str "reverse", Property.method (.obj 176)),
             (Key.str "shift", Property.method (.obj 177)),
             (Key.str "slice", Property.method (.obj 178)),
             (Key.str "some", Property.method (.obj 179)),
             (Key.str "sort", Property.method (.obj 180)),
             (Key.str "splice", Property.method (.obj 181)),
             (Key.str "toLocaleString", Property.method (.obj 182)),
             (Key.str "toReversed", Property.method (.obj 190)),
             (Key.str "toSorted", Property.method (.obj 191)),
             (Key.str "toSpliced", Property.method (.obj 192)),
             (Key.str "toString", Property.method (.obj 183)),
             (Key.str "unshift", Property.method (.obj 184)),
             (Key.str "values", Property.method (.obj 149)),
             (Key.str "with", Property.method (.obj 193)),
             (WellKnownSymbol.iterator.key, Property.method (.obj 149)) ],
         kind := .array 0 true },
       -- 21: Array. `@@species` (23.1.2.5) is an accessor with no
       -- setter answering its receiver, which is what makes
       -- `ArraySpeciesCreate` build an `A` for a `class A extends Array`.
       Obj.builtinWith .arrayCtor "Array" 1
         [ ("prototype", Property.constant (.obj 20)),
           ("from", Property.method (.obj 156)),
           ("isArray", Property.method (.obj 24)),
           ("of", Property.method (.obj 157)),
           (WellKnownSymbol.species.key,
             { slot := .accessor { getter := some (.obj 185) },
               enumerable := false, configurable := true }) ],
       -- 22: Array.prototype.push
       Obj.builtin .arrayPush "push" 1,
       -- 23: Array.prototype.join
       Obj.builtin .arrayJoin "join" 1,
       -- 24: Array.isArray
       Obj.builtin .arrayIsArray "isArray" 1,
       -- 25: String, with its `prototype` and its three statics.
       Obj.builtinWith .stringCtor "String" 1
         [ ("prototype", Property.constant (.obj 109)),
           ("fromCharCode", Property.method (.obj 110)),
           ("fromCodePoint", Property.method (.obj 111)),
           ("raw", Property.method (.obj 112)) ],
       -- 26: %PrintLog%, the array `print` appends to. It is no script's
       -- to reach: nothing binds it, so a run's output is exactly what
       -- `print` put there.
       { proto := some 20, kind := .array 0 true },
       -- 27: print
       Obj.builtin .print "print" 1,
       -- 28: $262. Empty on purpose — its hooks are decoder refusals,
       -- and what is left is an object for `typeof` to see and a missing
       -- `IsHTMLDDA` to read as `undefined`.
       { proto := some 15 },
       -- 29: Number.prototype, itself a Number object of value `+0`, as
       -- the spec has it: `Number.prototype.valueOf()` is `0`.
       { proto := some 15,
         kind := .number 0.0,
         properties :=
           [ ("constructor", Property.method (.obj 30)),
             ("toString", Property.method (.obj 31)),
             ("valueOf", Property.method (.obj 32)),
             ("toFixed", Property.method (.obj 55)),
             ("toExponential", Property.method (.obj 56)),
             ("toPrecision", Property.method (.obj 57)),
             ("toLocaleString", Property.method (.obj 58)) ] },
       -- 30: Number. Every constant is the library's own definition
       -- under its source spelling, and `parseFloat` and `parseInt` are
       -- the same two objects the globals name.
       Obj.builtinWith .numberCtor "Number" 1
         [ ("prototype", Property.constant (.obj 29)),
           ("isFinite", Property.method (.obj 33)),
           ("isInteger", Property.method (.obj 34)),
           ("isNaN", Property.method (.obj 35)),
           ("isSafeInteger", Property.method (.obj 36)),
           ("EPSILON", Property.constant (.prim (.num Number.EPSILON))),
           ("MAX_SAFE_INTEGER", Property.constant (.prim (.num Number.MAX_SAFE_INTEGER))),
           ("MIN_SAFE_INTEGER", Property.constant (.prim (.num Number.MIN_SAFE_INTEGER))),
           ("MAX_VALUE", Property.constant (.prim (.num Number.MAX_VALUE))),
           ("MIN_VALUE", Property.constant (.prim (.num Number.MIN_VALUE))),
           ("POSITIVE_INFINITY", Property.constant (.prim (.num Number.POSITIVE_INFINITY))),
           ("NEGATIVE_INFINITY", Property.constant (.prim (.num Number.NEGATIVE_INFINITY))),
           ("NaN", Property.constant (.prim (.num Number.NaN))),
           ("parseFloat", Property.method (.obj 53)),
           ("parseInt", Property.method (.obj 54)) ],
       -- 31: Number.prototype.toString
       Obj.builtin .numberToString "toString" 1,
       -- 32: Number.prototype.valueOf
       Obj.builtin .numberValueOf "valueOf" 0,
       -- 33: Number.isFinite
       Obj.builtin .numberIsFinite "isFinite" 1,
       -- 34: Number.isInteger
       Obj.builtin .numberIsInteger "isInteger" 1,
       -- 35: Number.isNaN
       Obj.builtin .numberIsNaN "isNaN" 1,
       -- 36: Number.isSafeInteger
       Obj.builtin .numberIsSafeInteger "isSafeInteger" 1,
       -- 37: Boolean.prototype, itself a Boolean object of value
       -- `false`.
       { proto := some 15,
         kind := .boolean false,
         properties :=
           [ ("constructor", Property.method (.obj 38)),
             ("toString", Property.method (.obj 39)),
             ("valueOf", Property.method (.obj 40)) ] },
       -- 38: Boolean
       Obj.builtinWith .booleanCtor "Boolean" 1
         [("prototype", Property.constant (.obj 37))],
       -- 39: Boolean.prototype.toString
       Obj.builtin .booleanToString "toString" 0,
       -- 40: Boolean.prototype.valueOf
       Obj.builtin .booleanValueOf "valueOf" 0,
       -- 41: Math. No `callable`: `Math()` is `not a function` and
       -- `new Math()` is `not a constructor`. The members are exactly
       -- the ones the library expresses — the transcendental family and
       -- `random` are absent rather than faked (#13 for the first);
       -- `clz32` and `imul` are the library's ToUint32 members. The
       -- eight constants have no attribute at all, so `Math.PI = 1` is
       -- the strict-mode refusal it is in an engine.
       { proto := some 15,
         properties :=
           [ ("E", Property.constant (.prim (.num Math.E))),
             ("LN10", Property.constant (.prim (.num Math.LN10))),
             ("LN2", Property.constant (.prim (.num Math.LN2))),
             ("LOG10E", Property.constant (.prim (.num Math.LOG10E))),
             ("LOG2E", Property.constant (.prim (.num Math.LOG2E))),
             ("PI", Property.constant (.prim (.num Math.PI))),
             ("SQRT1_2", Property.constant (.prim (.num Math.SQRT1_2))),
             ("SQRT2", Property.constant (.prim (.num Math.SQRT2))),
             ("abs", Property.method (.obj 42)),
             ("ceil", Property.method (.obj 43)),
             ("floor", Property.method (.obj 44)),
             ("fround", Property.method (.obj 45)),
             ("round", Property.method (.obj 46)),
             ("sign", Property.method (.obj 47)),
             ("sqrt", Property.method (.obj 48)),
             ("trunc", Property.method (.obj 49)),
             ("max", Property.method (.obj 50)),
             ("min", Property.method (.obj 51)),
             ("pow", Property.method (.obj 52)),
             ("clz32", Property.method (.obj 194)),
             ("imul", Property.method (.obj 195)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Math"))) ] },
       -- 42: Math.abs
       Obj.builtin .mathAbs "abs" 1,
       -- 43: Math.ceil
       Obj.builtin .mathCeil "ceil" 1,
       -- 44: Math.floor
       Obj.builtin .mathFloor "floor" 1,
       -- 45: Math.fround
       Obj.builtin .mathFround "fround" 1,
       -- 46: Math.round
       Obj.builtin .mathRound "round" 1,
       -- 47: Math.sign
       Obj.builtin .mathSign "sign" 1,
       -- 48: Math.sqrt
       Obj.builtin .mathSqrt "sqrt" 1,
       -- 49: Math.trunc
       Obj.builtin .mathTrunc "trunc" 1,
       -- 50: Math.max
       Obj.builtin .mathMax "max" 2,
       -- 51: Math.min
       Obj.builtin .mathMin "min" 2,
       -- 52: Math.pow
       Obj.builtin .mathPow "pow" 2,
       -- 53: parseFloat, the global and `Number.parseFloat`
       Obj.builtin .parseFloat "parseFloat" 1,
       -- 54: parseInt, the global and `Number.parseInt`
       Obj.builtin .parseInt "parseInt" 2,
       -- 55: Number.prototype.toFixed
       Obj.builtin .numberToFixed "toFixed" 1,
       -- 56: Number.prototype.toExponential
       Obj.builtin .numberToExponential "toExponential" 1,
       -- 57: Number.prototype.toPrecision
       Obj.builtin .numberToPrecision "toPrecision" 1,
       -- 58: Number.prototype.toLocaleString
       Obj.builtin .numberToLocaleString "toLocaleString" 0,
       -- 59: %ThrowTypeError%. The one function whose `name` is not
       -- configurable: 10.2.4.1 makes both its `length` and its `name`
       -- non-writable, non-enumerable, and non-configurable, so a script
       -- that reaches it through `arguments.callee` cannot redefine
       -- either. Its `[[Extensible]]` slot is `false` by the same clause,
       -- which makes it the realm's one frozen intrinsic.
       { proto := some 62,
         extensible := false,
         callable := some (.native .throwTypeError),
         properties :=
           [ ("length", Property.constant (Value.ofNat 0)),
             ("name", Property.constant (.prim (.str ""))) ] },
       -- 60: console, `tarski <file.ts>`'s host binding. `log` and nothing
       -- else; a method like any other, and `log` a built-in like any
       -- other, `Function.prototype`-linked with its `length` and `name`.
       { proto := some 15, properties := [("log", Property.method (.obj 61))] },
       -- 61: console.log
       Obj.builtin .consoleLog "log" 0,
       -- 62: Function.prototype. It is itself a function — 20.2.3 makes
       -- it callable and has it answer `undefined` whatever it is
       -- handed — and it is the only function object whose
       -- `[[Prototype]]` is `Object.prototype` rather than itself. Its
       -- `name` is the empty string, as the spec has it. It is also
       -- the one object that carries the restricted `caller` and
       -- `arguments` accessors.
       { proto := some 15,
         callable := some (.native .functionProto),
         properties :=
           [ ("length", Property.attribute (Value.ofNat 0)),
             ("name", Property.attribute (.prim (.str ""))),
             ("constructor", Property.method (.obj 63)),
             ("apply", Property.method (.obj 65)),
             ("bind", Property.method (.obj 66)),
             ("call", Property.method (.obj 64)),
             ("toString", Property.method (.obj 67)),
             -- 20.2.3.6: no attribute at all, so a script can neither
             -- replace nor delete the intrinsic handler.
             (WellKnownSymbol.hasInstance.key, Property.constant (.obj 106)),
             -- AddRestrictedFunctionProperties (10.2.4): `caller` and
             -- then `arguments`, each a configurable, non-enumerable
             -- accessor whose two halves are `%ThrowTypeError%`, the
             -- object a strict `arguments.callee` reaches too.
             ("caller",
              { slot := .accessor { getter := some (.obj 59), setter := some (.obj 59) },
                enumerable := false, configurable := true }),
             ("arguments",
              { slot := .accessor { getter := some (.obj 59), setter := some (.obj 59) },
                enumerable := false, configurable := true }) ] },
       -- 63: Function. The object is here because every `call`,
       -- `apply`, and `bind` spelling reaches `Function.prototype`
       -- through it and because `isConstructor(Function)` is true;
       -- calling it is the decoder's refusal and, through an alias,
       -- `callNative`'s.
       Obj.builtinWith .functionCtor "Function" 1
         [("prototype", Property.constant (.obj 62))],
       -- 64: Function.prototype.call
       Obj.builtin .functionCall "call" 1,
       -- 65: Function.prototype.apply
       Obj.builtin .functionApply "apply" 2,
       -- 66: Function.prototype.bind
       Obj.builtin .functionBind "bind" 1,
       -- 67: Function.prototype.toString
       Obj.builtin .functionToString "toString" 0,
       -- 68: Object.prototype.toString
       Obj.builtin .objectProtoToString "toString" 0,
       -- 69: Object.prototype.valueOf
       Obj.builtin .objectProtoValueOf "valueOf" 0,
       -- 70: Object.prototype.toLocaleString
       Obj.builtin .objectProtoToLocaleString "toLocaleString" 0,
       -- 71: Object.prototype.isPrototypeOf
       Obj.builtin .objectProtoIsPrototypeOf "isPrototypeOf" 1,
       -- 72: Object.prototype.propertyIsEnumerable
       Obj.builtin .objectProtoPropertyIsEnumerable "propertyIsEnumerable" 1,
       -- 73: Object.assign
       Obj.builtin .objectAssign "assign" 2,
       -- 74: Object.create
       Obj.builtin .objectCreate "create" 2,
       -- 75: Object.defineProperties
       Obj.builtin .objectDefineProperties "defineProperties" 2,
       -- 76: Object.defineProperty
       Obj.builtin .objectDefineProperty "defineProperty" 3,
       -- 77: Object.entries
       Obj.builtin .objectEntries "entries" 1,
       -- 78: Object.freeze
       Obj.builtin .objectFreeze "freeze" 1,
       -- 79: Object.getOwnPropertyDescriptor
       Obj.builtin .objectGetOwnPropertyDescriptor "getOwnPropertyDescriptor" 2,
       -- 80: Object.getOwnPropertyDescriptors
       Obj.builtin .objectGetOwnPropertyDescriptors "getOwnPropertyDescriptors" 1,
       -- 81: Object.getOwnPropertyNames
       Obj.builtin .objectGetOwnPropertyNames "getOwnPropertyNames" 1,
       -- 82: Object.getPrototypeOf
       Obj.builtin .objectGetPrototypeOf "getPrototypeOf" 1,
       -- 83: Object.hasOwn
       Obj.builtin .objectHasOwn "hasOwn" 2,
       -- 84: Object.isExtensible
       Obj.builtin .objectIsExtensible "isExtensible" 1,
       -- 85: Object.isFrozen
       Obj.builtin .objectIsFrozen "isFrozen" 1,
       -- 86: Object.isSealed
       Obj.builtin .objectIsSealed "isSealed" 1,
       -- 87: Object.preventExtensions
       Obj.builtin .objectPreventExtensions "preventExtensions" 1,
       -- 88: Object.seal
       Obj.builtin .objectSeal "seal" 1,
       -- 89: Object.setPrototypeOf
       Obj.builtin .objectSetPrototypeOf "setPrototypeOf" 2,
       -- 90: Object.values
       Obj.builtin .objectValues "values" 1,
       -- 91: %TemplateMap%, which starts empty and is only ever written
       -- to by GetTemplateObject.
       { },
       -- 92: Symbol.prototype. An ordinary object, not a Symbol one:
       -- `[[SymbolData]]` is on the wrappers, so
       -- `Object.prototype.toString.call(Symbol.prototype)` reads the
       -- `@@toStringTag` here and answers `[object Symbol]` for that
       -- reason rather than for a slot's.
       { proto := some 15,
         properties :=
           [ ("constructor", Property.method (.obj 93)),
             ("toString", Property.method (.obj 96)),
             ("valueOf", Property.method (.obj 97)),
             ("description",
               { slot := .accessor { getter := some (.obj 98) },
                 enumerable := false, configurable := true }),
             (WellKnownSymbol.toPrimitive.key, Property.attribute (.obj 99)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Symbol"))) ] },
       -- 93: Symbol. Its fourteen well-known members have no attribute
       -- at all (20.4.2), so `Symbol.iterator = 1` is the strict-mode
       -- refusal an assignment to `Math.PI` is.
       Obj.builtinWith .symbolCtor "Symbol" 0
         [ ("prototype", Property.constant (.obj 92)),
           ("for", Property.method (.obj 94)),
           ("keyFor", Property.method (.obj 95)),
           ("asyncIterator", Property.constant (.sym WellKnownSymbol.asyncIterator.symbol)),
           ("hasInstance", Property.constant (.sym WellKnownSymbol.hasInstance.symbol)),
           ("isConcatSpreadable",
             Property.constant (.sym WellKnownSymbol.isConcatSpreadable.symbol)),
           ("iterator", Property.constant (.sym WellKnownSymbol.iterator.symbol)),
           ("match", Property.constant (.sym WellKnownSymbol.«match».symbol)),
           ("matchAll", Property.constant (.sym WellKnownSymbol.matchAll.symbol)),
           ("replace", Property.constant (.sym WellKnownSymbol.replace.symbol)),
           ("search", Property.constant (.sym WellKnownSymbol.search.symbol)),
           ("species", Property.constant (.sym WellKnownSymbol.species.symbol)),
           ("split", Property.constant (.sym WellKnownSymbol.split.symbol)),
           ("toPrimitive", Property.constant (.sym WellKnownSymbol.toPrimitive.symbol)),
           ("toStringTag", Property.constant (.sym WellKnownSymbol.toStringTag.symbol)),
           ("unscopables", Property.constant (.sym WellKnownSymbol.unscopables.symbol)),
           ("dispose", Property.constant (.sym WellKnownSymbol.dispose.symbol)) ],
       -- 94: Symbol.for
       Obj.builtin .symbolFor "for" 1,
       -- 95: Symbol.keyFor
       Obj.builtin .symbolKeyFor "keyFor" 1,
       -- 96: Symbol.prototype.toString
       Obj.builtin .symbolProtoToString "toString" 0,
       -- 97: Symbol.prototype.valueOf
       Obj.builtin .symbolProtoValueOf "valueOf" 0,
       -- 98: get Symbol.prototype.description. A getter's `name` is
       -- `"get "` and the property's spelling (10.2.9).
       Obj.builtin .symbolDescription "get description" 0,
       -- 99: Symbol.prototype[@@toPrimitive]. A symbol-keyed method's
       -- `name` is its key's description in brackets (10.2.9).
       Obj.builtin .symbolToPrimitive "[Symbol.toPrimitive]" 1,
       -- 100: %SymbolRegistry%. Null-prototyped, so a key of `Symbol.for`
       -- can never collide with an inherited one.
       { proto := none },
       -- 101: JSON. Ordinary, with no `[[Call]]`, so `JSON()` is `not a
       -- function`; the tag is what makes
       -- `Object.prototype.toString.call(JSON)` `[object JSON]`.
       { proto := some 15,
         properties :=
           [ ("parse", Property.method (.obj 102)),
             ("stringify", Property.method (.obj 103)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "JSON"))) ] },
       -- 102: JSON.parse
       Obj.builtin .jsonParse "parse" 2,
       -- 103: JSON.stringify
       Obj.builtin .jsonStringify "stringify" 3,
       -- 104: AggregateError.prototype
       { proto := some 0,
         properties :=
           [ ("constructor", Property.method (.obj 105)),
             ("name", Property.method (.prim (.str "AggregateError"))),
             ("message", Property.method (.prim (.str ""))) ] },
       -- 105: AggregateError. Its `[[Prototype]]` is `Error` itself, as
       -- every `NativeError`'s is.
       { Obj.builtinWith .aggregateErrorCtor "AggregateError" 2
           [("prototype", Property.constant (.obj 104))] with proto := some 7 },
       -- 106: Function.prototype[@@hasInstance]
       Obj.builtin .functionHasInstance "[Symbol.hasInstance]" 1,
       -- 107: Object.getOwnPropertySymbols
       Obj.builtin .objectGetOwnPropertySymbols "getOwnPropertySymbols" 1,
       -- 108: Error.isError
       Obj.builtin .errorIsError "isError" 1,
       -- 109: String.prototype. It is itself a String exotic object whose
       -- `[[StringData]]` is the empty string, as 22.1.3 has it and as
       -- `Number.prototype` and `Boolean.prototype` already are here, so
       -- `Object.prototype.toString.call(String.prototype)` answers
       -- `[object String]` and `String.prototype.length` is `0`. Every
       -- method on it but `toString` and `valueOf` is generic. The keys
       -- are spelled `Key.str` because the list is thirty-three long: past
       -- thirty-two elements Lean elaborates a list literal in chunks and
       -- the `String → Key` coercion no longer reaches the tail.
       { proto := some 15,
         kind := .string (Js.JsString.ofString ""),
         properties :=
           [ (Key.str "length", Property.constant (Value.ofNat 0)),
             (Key.str "constructor", Property.method (.obj 25)),
             (Key.str "at", Property.method (.obj 113)),
             (Key.str "charAt", Property.method (.obj 114)),
             (Key.str "charCodeAt", Property.method (.obj 115)),
             (Key.str "codePointAt", Property.method (.obj 116)),
             (Key.str "concat", Property.method (.obj 117)),
             (Key.str "endsWith", Property.method (.obj 118)),
             (Key.str "includes", Property.method (.obj 119)),
             (Key.str "indexOf", Property.method (.obj 120)),
             (Key.str "isWellFormed", Property.method (.obj 121)),
             (Key.str "lastIndexOf", Property.method (.obj 122)),
             (Key.str "localeCompare", Property.method (.obj 123)),
             (Key.str "normalize", Property.method (.obj 124)),
             (Key.str "padEnd", Property.method (.obj 125)),
             (Key.str "padStart", Property.method (.obj 126)),
             (Key.str "repeat", Property.method (.obj 127)),
             (Key.str "replace", Property.method (.obj 128)),
             (Key.str "replaceAll", Property.method (.obj 129)),
             (Key.str "slice", Property.method (.obj 130)),
             (Key.str "split", Property.method (.obj 131)),
             (Key.str "startsWith", Property.method (.obj 132)),
             (Key.str "substring", Property.method (.obj 133)),
             (Key.str "toLocaleLowerCase", Property.method (.obj 134)),
             (Key.str "toLocaleUpperCase", Property.method (.obj 135)),
             (Key.str "toLowerCase", Property.method (.obj 136)),
             (Key.str "toString", Property.method (.obj 137)),
             (Key.str "toUpperCase", Property.method (.obj 138)),
             (Key.str "toWellFormed", Property.method (.obj 139)),
             (Key.str "trim", Property.method (.obj 140)),
             (Key.str "trimEnd", Property.method (.obj 141)),
             (Key.str "trimStart", Property.method (.obj 142)),
             (Key.str "valueOf", Property.method (.obj 143)),
             (WellKnownSymbol.iterator.key, Property.method (.obj 155)) ] },
       -- 110: String.fromCharCode
       Obj.builtin (.string .fromCharCode) "fromCharCode" 1,
       -- 111: String.fromCodePoint
       Obj.builtin (.string .fromCodePoint) "fromCodePoint" 1,
       -- 112: String.raw
       Obj.builtin (.string .raw) "raw" 1,
       -- 113: String.prototype.at
       Obj.builtin (.string .at) "at" 1,
       -- 114: String.prototype.charAt
       Obj.builtin (.string .charAt) "charAt" 1,
       -- 115: String.prototype.charCodeAt
       Obj.builtin (.string .charCodeAt) "charCodeAt" 1,
       -- 116: String.prototype.codePointAt
       Obj.builtin (.string .codePointAt) "codePointAt" 1,
       -- 117: String.prototype.concat
       Obj.builtin (.string .concat) "concat" 1,
       -- 118: String.prototype.endsWith
       Obj.builtin (.string .endsWith) "endsWith" 1,
       -- 119: String.prototype.includes
       Obj.builtin (.string .includes) "includes" 1,
       -- 120: String.prototype.indexOf
       Obj.builtin (.string .indexOf) "indexOf" 1,
       -- 121: String.prototype.isWellFormed
       Obj.builtin (.string .isWellFormed) "isWellFormed" 0,
       -- 122: String.prototype.lastIndexOf
       Obj.builtin (.string .lastIndexOf) "lastIndexOf" 1,
       -- 123: String.prototype.localeCompare
       Obj.builtin (.string .localeCompare) "localeCompare" 1,
       -- 124: String.prototype.normalize
       Obj.builtin (.string .normalize) "normalize" 0,
       -- 125: String.prototype.padEnd
       Obj.builtin (.string .padEnd) "padEnd" 1,
       -- 126: String.prototype.padStart
       Obj.builtin (.string .padStart) "padStart" 1,
       -- 127: String.prototype.repeat
       Obj.builtin (.string .«repeat») "repeat" 1,
       -- 128: String.prototype.replace
       Obj.builtin (.string .replace) "replace" 2,
       -- 129: String.prototype.replaceAll
       Obj.builtin (.string .replaceAll) "replaceAll" 2,
       -- 130: String.prototype.slice
       Obj.builtin (.string .slice) "slice" 2,
       -- 131: String.prototype.split
       Obj.builtin (.string .split) "split" 2,
       -- 132: String.prototype.startsWith
       Obj.builtin (.string .startsWith) "startsWith" 1,
       -- 133: String.prototype.substring
       Obj.builtin (.string .substring) "substring" 2,
       -- 134: String.prototype.toLocaleLowerCase
       Obj.builtin (.string .toLocaleLowerCase) "toLocaleLowerCase" 0,
       -- 135: String.prototype.toLocaleUpperCase
       Obj.builtin (.string .toLocaleUpperCase) "toLocaleUpperCase" 0,
       -- 136: String.prototype.toLowerCase
       Obj.builtin (.string .toLowerCase) "toLowerCase" 0,
       -- 137: String.prototype.toString
       Obj.builtin (.string .«toString») "toString" 0,
       -- 138: String.prototype.toUpperCase
       Obj.builtin (.string .«toUpperCase») "toUpperCase" 0,
       -- 139: String.prototype.toWellFormed
       Obj.builtin (.string .toWellFormed) "toWellFormed" 0,
       -- 140: String.prototype.trim
       Obj.builtin (.string .trim) "trim" 0,
       -- 141: String.prototype.trimEnd
       Obj.builtin (.string .trimEnd) "trimEnd" 0,
       -- 142: String.prototype.trimStart
       Obj.builtin (.string .trimStart) "trimStart" 0,
       -- 143: String.prototype.valueOf
       Obj.builtin (.string .valueOf) "valueOf" 0,
       -- 144: %IteratorPrototype%, which is `Iterator.prototype`.
       -- Its tag is an accessor and not the data property every other
       -- tag is, so that `it[Symbol.toStringTag] = v` on an inheriting
       -- object defines an own property instead of refusing (#67), and
       -- its `constructor` is one for the same reason (27.1.4.1).
       { proto := some 15,
         properties :=
           [ (WellKnownSymbol.iterator.key, Property.method (.obj 145)),
             (WellKnownSymbol.toStringTag.key,
               { slot := .accessor { getter := some (.obj 196), setter := some (.obj 197) },
                 enumerable := false, configurable := true }),
             ("constructor",
               { slot := .accessor { getter := some (.obj 200), setter := some (.obj 201) },
                 enumerable := false, configurable := true }),
             ("toArray", Property.method (.obj 205)),
             ("forEach", Property.method (.obj 206)),
             ("some", Property.method (.obj 207)),
             ("every", Property.method (.obj 208)),
             ("find", Property.method (.obj 209)),
             ("reduce", Property.method (.obj 210)),
             ("map", Property.method (.obj 214)),
             ("filter", Property.method (.obj 215)),
             ("take", Property.method (.obj 216)),
             ("drop", Property.method (.obj 217)),
             ("flatMap", Property.method (.obj 218)),
             ("includes", Property.method (.obj 220)),
             ("join", Property.method (.obj 221)),
             ("chunks", Property.method (.obj 222)),
             ("windows", Property.method (.obj 223)),
             (WellKnownSymbol.dispose.key, Property.method (.obj 226)) ] },
       -- 145: %IteratorPrototype%[@@iterator], which answers its own
       -- receiver.
       Obj.builtin .iteratorProtoIterator "[Symbol.iterator]" 0,
       -- 146: %ArrayIteratorPrototype%. Its tag is what makes
       -- `Object.prototype.toString.call([].values())` answer
       -- `[object Array Iterator]`.
       { proto := some 144,
         properties :=
           [ ("next", Property.method (.obj 147)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Array Iterator"))) ] },
       -- 147: %ArrayIteratorPrototype%.next
       Obj.builtin .arrayIteratorNext "next" 0,
       -- 148: Array.prototype.keys
       Obj.builtin .arrayKeys "keys" 0,
       -- 149: Array.prototype.values, which Array.prototype[@@iterator]
       -- and an `arguments` object's `@@iterator` both are.
       Obj.builtin .arrayValues "values" 0,
       -- 150: Array.prototype.entries
       Obj.builtin .arrayEntries "entries" 0,
       -- 151: Object.fromEntries
       Obj.builtin .objectFromEntries "fromEntries" 1,
       -- 152: Object.groupBy
       Obj.builtin .objectGroupBy "groupBy" 2,
       -- 153: %StringIteratorPrototype%, which walks a string by *code
       -- point* rather than by code unit — the one place the two differ
       -- observably outside `codePointAt`.
       { proto := some 144,
         properties :=
           [ ("next", Property.method (.obj 154)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "String Iterator"))) ] },
       -- 154: %StringIteratorPrototype%.next
       Obj.builtin .stringIteratorNext "next" 0,
       -- 155: String.prototype[@@iterator]
       Obj.builtin .stringProtoIterator "[Symbol.iterator]" 0,
       -- 156: Array.from
       Obj.builtin .arrayFrom "from" 1,
       -- 157: Array.of
       Obj.builtin .arrayOf "of" 0,
       -- 158: Array.prototype.at
       Obj.builtin .arrayAt "at" 1,
       -- 159: Array.prototype.concat
       Obj.builtin .arrayConcat "concat" 1,
       -- 160: Array.prototype.copyWithin
       Obj.builtin .arrayCopyWithin "copyWithin" 2,
       -- 161: Array.prototype.every
       Obj.builtin .arrayEvery "every" 1,
       -- 162: Array.prototype.fill
       Obj.builtin .arrayFill "fill" 1,
       -- 163: Array.prototype.filter
       Obj.builtin .arrayFilter "filter" 1,
       -- 164: Array.prototype.find
       Obj.builtin .arrayFind "find" 1,
       -- 165: Array.prototype.findIndex
       Obj.builtin .arrayFindIndex "findIndex" 1,
       -- 166: Array.prototype.flat
       Obj.builtin .arrayFlat "flat" 0,
       -- 167: Array.prototype.flatMap
       Obj.builtin .arrayFlatMap "flatMap" 1,
       -- 168: Array.prototype.forEach
       Obj.builtin .arrayForEach "forEach" 1,
       -- 169: Array.prototype.includes
       Obj.builtin .arrayIncludes "includes" 1,
       -- 170: Array.prototype.indexOf
       Obj.builtin .arrayIndexOf "indexOf" 1,
       -- 171: Array.prototype.lastIndexOf
       Obj.builtin .arrayLastIndexOf "lastIndexOf" 1,
       -- 172: Array.prototype.map
       Obj.builtin .arrayMap "map" 1,
       -- 173: Array.prototype.pop
       Obj.builtin .arrayPop "pop" 0,
       -- 174: Array.prototype.reduce
       Obj.builtin .arrayReduce "reduce" 1,
       -- 175: Array.prototype.reduceRight
       Obj.builtin .arrayReduceRight "reduceRight" 1,
       -- 176: Array.prototype.reverse
       Obj.builtin .arrayReverse "reverse" 0,
       -- 177: Array.prototype.shift
       Obj.builtin .arrayShift "shift" 0,
       -- 178: Array.prototype.slice
       Obj.builtin .arraySlice "slice" 2,
       -- 179: Array.prototype.some
       Obj.builtin .arraySome "some" 1,
       -- 180: Array.prototype.sort
       Obj.builtin .arraySort "sort" 1,
       -- 181: Array.prototype.splice
       Obj.builtin .arraySplice "splice" 2,
       -- 182: Array.prototype.toLocaleString
       Obj.builtin .arrayToLocaleString "toLocaleString" 0,
       -- 183: Array.prototype.toString
       Obj.builtin .arrayToString "toString" 0,
       -- 184: Array.prototype.unshift
       Obj.builtin .arrayUnshift "unshift" 1,
       -- 185: get Array[@@species]. A symbol-keyed accessor's `name` is
       -- `"get "` and its key's description in brackets (10.2.9).
       Obj.builtin .arraySpecies "get [Symbol.species]" 0,
       -- 186: the global isNaN
       Obj.builtin .globalIsNaN "isNaN" 1,
       -- 187: the global isFinite
       Obj.builtin .globalIsFinite "isFinite" 1,
       -- 188: Array.prototype.findLast
       Obj.builtin .arrayFindLast "findLast" 1,
       -- 189: Array.prototype.findLastIndex
       Obj.builtin .arrayFindLastIndex "findLastIndex" 1,
       -- 190: Array.prototype.toReversed
       Obj.builtin .arrayToReversed "toReversed" 0,
       -- 191: Array.prototype.toSorted
       Obj.builtin .arrayToSorted "toSorted" 1,
       -- 192: Array.prototype.toSpliced
       Obj.builtin .arrayToSpliced "toSpliced" 2,
       -- 193: Array.prototype.with
       Obj.builtin .arrayWith "with" 2,
       -- 194: Math.clz32
       Obj.builtin .mathClz32 "clz32" 1,
       -- 195: Math.imul
       Obj.builtin .mathImul "imul" 2,
       -- 196: get %IteratorPrototype%[@@toStringTag]
       Obj.builtin .iteratorProtoToStringTagGet "get [Symbol.toStringTag]" 0,
       -- 197: set %IteratorPrototype%[@@toStringTag]
       Obj.builtin .iteratorProtoToStringTagSet "set [Symbol.toStringTag]" 1,
       -- 198: Iterator. Its `prototype` is `%IteratorPrototype%`, an
       -- object allocated long before it, and has no attribute at all.
       Obj.builtinWith .iteratorCtor "Iterator" 0
         [ ("prototype", Property.constant (.obj 144)),
           ("from", Property.method (.obj 199)),
           ("concat", Property.method (.obj 219)),
           ("zip", Property.method (.obj 224)),
           ("zipKeyed", Property.method (.obj 225)) ],
       -- 199: Iterator.from
       Obj.builtin .iteratorFrom "from" 1,
       -- 200: get Iterator.prototype.constructor
       Obj.builtin .iteratorProtoConstructorGet "get constructor" 0,
       -- 201: set Iterator.prototype.constructor
       Obj.builtin .iteratorProtoConstructorSet "set constructor" 1,
       -- 202: %WrapForValidIteratorPrototype%. Unbound: an
       -- `Iterator.from` wrapper is the only way to it.
       { proto := some 144,
         properties :=
           [ ("next", Property.method (.obj 203)),
             ("return", Property.method (.obj 204)) ] },
       -- 203: %WrapForValidIteratorPrototype%.next
       Obj.builtin .iteratorWrapNext "next" 0,
       -- 204: %WrapForValidIteratorPrototype%.return
       Obj.builtin .iteratorWrapReturn "return" 0,
       -- 205: Iterator.prototype.toArray
       Obj.builtin .iteratorToArray "toArray" 0,
       -- 206: Iterator.prototype.forEach
       Obj.builtin .iteratorForEach "forEach" 1,
       -- 207: Iterator.prototype.some
       Obj.builtin .iteratorSome "some" 1,
       -- 208: Iterator.prototype.every
       Obj.builtin .iteratorEvery "every" 1,
       -- 209: Iterator.prototype.find
       Obj.builtin .iteratorFind "find" 1,
       -- 210: Iterator.prototype.reduce
       Obj.builtin .iteratorReduce "reduce" 1,
       -- 211: %IteratorHelperPrototype%. Unbound: a lazy helper's result
       -- is the only way to it. Its tag is what makes one print as
       -- `[object Iterator Helper]`.
       { proto := some 144,
         properties :=
           [ ("next", Property.method (.obj 212)),
             ("return", Property.method (.obj 213)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Iterator Helper"))) ] },
       -- 212: %IteratorHelperPrototype%.next
       Obj.builtin .iteratorHelperNext "next" 0,
       -- 213: %IteratorHelperPrototype%.return
       Obj.builtin .iteratorHelperReturn "return" 0,
       -- 214: Iterator.prototype.map
       Obj.builtin .iteratorMap "map" 1,
       -- 215: Iterator.prototype.filter
       Obj.builtin .iteratorFilter "filter" 1,
       -- 216: Iterator.prototype.take
       Obj.builtin .iteratorTake "take" 1,
       -- 217: Iterator.prototype.drop
       Obj.builtin .iteratorDrop "drop" 1,
       -- 218: Iterator.prototype.flatMap
       Obj.builtin .iteratorFlatMap "flatMap" 1,
       -- 219: Iterator.concat
       Obj.builtin .iteratorConcat "concat" 0,
       -- 220: Iterator.prototype.includes
       Obj.builtin .iteratorIncludes "includes" 1,
       -- 221: Iterator.prototype.join
       Obj.builtin .iteratorJoin "join" 1,
       -- 222: Iterator.prototype.chunks
       Obj.builtin .iteratorChunks "chunks" 1,
       -- 223: Iterator.prototype.windows
       Obj.builtin .iteratorWindows "windows" 1,
       -- 224: Iterator.zip
       Obj.builtin .iteratorZip "zip" 1,
       -- 225: Iterator.zipKeyed
       Obj.builtin .iteratorZipKeyed "zipKeyed" 1,
       -- 226: Iterator.prototype[@@dispose]
       Obj.builtin .iteratorProtoDispose "[Symbol.dispose]" 0,
       -- 227: Temporal, a namespace object: ordinary, with no `[[Call]]`.
       { proto := some objectProtoRef,
         properties :=
           [ ("PlainTime", Property.method (.obj 228)),
             ("Duration", Property.method (.obj 249)),
             ("PlainDate", Property.method (.obj 276)),
             ("PlainDateTime", Property.method (.obj 311)),
             ("PlainYearMonth", Property.method (.obj 353)),
             ("PlainMonthDay", Property.method (.obj 378)),
             ("Instant", Property.method (.obj 398)),
             ("ZonedDateTime", Property.method (.obj 417)),
             ("Now", Property.method (.obj 469)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal"))) ] },
       -- 228: Temporal.PlainTime
       Obj.builtinWith (.temporal (.plainTime .ctor)) "PlainTime" 0
         [ ("prototype", Property.constant (.obj 229)),
           ("from", Property.method (.obj 230)),
           ("compare", Property.method (.obj 231)) ],
       -- 229: Temporal.PlainTime.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 228)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.PlainTime"))),
             ("hour",
               { slot := .accessor { getter := some (.obj 232) },
                 enumerable := false, configurable := true }),
             ("minute",
               { slot := .accessor { getter := some (.obj 233) },
                 enumerable := false, configurable := true }),
             ("second",
               { slot := .accessor { getter := some (.obj 234) },
                 enumerable := false, configurable := true }),
             ("millisecond",
               { slot := .accessor { getter := some (.obj 235) },
                 enumerable := false, configurable := true }),
             ("microsecond",
               { slot := .accessor { getter := some (.obj 236) },
                 enumerable := false, configurable := true }),
             ("nanosecond",
               { slot := .accessor { getter := some (.obj 237) },
                 enumerable := false, configurable := true }),
             ("add", Property.method (.obj 238)),
             ("subtract", Property.method (.obj 239)),
             ("with", Property.method (.obj 240)),
             ("until", Property.method (.obj 241)),
             ("since", Property.method (.obj 242)),
             ("round", Property.method (.obj 243)),
             ("equals", Property.method (.obj 244)),
             ("toString", Property.method (.obj 245)),
             ("toLocaleString", Property.method (.obj 246)),
             ("toJSON", Property.method (.obj 247)),
             ("valueOf", Property.method (.obj 248)) ] },
       -- 230: Temporal.PlainTime.from
       Obj.builtin (.temporal (.plainTime .«from»)) "from" 1,
       -- 231: Temporal.PlainTime.compare
       Obj.builtin (.temporal (.plainTime .compare)) "compare" 2,
       -- 232: get Temporal.PlainTime.prototype.hour
       Obj.builtin (.temporal (.plainTime .getHour)) "get hour" 0,
       -- 233: get Temporal.PlainTime.prototype.minute
       Obj.builtin (.temporal (.plainTime .getMinute)) "get minute" 0,
       -- 234: get Temporal.PlainTime.prototype.second
       Obj.builtin (.temporal (.plainTime .getSecond)) "get second" 0,
       -- 235: get Temporal.PlainTime.prototype.millisecond
       Obj.builtin (.temporal (.plainTime .getMillisecond)) "get millisecond" 0,
       -- 236: get Temporal.PlainTime.prototype.microsecond
       Obj.builtin (.temporal (.plainTime .getMicrosecond)) "get microsecond" 0,
       -- 237: get Temporal.PlainTime.prototype.nanosecond
       Obj.builtin (.temporal (.plainTime .getNanosecond)) "get nanosecond" 0,
       -- 238: Temporal.PlainTime.prototype.add
       Obj.builtin (.temporal (.plainTime .add)) "add" 1,
       -- 239: Temporal.PlainTime.prototype.subtract
       Obj.builtin (.temporal (.plainTime .subtract)) "subtract" 1,
       -- 240: Temporal.PlainTime.prototype.with
       Obj.builtin (.temporal (.plainTime .«with»)) "with" 1,
       -- 241: Temporal.PlainTime.prototype.until
       Obj.builtin (.temporal (.plainTime .until)) "until" 1,
       -- 242: Temporal.PlainTime.prototype.since
       Obj.builtin (.temporal (.plainTime .since)) "since" 1,
       -- 243: Temporal.PlainTime.prototype.round
       Obj.builtin (.temporal (.plainTime .«round»)) "round" 1,
       -- 244: Temporal.PlainTime.prototype.equals
       Obj.builtin (.temporal (.plainTime .equals)) "equals" 1,
       -- 245: Temporal.PlainTime.prototype.toString
       Obj.builtin (.temporal (.plainTime .«toString»)) "toString" 0,
       -- 246: Temporal.PlainTime.prototype.toLocaleString
       Obj.builtin (.temporal (.plainTime .toLocaleString)) "toLocaleString" 0,
       -- 247: Temporal.PlainTime.prototype.toJSON
       Obj.builtin (.temporal (.plainTime .toJSON)) "toJSON" 0,
       -- 248: Temporal.PlainTime.prototype.valueOf
       Obj.builtin (.temporal (.plainTime .valueOf)) "valueOf" 0,
       -- 249: Temporal.Duration
       Obj.builtinWith (.temporal (.duration .ctor)) "Duration" 0
         [ ("prototype", Property.constant (.obj 250)),
           ("from", Property.method (.obj 251)),
           ("compare", Property.method (.obj 252)) ],
       -- 250: Temporal.Duration.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 249)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.Duration"))),
             ("years",
               { slot := .accessor { getter := some (.obj 253) },
                 enumerable := false, configurable := true }),
             ("months",
               { slot := .accessor { getter := some (.obj 254) },
                 enumerable := false, configurable := true }),
             ("weeks",
               { slot := .accessor { getter := some (.obj 255) },
                 enumerable := false, configurable := true }),
             ("days",
               { slot := .accessor { getter := some (.obj 256) },
                 enumerable := false, configurable := true }),
             ("hours",
               { slot := .accessor { getter := some (.obj 257) },
                 enumerable := false, configurable := true }),
             ("minutes",
               { slot := .accessor { getter := some (.obj 258) },
                 enumerable := false, configurable := true }),
             ("seconds",
               { slot := .accessor { getter := some (.obj 259) },
                 enumerable := false, configurable := true }),
             ("milliseconds",
               { slot := .accessor { getter := some (.obj 260) },
                 enumerable := false, configurable := true }),
             ("microseconds",
               { slot := .accessor { getter := some (.obj 261) },
                 enumerable := false, configurable := true }),
             ("nanoseconds",
               { slot := .accessor { getter := some (.obj 262) },
                 enumerable := false, configurable := true }),
             ("sign",
               { slot := .accessor { getter := some (.obj 263) },
                 enumerable := false, configurable := true }),
             ("blank",
               { slot := .accessor { getter := some (.obj 264) },
                 enumerable := false, configurable := true }),
             ("with", Property.method (.obj 265)),
             ("negated", Property.method (.obj 266)),
             ("abs", Property.method (.obj 267)),
             ("add", Property.method (.obj 268)),
             ("subtract", Property.method (.obj 269)),
             ("round", Property.method (.obj 270)),
             ("total", Property.method (.obj 271)),
             ("toString", Property.method (.obj 272)),
             ("toJSON", Property.method (.obj 273)),
             ("toLocaleString", Property.method (.obj 274)),
             ("valueOf", Property.method (.obj 275)) ] },
       -- 251: Temporal.Duration.from
       Obj.builtin (.temporal (.duration .«from»)) "from" 1,
       -- 252: Temporal.Duration.compare
       Obj.builtin (.temporal (.duration .compare)) "compare" 2,
       -- 253: get Temporal.Duration.prototype.years
       Obj.builtin (.temporal (.duration .getYears)) "get years" 0,
       -- 254: get Temporal.Duration.prototype.months
       Obj.builtin (.temporal (.duration .getMonths)) "get months" 0,
       -- 255: get Temporal.Duration.prototype.weeks
       Obj.builtin (.temporal (.duration .getWeeks)) "get weeks" 0,
       -- 256: get Temporal.Duration.prototype.days
       Obj.builtin (.temporal (.duration .getDays)) "get days" 0,
       -- 257: get Temporal.Duration.prototype.hours
       Obj.builtin (.temporal (.duration .getHours)) "get hours" 0,
       -- 258: get Temporal.Duration.prototype.minutes
       Obj.builtin (.temporal (.duration .getMinutes)) "get minutes" 0,
       -- 259: get Temporal.Duration.prototype.seconds
       Obj.builtin (.temporal (.duration .getSeconds)) "get seconds" 0,
       -- 260: get Temporal.Duration.prototype.milliseconds
       Obj.builtin (.temporal (.duration .getMilliseconds)) "get milliseconds" 0,
       -- 261: get Temporal.Duration.prototype.microseconds
       Obj.builtin (.temporal (.duration .getMicroseconds)) "get microseconds" 0,
       -- 262: get Temporal.Duration.prototype.nanoseconds
       Obj.builtin (.temporal (.duration .getNanoseconds)) "get nanoseconds" 0,
       -- 263: get Temporal.Duration.prototype.sign
       Obj.builtin (.temporal (.duration .getSign)) "get sign" 0,
       -- 264: get Temporal.Duration.prototype.blank
       Obj.builtin (.temporal (.duration .getBlank)) "get blank" 0,
       -- 265: Temporal.Duration.prototype.with
       Obj.builtin (.temporal (.duration .«with»)) "with" 1,
       -- 266: Temporal.Duration.prototype.negated
       Obj.builtin (.temporal (.duration .negated)) "negated" 0,
       -- 267: Temporal.Duration.prototype.abs
       Obj.builtin (.temporal (.duration .«abs»)) "abs" 0,
       -- 268: Temporal.Duration.prototype.add
       Obj.builtin (.temporal (.duration .add)) "add" 1,
       -- 269: Temporal.Duration.prototype.subtract
       Obj.builtin (.temporal (.duration .subtract)) "subtract" 1,
       -- 270: Temporal.Duration.prototype.round
       Obj.builtin (.temporal (.duration .«round»)) "round" 1,
       -- 271: Temporal.Duration.prototype.total
       Obj.builtin (.temporal (.duration .total)) "total" 1,
       -- 272: Temporal.Duration.prototype.toString
       Obj.builtin (.temporal (.duration .«toString»)) "toString" 0,
       -- 273: Temporal.Duration.prototype.toJSON
       Obj.builtin (.temporal (.duration .toJSON)) "toJSON" 0,
       -- 274: Temporal.Duration.prototype.toLocaleString
       Obj.builtin (.temporal (.duration .toLocaleString)) "toLocaleString" 0,
       -- 275: Temporal.Duration.prototype.valueOf
       Obj.builtin (.temporal (.duration .valueOf)) "valueOf" 0,
       -- 276: Temporal.PlainDate
       Obj.builtinWith (.temporal (.plainDate .ctor)) "PlainDate" 3
         [ ("prototype", Property.constant (.obj 277)),
           ("from", Property.method (.obj 278)),
           ("compare", Property.method (.obj 279)) ],
       -- 277: Temporal.PlainDate.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 276)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.PlainDate"))),
             ("calendarId",
               { slot := .accessor { getter := some (.obj 280) },
                 enumerable := false, configurable := true }),
             ("era",
               { slot := .accessor { getter := some (.obj 281) },
                 enumerable := false, configurable := true }),
             ("eraYear",
               { slot := .accessor { getter := some (.obj 282) },
                 enumerable := false, configurable := true }),
             ("year",
               { slot := .accessor { getter := some (.obj 283) },
                 enumerable := false, configurable := true }),
             ("month",
               { slot := .accessor { getter := some (.obj 284) },
                 enumerable := false, configurable := true }),
             ("monthCode",
               { slot := .accessor { getter := some (.obj 285) },
                 enumerable := false, configurable := true }),
             ("day",
               { slot := .accessor { getter := some (.obj 286) },
                 enumerable := false, configurable := true }),
             ("dayOfWeek",
               { slot := .accessor { getter := some (.obj 287) },
                 enumerable := false, configurable := true }),
             ("dayOfYear",
               { slot := .accessor { getter := some (.obj 288) },
                 enumerable := false, configurable := true }),
             ("weekOfYear",
               { slot := .accessor { getter := some (.obj 289) },
                 enumerable := false, configurable := true }),
             ("yearOfWeek",
               { slot := .accessor { getter := some (.obj 290) },
                 enumerable := false, configurable := true }),
             ("daysInWeek",
               { slot := .accessor { getter := some (.obj 291) },
                 enumerable := false, configurable := true }),
             ("daysInMonth",
               { slot := .accessor { getter := some (.obj 292) },
                 enumerable := false, configurable := true }),
             ("daysInYear",
               { slot := .accessor { getter := some (.obj 293) },
                 enumerable := false, configurable := true }),
             ("monthsInYear",
               { slot := .accessor { getter := some (.obj 294) },
                 enumerable := false, configurable := true }),
             ("inLeapYear",
               { slot := .accessor { getter := some (.obj 295) },
                 enumerable := false, configurable := true }),
             ("toPlainYearMonth", Property.method (.obj 296)),
             ("toPlainMonthDay", Property.method (.obj 297)),
             ("add", Property.method (.obj 298)),
             ("subtract", Property.method (.obj 299)),
             ("with", Property.method (.obj 300)),
             ("withCalendar", Property.method (.obj 301)),
             ("until", Property.method (.obj 302)),
             ("since", Property.method (.obj 303)),
             ("equals", Property.method (.obj 304)),
             ("toPlainDateTime", Property.method (.obj 305)),
             ("toZonedDateTime", Property.method (.obj 306)),
             ("toString", Property.method (.obj 307)),
             ("toLocaleString", Property.method (.obj 308)),
             ("toJSON", Property.method (.obj 309)),
             ("valueOf", Property.method (.obj 310)) ] },
       -- 278: Temporal.PlainDate.from
       Obj.builtin (.temporal (.plainDate .«from»)) "from" 1,
       -- 279: Temporal.PlainDate.compare
       Obj.builtin (.temporal (.plainDate .compare)) "compare" 2,
       -- 280: get Temporal.PlainDate.prototype.calendarId
       Obj.builtin (.temporal (.plainDate .getCalendarId)) "get calendarId" 0,
       -- 281: get Temporal.PlainDate.prototype.era
       Obj.builtin (.temporal (.plainDate .getEra)) "get era" 0,
       -- 282: get Temporal.PlainDate.prototype.eraYear
       Obj.builtin (.temporal (.plainDate .getEraYear)) "get eraYear" 0,
       -- 283: get Temporal.PlainDate.prototype.year
       Obj.builtin (.temporal (.plainDate .getYear)) "get year" 0,
       -- 284: get Temporal.PlainDate.prototype.month
       Obj.builtin (.temporal (.plainDate .getMonth)) "get month" 0,
       -- 285: get Temporal.PlainDate.prototype.monthCode
       Obj.builtin (.temporal (.plainDate .getMonthCode)) "get monthCode" 0,
       -- 286: get Temporal.PlainDate.prototype.day
       Obj.builtin (.temporal (.plainDate .getDay)) "get day" 0,
       -- 287: get Temporal.PlainDate.prototype.dayOfWeek
       Obj.builtin (.temporal (.plainDate .getDayOfWeek)) "get dayOfWeek" 0,
       -- 288: get Temporal.PlainDate.prototype.dayOfYear
       Obj.builtin (.temporal (.plainDate .getDayOfYear)) "get dayOfYear" 0,
       -- 289: get Temporal.PlainDate.prototype.weekOfYear
       Obj.builtin (.temporal (.plainDate .getWeekOfYear)) "get weekOfYear" 0,
       -- 290: get Temporal.PlainDate.prototype.yearOfWeek
       Obj.builtin (.temporal (.plainDate .getYearOfWeek)) "get yearOfWeek" 0,
       -- 291: get Temporal.PlainDate.prototype.daysInWeek
       Obj.builtin (.temporal (.plainDate .getDaysInWeek)) "get daysInWeek" 0,
       -- 292: get Temporal.PlainDate.prototype.daysInMonth
       Obj.builtin (.temporal (.plainDate .getDaysInMonth)) "get daysInMonth" 0,
       -- 293: get Temporal.PlainDate.prototype.daysInYear
       Obj.builtin (.temporal (.plainDate .getDaysInYear)) "get daysInYear" 0,
       -- 294: get Temporal.PlainDate.prototype.monthsInYear
       Obj.builtin (.temporal (.plainDate .getMonthsInYear)) "get monthsInYear" 0,
       -- 295: get Temporal.PlainDate.prototype.inLeapYear
       Obj.builtin (.temporal (.plainDate .getInLeapYear)) "get inLeapYear" 0,
       -- 296: Temporal.PlainDate.prototype.toPlainYearMonth
       Obj.builtin (.temporal (.plainDate .toPlainYearMonth)) "toPlainYearMonth" 0,
       -- 297: Temporal.PlainDate.prototype.toPlainMonthDay
       Obj.builtin (.temporal (.plainDate .toPlainMonthDay)) "toPlainMonthDay" 0,
       -- 298: Temporal.PlainDate.prototype.add
       Obj.builtin (.temporal (.plainDate .add)) "add" 1,
       -- 299: Temporal.PlainDate.prototype.subtract
       Obj.builtin (.temporal (.plainDate .subtract)) "subtract" 1,
       -- 300: Temporal.PlainDate.prototype.with
       Obj.builtin (.temporal (.plainDate .«with»)) "with" 1,
       -- 301: Temporal.PlainDate.prototype.withCalendar
       Obj.builtin (.temporal (.plainDate .withCalendar)) "withCalendar" 1,
       -- 302: Temporal.PlainDate.prototype.until
       Obj.builtin (.temporal (.plainDate .until)) "until" 1,
       -- 303: Temporal.PlainDate.prototype.since
       Obj.builtin (.temporal (.plainDate .since)) "since" 1,
       -- 304: Temporal.PlainDate.prototype.equals
       Obj.builtin (.temporal (.plainDate .equals)) "equals" 1,
       -- 305: Temporal.PlainDate.prototype.toPlainDateTime
       Obj.builtin (.temporal (.plainDate .toPlainDateTime)) "toPlainDateTime" 0,
       -- 306: Temporal.PlainDate.prototype.toZonedDateTime
       Obj.builtin (.temporal (.plainDate .toZonedDateTime)) "toZonedDateTime" 1,
       -- 307: Temporal.PlainDate.prototype.toString
       Obj.builtin (.temporal (.plainDate .«toString»)) "toString" 0,
       -- 308: Temporal.PlainDate.prototype.toLocaleString
       Obj.builtin (.temporal (.plainDate .toLocaleString)) "toLocaleString" 0,
       -- 309: Temporal.PlainDate.prototype.toJSON
       Obj.builtin (.temporal (.plainDate .toJSON)) "toJSON" 0,
       -- 310: Temporal.PlainDate.prototype.valueOf
       Obj.builtin (.temporal (.plainDate .valueOf)) "valueOf" 0,
       -- 311: Temporal.PlainDateTime
       Obj.builtinWith (.temporal (.plainDateTime .ctor)) "PlainDateTime" 3
         [ ("prototype", Property.constant (.obj 312)),
           ("from", Property.method (.obj 313)),
           ("compare", Property.method (.obj 314)) ],
       -- 312: Temporal.PlainDateTime.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 311)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.PlainDateTime"))),
             ("calendarId",
               { slot := .accessor { getter := some (.obj 315) },
                 enumerable := false, configurable := true }),
             ("era",
               { slot := .accessor { getter := some (.obj 316) },
                 enumerable := false, configurable := true }),
             ("eraYear",
               { slot := .accessor { getter := some (.obj 317) },
                 enumerable := false, configurable := true }),
             ("year",
               { slot := .accessor { getter := some (.obj 318) },
                 enumerable := false, configurable := true }),
             ("month",
               { slot := .accessor { getter := some (.obj 319) },
                 enumerable := false, configurable := true }),
             ("monthCode",
               { slot := .accessor { getter := some (.obj 320) },
                 enumerable := false, configurable := true }),
             ("day",
               { slot := .accessor { getter := some (.obj 321) },
                 enumerable := false, configurable := true }),
             ("hour",
               { slot := .accessor { getter := some (.obj 322) },
                 enumerable := false, configurable := true }),
             ("minute",
               { slot := .accessor { getter := some (.obj 323) },
                 enumerable := false, configurable := true }),
             ("second",
               { slot := .accessor { getter := some (.obj 324) },
                 enumerable := false, configurable := true }),
             ("millisecond",
               { slot := .accessor { getter := some (.obj 325) },
                 enumerable := false, configurable := true }),
             ("microsecond",
               { slot := .accessor { getter := some (.obj 326) },
                 enumerable := false, configurable := true }),
             ("nanosecond",
               { slot := .accessor { getter := some (.obj 327) },
                 enumerable := false, configurable := true }),
             ("dayOfWeek",
               { slot := .accessor { getter := some (.obj 328) },
                 enumerable := false, configurable := true }),
             ("dayOfYear",
               { slot := .accessor { getter := some (.obj 329) },
                 enumerable := false, configurable := true }),
             ("weekOfYear",
               { slot := .accessor { getter := some (.obj 330) },
                 enumerable := false, configurable := true }),
             ("yearOfWeek",
               { slot := .accessor { getter := some (.obj 331) },
                 enumerable := false, configurable := true }),
             ("daysInWeek",
               { slot := .accessor { getter := some (.obj 332) },
                 enumerable := false, configurable := true }),
             ("daysInMonth",
               { slot := .accessor { getter := some (.obj 333) },
                 enumerable := false, configurable := true }),
             ("daysInYear",
               { slot := .accessor { getter := some (.obj 334) },
                 enumerable := false, configurable := true }),
             ("monthsInYear",
               { slot := .accessor { getter := some (.obj 335) },
                 enumerable := false, configurable := true }),
             ("inLeapYear",
               { slot := .accessor { getter := some (.obj 336) },
                 enumerable := false, configurable := true }),
             ("with", Property.method (.obj 337)),
             ("withPlainTime", Property.method (.obj 338)),
             ("withCalendar", Property.method (.obj 339)),
             ("add", Property.method (.obj 340)),
             ("subtract", Property.method (.obj 341)),
             ("until", Property.method (.obj 342)),
             ("since", Property.method (.obj 343)),
             ("round", Property.method (.obj 344)),
             ("equals", Property.method (.obj 345)),
             ("toString", Property.method (.obj 346)),
             ("toLocaleString", Property.method (.obj 347)),
             ("toJSON", Property.method (.obj 348)),
             ("valueOf", Property.method (.obj 349)),
             ("toZonedDateTime", Property.method (.obj 350)),
             ("toPlainDate", Property.method (.obj 351)),
             ("toPlainTime", Property.method (.obj 352)) ] },
       -- 313: Temporal.PlainDateTime.from
       Obj.builtin (.temporal (.plainDateTime .«from»)) "from" 1,
       -- 314: Temporal.PlainDateTime.compare
       Obj.builtin (.temporal (.plainDateTime .compare)) "compare" 2,
       -- 315: get Temporal.PlainDateTime.prototype.calendarId
       Obj.builtin (.temporal (.plainDateTime .getCalendarId)) "get calendarId" 0,
       -- 316: get Temporal.PlainDateTime.prototype.era
       Obj.builtin (.temporal (.plainDateTime .getEra)) "get era" 0,
       -- 317: get Temporal.PlainDateTime.prototype.eraYear
       Obj.builtin (.temporal (.plainDateTime .getEraYear)) "get eraYear" 0,
       -- 318: get Temporal.PlainDateTime.prototype.year
       Obj.builtin (.temporal (.plainDateTime .getYear)) "get year" 0,
       -- 319: get Temporal.PlainDateTime.prototype.month
       Obj.builtin (.temporal (.plainDateTime .getMonth)) "get month" 0,
       -- 320: get Temporal.PlainDateTime.prototype.monthCode
       Obj.builtin (.temporal (.plainDateTime .getMonthCode)) "get monthCode" 0,
       -- 321: get Temporal.PlainDateTime.prototype.day
       Obj.builtin (.temporal (.plainDateTime .getDay)) "get day" 0,
       -- 322: get Temporal.PlainDateTime.prototype.hour
       Obj.builtin (.temporal (.plainDateTime .getHour)) "get hour" 0,
       -- 323: get Temporal.PlainDateTime.prototype.minute
       Obj.builtin (.temporal (.plainDateTime .getMinute)) "get minute" 0,
       -- 324: get Temporal.PlainDateTime.prototype.second
       Obj.builtin (.temporal (.plainDateTime .getSecond)) "get second" 0,
       -- 325: get Temporal.PlainDateTime.prototype.millisecond
       Obj.builtin (.temporal (.plainDateTime .getMillisecond)) "get millisecond" 0,
       -- 326: get Temporal.PlainDateTime.prototype.microsecond
       Obj.builtin (.temporal (.plainDateTime .getMicrosecond)) "get microsecond" 0,
       -- 327: get Temporal.PlainDateTime.prototype.nanosecond
       Obj.builtin (.temporal (.plainDateTime .getNanosecond)) "get nanosecond" 0,
       -- 328: get Temporal.PlainDateTime.prototype.dayOfWeek
       Obj.builtin (.temporal (.plainDateTime .getDayOfWeek)) "get dayOfWeek" 0,
       -- 329: get Temporal.PlainDateTime.prototype.dayOfYear
       Obj.builtin (.temporal (.plainDateTime .getDayOfYear)) "get dayOfYear" 0,
       -- 330: get Temporal.PlainDateTime.prototype.weekOfYear
       Obj.builtin (.temporal (.plainDateTime .getWeekOfYear)) "get weekOfYear" 0,
       -- 331: get Temporal.PlainDateTime.prototype.yearOfWeek
       Obj.builtin (.temporal (.plainDateTime .getYearOfWeek)) "get yearOfWeek" 0,
       -- 332: get Temporal.PlainDateTime.prototype.daysInWeek
       Obj.builtin (.temporal (.plainDateTime .getDaysInWeek)) "get daysInWeek" 0,
       -- 333: get Temporal.PlainDateTime.prototype.daysInMonth
       Obj.builtin (.temporal (.plainDateTime .getDaysInMonth)) "get daysInMonth" 0,
       -- 334: get Temporal.PlainDateTime.prototype.daysInYear
       Obj.builtin (.temporal (.plainDateTime .getDaysInYear)) "get daysInYear" 0,
       -- 335: get Temporal.PlainDateTime.prototype.monthsInYear
       Obj.builtin (.temporal (.plainDateTime .getMonthsInYear)) "get monthsInYear" 0,
       -- 336: get Temporal.PlainDateTime.prototype.inLeapYear
       Obj.builtin (.temporal (.plainDateTime .getInLeapYear)) "get inLeapYear" 0,
       -- 337: Temporal.PlainDateTime.prototype.with
       Obj.builtin (.temporal (.plainDateTime .«with»)) "with" 1,
       -- 338: Temporal.PlainDateTime.prototype.withPlainTime
       Obj.builtin (.temporal (.plainDateTime .withPlainTime)) "withPlainTime" 0,
       -- 339: Temporal.PlainDateTime.prototype.withCalendar
       Obj.builtin (.temporal (.plainDateTime .withCalendar)) "withCalendar" 1,
       -- 340: Temporal.PlainDateTime.prototype.add
       Obj.builtin (.temporal (.plainDateTime .add)) "add" 1,
       -- 341: Temporal.PlainDateTime.prototype.subtract
       Obj.builtin (.temporal (.plainDateTime .subtract)) "subtract" 1,
       -- 342: Temporal.PlainDateTime.prototype.until
       Obj.builtin (.temporal (.plainDateTime .until)) "until" 1,
       -- 343: Temporal.PlainDateTime.prototype.since
       Obj.builtin (.temporal (.plainDateTime .since)) "since" 1,
       -- 344: Temporal.PlainDateTime.prototype.round
       Obj.builtin (.temporal (.plainDateTime .«round»)) "round" 1,
       -- 345: Temporal.PlainDateTime.prototype.equals
       Obj.builtin (.temporal (.plainDateTime .equals)) "equals" 1,
       -- 346: Temporal.PlainDateTime.prototype.toString
       Obj.builtin (.temporal (.plainDateTime .«toString»)) "toString" 0,
       -- 347: Temporal.PlainDateTime.prototype.toLocaleString
       Obj.builtin (.temporal (.plainDateTime .toLocaleString)) "toLocaleString" 0,
       -- 348: Temporal.PlainDateTime.prototype.toJSON
       Obj.builtin (.temporal (.plainDateTime .toJSON)) "toJSON" 0,
       -- 349: Temporal.PlainDateTime.prototype.valueOf
       Obj.builtin (.temporal (.plainDateTime .valueOf)) "valueOf" 0,
       -- 350: Temporal.PlainDateTime.prototype.toZonedDateTime
       Obj.builtin (.temporal (.plainDateTime .toZonedDateTime)) "toZonedDateTime" 1,
       -- 351: Temporal.PlainDateTime.prototype.toPlainDate
       Obj.builtin (.temporal (.plainDateTime .toPlainDate)) "toPlainDate" 0,
       -- 352: Temporal.PlainDateTime.prototype.toPlainTime
       Obj.builtin (.temporal (.plainDateTime .toPlainTime)) "toPlainTime" 0,
       -- 353: Temporal.PlainYearMonth
       Obj.builtinWith (.temporal (.plainYearMonth .ctor)) "PlainYearMonth" 2
         [ ("prototype", Property.constant (.obj 354)),
           ("from", Property.method (.obj 355)),
           ("compare", Property.method (.obj 356)) ],
       -- 354: Temporal.PlainYearMonth.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 353)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.PlainYearMonth"))),
             ("calendarId",
               { slot := .accessor { getter := some (.obj 357) },
                 enumerable := false, configurable := true }),
             ("era",
               { slot := .accessor { getter := some (.obj 358) },
                 enumerable := false, configurable := true }),
             ("eraYear",
               { slot := .accessor { getter := some (.obj 359) },
                 enumerable := false, configurable := true }),
             ("year",
               { slot := .accessor { getter := some (.obj 360) },
                 enumerable := false, configurable := true }),
             ("month",
               { slot := .accessor { getter := some (.obj 361) },
                 enumerable := false, configurable := true }),
             ("monthCode",
               { slot := .accessor { getter := some (.obj 362) },
                 enumerable := false, configurable := true }),
             ("daysInYear",
               { slot := .accessor { getter := some (.obj 363) },
                 enumerable := false, configurable := true }),
             ("daysInMonth",
               { slot := .accessor { getter := some (.obj 364) },
                 enumerable := false, configurable := true }),
             ("monthsInYear",
               { slot := .accessor { getter := some (.obj 365) },
                 enumerable := false, configurable := true }),
             ("inLeapYear",
               { slot := .accessor { getter := some (.obj 366) },
                 enumerable := false, configurable := true }),
             ("with", Property.method (.obj 367)),
             ("add", Property.method (.obj 368)),
             ("subtract", Property.method (.obj 369)),
             ("until", Property.method (.obj 370)),
             ("since", Property.method (.obj 371)),
             ("equals", Property.method (.obj 372)),
             ("toString", Property.method (.obj 373)),
             ("toLocaleString", Property.method (.obj 374)),
             ("toJSON", Property.method (.obj 375)),
             ("valueOf", Property.method (.obj 376)),
             ("toPlainDate", Property.method (.obj 377)) ] },
       -- 355: Temporal.PlainYearMonth.from
       Obj.builtin (.temporal (.plainYearMonth .«from»)) "from" 1,
       -- 356: Temporal.PlainYearMonth.compare
       Obj.builtin (.temporal (.plainYearMonth .compare)) "compare" 2,
       -- 357: get Temporal.PlainYearMonth.prototype.calendarId
       Obj.builtin (.temporal (.plainYearMonth .getCalendarId)) "get calendarId" 0,
       -- 358: get Temporal.PlainYearMonth.prototype.era
       Obj.builtin (.temporal (.plainYearMonth .getEra)) "get era" 0,
       -- 359: get Temporal.PlainYearMonth.prototype.eraYear
       Obj.builtin (.temporal (.plainYearMonth .getEraYear)) "get eraYear" 0,
       -- 360: get Temporal.PlainYearMonth.prototype.year
       Obj.builtin (.temporal (.plainYearMonth .getYear)) "get year" 0,
       -- 361: get Temporal.PlainYearMonth.prototype.month
       Obj.builtin (.temporal (.plainYearMonth .getMonth)) "get month" 0,
       -- 362: get Temporal.PlainYearMonth.prototype.monthCode
       Obj.builtin (.temporal (.plainYearMonth .getMonthCode)) "get monthCode" 0,
       -- 363: get Temporal.PlainYearMonth.prototype.daysInYear
       Obj.builtin (.temporal (.plainYearMonth .getDaysInYear)) "get daysInYear" 0,
       -- 364: get Temporal.PlainYearMonth.prototype.daysInMonth
       Obj.builtin (.temporal (.plainYearMonth .getDaysInMonth)) "get daysInMonth" 0,
       -- 365: get Temporal.PlainYearMonth.prototype.monthsInYear
       Obj.builtin (.temporal (.plainYearMonth .getMonthsInYear)) "get monthsInYear" 0,
       -- 366: get Temporal.PlainYearMonth.prototype.inLeapYear
       Obj.builtin (.temporal (.plainYearMonth .getInLeapYear)) "get inLeapYear" 0,
       -- 367: Temporal.PlainYearMonth.prototype.with
       Obj.builtin (.temporal (.plainYearMonth .«with»)) "with" 1,
       -- 368: Temporal.PlainYearMonth.prototype.add
       Obj.builtin (.temporal (.plainYearMonth .add)) "add" 1,
       -- 369: Temporal.PlainYearMonth.prototype.subtract
       Obj.builtin (.temporal (.plainYearMonth .subtract)) "subtract" 1,
       -- 370: Temporal.PlainYearMonth.prototype.until
       Obj.builtin (.temporal (.plainYearMonth .until)) "until" 1,
       -- 371: Temporal.PlainYearMonth.prototype.since
       Obj.builtin (.temporal (.plainYearMonth .since)) "since" 1,
       -- 372: Temporal.PlainYearMonth.prototype.equals
       Obj.builtin (.temporal (.plainYearMonth .equals)) "equals" 1,
       -- 373: Temporal.PlainYearMonth.prototype.toString
       Obj.builtin (.temporal (.plainYearMonth .«toString»)) "toString" 0,
       -- 374: Temporal.PlainYearMonth.prototype.toLocaleString
       Obj.builtin (.temporal (.plainYearMonth .toLocaleString)) "toLocaleString" 0,
       -- 375: Temporal.PlainYearMonth.prototype.toJSON
       Obj.builtin (.temporal (.plainYearMonth .toJSON)) "toJSON" 0,
       -- 376: Temporal.PlainYearMonth.prototype.valueOf
       Obj.builtin (.temporal (.plainYearMonth .valueOf)) "valueOf" 0,
       -- 377: Temporal.PlainYearMonth.prototype.toPlainDate
       Obj.builtin (.temporal (.plainYearMonth .toPlainDate)) "toPlainDate" 1,
       -- 378: Temporal.PlainMonthDay
       Obj.builtinWith (.temporal (.plainMonthDay .ctor)) "PlainMonthDay" 2
         [ ("prototype", Property.constant (.obj 379)),
           ("from", Property.method (.obj 380)) ],
       -- 379: Temporal.PlainMonthDay.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 378)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.PlainMonthDay"))),
             ("calendarId",
               { slot := .accessor { getter := some (.obj 381) },
                 enumerable := false, configurable := true }),
             ("monthCode",
               { slot := .accessor { getter := some (.obj 382) },
                 enumerable := false, configurable := true }),
             ("day",
               { slot := .accessor { getter := some (.obj 383) },
                 enumerable := false, configurable := true }),
             ("with", Property.method (.obj 384)),
             ("equals", Property.method (.obj 385)),
             ("toString", Property.method (.obj 386)),
             ("toLocaleString", Property.method (.obj 387)),
             ("toJSON", Property.method (.obj 388)),
             ("valueOf", Property.method (.obj 389)),
             ("toPlainDate", Property.method (.obj 390)) ] },
       -- 380: Temporal.PlainMonthDay.from
       Obj.builtin (.temporal (.plainMonthDay .«from»)) "from" 1,
       -- 381: get Temporal.PlainMonthDay.prototype.calendarId
       Obj.builtin (.temporal (.plainMonthDay .getCalendarId)) "get calendarId" 0,
       -- 382: get Temporal.PlainMonthDay.prototype.monthCode
       Obj.builtin (.temporal (.plainMonthDay .getMonthCode)) "get monthCode" 0,
       -- 383: get Temporal.PlainMonthDay.prototype.day
       Obj.builtin (.temporal (.plainMonthDay .getDay)) "get day" 0,
       -- 384: Temporal.PlainMonthDay.prototype.with
       Obj.builtin (.temporal (.plainMonthDay .«with»)) "with" 1,
       -- 385: Temporal.PlainMonthDay.prototype.equals
       Obj.builtin (.temporal (.plainMonthDay .equals)) "equals" 1,
       -- 386: Temporal.PlainMonthDay.prototype.toString
       Obj.builtin (.temporal (.plainMonthDay .«toString»)) "toString" 0,
       -- 387: Temporal.PlainMonthDay.prototype.toLocaleString
       Obj.builtin (.temporal (.plainMonthDay .toLocaleString)) "toLocaleString" 0,
       -- 388: Temporal.PlainMonthDay.prototype.toJSON
       Obj.builtin (.temporal (.plainMonthDay .toJSON)) "toJSON" 0,
       -- 389: Temporal.PlainMonthDay.prototype.valueOf
       Obj.builtin (.temporal (.plainMonthDay .valueOf)) "valueOf" 0,
       -- 390: Temporal.PlainMonthDay.prototype.toPlainDate
       Obj.builtin (.temporal (.plainMonthDay .toPlainDate)) "toPlainDate" 1,
       -- 391: BigInt. A function with a `[[Construct]]` that only refuses,
       -- as `Symbol` is.
       Obj.builtinWith (.bigint .ctor) "BigInt" 1
         [ ("prototype", Property.constant (.obj 392)),
           ("asIntN", Property.method (.obj 393)),
           ("asUintN", Property.method (.obj 394)) ],
       -- 392: BigInt.prototype, an ordinary object with no `[[BigIntData]]`.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 391)),
             ("toString", Property.method (.obj 395)),
             ("valueOf", Property.method (.obj 396)),
             ("toLocaleString", Property.method (.obj 397)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "BigInt"))) ] },
       -- 393: BigInt.asIntN
       Obj.builtin (.bigint .asIntN) "asIntN" 2,
       -- 394: BigInt.asUintN
       Obj.builtin (.bigint .asUintN) "asUintN" 2,
       -- 395: BigInt.prototype.toString
       Obj.builtin (.bigint .«toString») "toString" 0,
       -- 396: BigInt.prototype.valueOf
       Obj.builtin (.bigint .valueOf) "valueOf" 0,
       -- 397: BigInt.prototype.toLocaleString
       Obj.builtin (.bigint .toLocaleString) "toLocaleString" 0,
       -- 398: Temporal.Instant
       Obj.builtinWith (.temporal (.instant .ctor)) "Instant" 1
         [ ("prototype", Property.constant (.obj 399)),
           ("from", Property.method (.obj 400)),
           ("fromEpochMilliseconds", Property.method (.obj 401)),
           ("fromEpochNanoseconds", Property.method (.obj 402)),
           ("compare", Property.method (.obj 403)) ],
       -- 399: Temporal.Instant.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 398)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.Instant"))),
             ("epochMilliseconds",
               { slot := .accessor { getter := some (.obj 404) },
                 enumerable := false, configurable := true }),
             ("epochNanoseconds",
               { slot := .accessor { getter := some (.obj 405) },
                 enumerable := false, configurable := true }),
             ("add", Property.method (.obj 406)),
             ("subtract", Property.method (.obj 407)),
             ("until", Property.method (.obj 408)),
             ("since", Property.method (.obj 409)),
             ("round", Property.method (.obj 410)),
             ("equals", Property.method (.obj 411)),
             ("toString", Property.method (.obj 412)),
             ("toLocaleString", Property.method (.obj 413)),
             ("toJSON", Property.method (.obj 414)),
             ("valueOf", Property.method (.obj 415)),
             ("toZonedDateTimeISO", Property.method (.obj 416)) ] },
       -- 400: Temporal.Instant.from
       Obj.builtin (.temporal (.instant .«from»)) "from" 1,
       -- 401: Temporal.Instant.fromEpochMilliseconds
       Obj.builtin (.temporal (.instant .fromEpochMilliseconds)) "fromEpochMilliseconds" 1,
       -- 402: Temporal.Instant.fromEpochNanoseconds
       Obj.builtin (.temporal (.instant .fromEpochNanoseconds)) "fromEpochNanoseconds" 1,
       -- 403: Temporal.Instant.compare
       Obj.builtin (.temporal (.instant .compare)) "compare" 2,
       -- 404: get Temporal.Instant.prototype.epochMilliseconds
       Obj.builtin (.temporal (.instant .getEpochMilliseconds)) "get epochMilliseconds" 0,
       -- 405: get Temporal.Instant.prototype.epochNanoseconds
       Obj.builtin (.temporal (.instant .getEpochNanoseconds)) "get epochNanoseconds" 0,
       -- 406: Temporal.Instant.prototype.add
       Obj.builtin (.temporal (.instant .add)) "add" 1,
       -- 407: Temporal.Instant.prototype.subtract
       Obj.builtin (.temporal (.instant .subtract)) "subtract" 1,
       -- 408: Temporal.Instant.prototype.until
       Obj.builtin (.temporal (.instant .until)) "until" 1,
       -- 409: Temporal.Instant.prototype.since
       Obj.builtin (.temporal (.instant .since)) "since" 1,
       -- 410: Temporal.Instant.prototype.round
       Obj.builtin (.temporal (.instant .«round»)) "round" 1,
       -- 411: Temporal.Instant.prototype.equals
       Obj.builtin (.temporal (.instant .equals)) "equals" 1,
       -- 412: Temporal.Instant.prototype.toString
       Obj.builtin (.temporal (.instant .«toString»)) "toString" 0,
       -- 413: Temporal.Instant.prototype.toLocaleString
       Obj.builtin (.temporal (.instant .toLocaleString)) "toLocaleString" 0,
       -- 414: Temporal.Instant.prototype.toJSON
       Obj.builtin (.temporal (.instant .toJSON)) "toJSON" 0,
       -- 415: Temporal.Instant.prototype.valueOf
       Obj.builtin (.temporal (.instant .valueOf)) "valueOf" 0,
       -- 416: Temporal.Instant.prototype.toZonedDateTimeISO
       Obj.builtin (.temporal (.instant .toZonedDateTimeISO)) "toZonedDateTimeISO" 1,
       -- 417: Temporal.ZonedDateTime
       Obj.builtinWith (.temporal (.zonedDateTime .ctor)) "ZonedDateTime" 2
         [ ("prototype", Property.constant (.obj 418)),
           ("from", Property.method (.obj 419)),
           ("compare", Property.method (.obj 420)) ],
       -- 418: Temporal.ZonedDateTime.prototype, an ordinary object with no slot.
       { proto := some objectProtoRef,
         properties :=
           [ ("constructor", Property.method (.obj 417)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.ZonedDateTime"))),
             ("calendarId",
               { slot := .accessor { getter := some (.obj 421) },
                 enumerable := false, configurable := true }),
             ("timeZoneId",
               { slot := .accessor { getter := some (.obj 422) },
                 enumerable := false, configurable := true }),
             ("era",
               { slot := .accessor { getter := some (.obj 423) },
                 enumerable := false, configurable := true }),
             ("eraYear",
               { slot := .accessor { getter := some (.obj 424) },
                 enumerable := false, configurable := true }),
             ("year",
               { slot := .accessor { getter := some (.obj 425) },
                 enumerable := false, configurable := true }),
             ("month",
               { slot := .accessor { getter := some (.obj 426) },
                 enumerable := false, configurable := true }),
             ("monthCode",
               { slot := .accessor { getter := some (.obj 427) },
                 enumerable := false, configurable := true }),
             ("day",
               { slot := .accessor { getter := some (.obj 428) },
                 enumerable := false, configurable := true }),
             ("hour",
               { slot := .accessor { getter := some (.obj 429) },
                 enumerable := false, configurable := true }),
             ("minute",
               { slot := .accessor { getter := some (.obj 430) },
                 enumerable := false, configurable := true }),
             ("second",
               { slot := .accessor { getter := some (.obj 431) },
                 enumerable := false, configurable := true }),
             ("millisecond",
               { slot := .accessor { getter := some (.obj 432) },
                 enumerable := false, configurable := true }),
             ("microsecond",
               { slot := .accessor { getter := some (.obj 433) },
                 enumerable := false, configurable := true }),
             ("nanosecond",
               { slot := .accessor { getter := some (.obj 434) },
                 enumerable := false, configurable := true }),
             ("epochMilliseconds",
               { slot := .accessor { getter := some (.obj 435) },
                 enumerable := false, configurable := true }),
             ("epochNanoseconds",
               { slot := .accessor { getter := some (.obj 436) },
                 enumerable := false, configurable := true }),
             ("dayOfWeek",
               { slot := .accessor { getter := some (.obj 437) },
                 enumerable := false, configurable := true }),
             ("dayOfYear",
               { slot := .accessor { getter := some (.obj 438) },
                 enumerable := false, configurable := true }),
             ("weekOfYear",
               { slot := .accessor { getter := some (.obj 439) },
                 enumerable := false, configurable := true }),
             ("yearOfWeek",
               { slot := .accessor { getter := some (.obj 440) },
                 enumerable := false, configurable := true }),
             ("hoursInDay",
               { slot := .accessor { getter := some (.obj 441) },
                 enumerable := false, configurable := true }),
             ("daysInWeek",
               { slot := .accessor { getter := some (.obj 442) },
                 enumerable := false, configurable := true }),
             ("daysInMonth",
               { slot := .accessor { getter := some (.obj 443) },
                 enumerable := false, configurable := true }),
             ("daysInYear",
               { slot := .accessor { getter := some (.obj 444) },
                 enumerable := false, configurable := true }),
             ("monthsInYear",
               { slot := .accessor { getter := some (.obj 445) },
                 enumerable := false, configurable := true }),
             ("inLeapYear",
               { slot := .accessor { getter := some (.obj 446) },
                 enumerable := false, configurable := true }),
             ("offsetNanoseconds",
               { slot := .accessor { getter := some (.obj 447) },
                 enumerable := false, configurable := true }),
             ("offset",
               { slot := .accessor { getter := some (.obj 448) },
                 enumerable := false, configurable := true }),
             ("with", Property.method (.obj 449)),
             ("withPlainTime", Property.method (.obj 450)),
             ("withTimeZone", Property.method (.obj 451)),
             ("withCalendar", Property.method (.obj 452)),
             ("add", Property.method (.obj 453)),
             ("subtract", Property.method (.obj 454)),
             ("until", Property.method (.obj 455)),
             ("since", Property.method (.obj 456)),
             ("round", Property.method (.obj 457)),
             ("equals", Property.method (.obj 458)),
             ("toString", Property.method (.obj 459)),
             ("toLocaleString", Property.method (.obj 460)),
             ("toJSON", Property.method (.obj 461)),
             ("valueOf", Property.method (.obj 462)),
             ("startOfDay", Property.method (.obj 463)),
             ("getTimeZoneTransition", Property.method (.obj 464)),
             ("toInstant", Property.method (.obj 465)),
             ("toPlainDate", Property.method (.obj 466)),
             ("toPlainTime", Property.method (.obj 467)),
             ("toPlainDateTime", Property.method (.obj 468)) ] },
       -- 419: Temporal.ZonedDateTime.from
       Obj.builtin (.temporal (.zonedDateTime .«from»)) "from" 1,
       -- 420: Temporal.ZonedDateTime.compare
       Obj.builtin (.temporal (.zonedDateTime .compare)) "compare" 2,
       -- 421: get Temporal.ZonedDateTime.prototype.calendarId
       Obj.builtin (.temporal (.zonedDateTime .getCalendarId)) "get calendarId" 0,
       -- 422: get Temporal.ZonedDateTime.prototype.timeZoneId
       Obj.builtin (.temporal (.zonedDateTime .getTimeZoneId)) "get timeZoneId" 0,
       -- 423: get Temporal.ZonedDateTime.prototype.era
       Obj.builtin (.temporal (.zonedDateTime .getEra)) "get era" 0,
       -- 424: get Temporal.ZonedDateTime.prototype.eraYear
       Obj.builtin (.temporal (.zonedDateTime .getEraYear)) "get eraYear" 0,
       -- 425: get Temporal.ZonedDateTime.prototype.year
       Obj.builtin (.temporal (.zonedDateTime .getYear)) "get year" 0,
       -- 426: get Temporal.ZonedDateTime.prototype.month
       Obj.builtin (.temporal (.zonedDateTime .getMonth)) "get month" 0,
       -- 427: get Temporal.ZonedDateTime.prototype.monthCode
       Obj.builtin (.temporal (.zonedDateTime .getMonthCode)) "get monthCode" 0,
       -- 428: get Temporal.ZonedDateTime.prototype.day
       Obj.builtin (.temporal (.zonedDateTime .getDay)) "get day" 0,
       -- 429: get Temporal.ZonedDateTime.prototype.hour
       Obj.builtin (.temporal (.zonedDateTime .getHour)) "get hour" 0,
       -- 430: get Temporal.ZonedDateTime.prototype.minute
       Obj.builtin (.temporal (.zonedDateTime .getMinute)) "get minute" 0,
       -- 431: get Temporal.ZonedDateTime.prototype.second
       Obj.builtin (.temporal (.zonedDateTime .getSecond)) "get second" 0,
       -- 432: get Temporal.ZonedDateTime.prototype.millisecond
       Obj.builtin (.temporal (.zonedDateTime .getMillisecond)) "get millisecond" 0,
       -- 433: get Temporal.ZonedDateTime.prototype.microsecond
       Obj.builtin (.temporal (.zonedDateTime .getMicrosecond)) "get microsecond" 0,
       -- 434: get Temporal.ZonedDateTime.prototype.nanosecond
       Obj.builtin (.temporal (.zonedDateTime .getNanosecond)) "get nanosecond" 0,
       -- 435: get Temporal.ZonedDateTime.prototype.epochMilliseconds
       Obj.builtin (.temporal (.zonedDateTime .getEpochMilliseconds)) "get epochMilliseconds" 0,
       -- 436: get Temporal.ZonedDateTime.prototype.epochNanoseconds
       Obj.builtin (.temporal (.zonedDateTime .getEpochNanoseconds)) "get epochNanoseconds" 0,
       -- 437: get Temporal.ZonedDateTime.prototype.dayOfWeek
       Obj.builtin (.temporal (.zonedDateTime .getDayOfWeek)) "get dayOfWeek" 0,
       -- 438: get Temporal.ZonedDateTime.prototype.dayOfYear
       Obj.builtin (.temporal (.zonedDateTime .getDayOfYear)) "get dayOfYear" 0,
       -- 439: get Temporal.ZonedDateTime.prototype.weekOfYear
       Obj.builtin (.temporal (.zonedDateTime .getWeekOfYear)) "get weekOfYear" 0,
       -- 440: get Temporal.ZonedDateTime.prototype.yearOfWeek
       Obj.builtin (.temporal (.zonedDateTime .getYearOfWeek)) "get yearOfWeek" 0,
       -- 441: get Temporal.ZonedDateTime.prototype.hoursInDay
       Obj.builtin (.temporal (.zonedDateTime .getHoursInDay)) "get hoursInDay" 0,
       -- 442: get Temporal.ZonedDateTime.prototype.daysInWeek
       Obj.builtin (.temporal (.zonedDateTime .getDaysInWeek)) "get daysInWeek" 0,
       -- 443: get Temporal.ZonedDateTime.prototype.daysInMonth
       Obj.builtin (.temporal (.zonedDateTime .getDaysInMonth)) "get daysInMonth" 0,
       -- 444: get Temporal.ZonedDateTime.prototype.daysInYear
       Obj.builtin (.temporal (.zonedDateTime .getDaysInYear)) "get daysInYear" 0,
       -- 445: get Temporal.ZonedDateTime.prototype.monthsInYear
       Obj.builtin (.temporal (.zonedDateTime .getMonthsInYear)) "get monthsInYear" 0,
       -- 446: get Temporal.ZonedDateTime.prototype.inLeapYear
       Obj.builtin (.temporal (.zonedDateTime .getInLeapYear)) "get inLeapYear" 0,
       -- 447: get Temporal.ZonedDateTime.prototype.offsetNanoseconds
       Obj.builtin (.temporal (.zonedDateTime .getOffsetNanoseconds)) "get offsetNanoseconds" 0,
       -- 448: get Temporal.ZonedDateTime.prototype.offset
       Obj.builtin (.temporal (.zonedDateTime .getOffset)) "get offset" 0,
       -- 449: Temporal.ZonedDateTime.prototype.with
       Obj.builtin (.temporal (.zonedDateTime .«with»)) "with" 1,
       -- 450: Temporal.ZonedDateTime.prototype.withPlainTime
       Obj.builtin (.temporal (.zonedDateTime .withPlainTime)) "withPlainTime" 0,
       -- 451: Temporal.ZonedDateTime.prototype.withTimeZone
       Obj.builtin (.temporal (.zonedDateTime .withTimeZone)) "withTimeZone" 1,
       -- 452: Temporal.ZonedDateTime.prototype.withCalendar
       Obj.builtin (.temporal (.zonedDateTime .withCalendar)) "withCalendar" 1,
       -- 453: Temporal.ZonedDateTime.prototype.add
       Obj.builtin (.temporal (.zonedDateTime .add)) "add" 1,
       -- 454: Temporal.ZonedDateTime.prototype.subtract
       Obj.builtin (.temporal (.zonedDateTime .subtract)) "subtract" 1,
       -- 455: Temporal.ZonedDateTime.prototype.until
       Obj.builtin (.temporal (.zonedDateTime .until)) "until" 1,
       -- 456: Temporal.ZonedDateTime.prototype.since
       Obj.builtin (.temporal (.zonedDateTime .since)) "since" 1,
       -- 457: Temporal.ZonedDateTime.prototype.round
       Obj.builtin (.temporal (.zonedDateTime .«round»)) "round" 1,
       -- 458: Temporal.ZonedDateTime.prototype.equals
       Obj.builtin (.temporal (.zonedDateTime .equals)) "equals" 1,
       -- 459: Temporal.ZonedDateTime.prototype.toString
       Obj.builtin (.temporal (.zonedDateTime .«toString»)) "toString" 0,
       -- 460: Temporal.ZonedDateTime.prototype.toLocaleString
       Obj.builtin (.temporal (.zonedDateTime .toLocaleString)) "toLocaleString" 0,
       -- 461: Temporal.ZonedDateTime.prototype.toJSON
       Obj.builtin (.temporal (.zonedDateTime .toJSON)) "toJSON" 0,
       -- 462: Temporal.ZonedDateTime.prototype.valueOf
       Obj.builtin (.temporal (.zonedDateTime .valueOf)) "valueOf" 0,
       -- 463: Temporal.ZonedDateTime.prototype.startOfDay
       Obj.builtin (.temporal (.zonedDateTime .startOfDay)) "startOfDay" 0,
       -- 464: Temporal.ZonedDateTime.prototype.getTimeZoneTransition
       Obj.builtin (.temporal (.zonedDateTime .getTimeZoneTransition)) "getTimeZoneTransition" 1,
       -- 465: Temporal.ZonedDateTime.prototype.toInstant
       Obj.builtin (.temporal (.zonedDateTime .toInstant)) "toInstant" 0,
       -- 466: Temporal.ZonedDateTime.prototype.toPlainDate
       Obj.builtin (.temporal (.zonedDateTime .toPlainDate)) "toPlainDate" 0,
       -- 467: Temporal.ZonedDateTime.prototype.toPlainTime
       Obj.builtin (.temporal (.zonedDateTime .toPlainTime)) "toPlainTime" 0,
       -- 468: Temporal.ZonedDateTime.prototype.toPlainDateTime
       Obj.builtin (.temporal (.zonedDateTime .toPlainDateTime)) "toPlainDateTime" 0,
       -- 469: Temporal.Now, a namespace object: ordinary, with no `[[Call]]`.
       { proto := some objectProtoRef,
         properties :=
           [ ("timeZoneId", Property.method (.obj 470)),
             ("instant", Property.method (.obj 471)),
             ("plainDateTimeISO", Property.method (.obj 472)),
             ("zonedDateTimeISO", Property.method (.obj 473)),
             ("plainDateISO", Property.method (.obj 474)),
             ("plainTimeISO", Property.method (.obj 475)),
             (WellKnownSymbol.toStringTag.key,
               Property.attribute (.prim (.str "Temporal.Now"))) ] },
       -- 470: Temporal.Now.timeZoneId
       Obj.builtin (.temporal (.now .timeZoneId)) "timeZoneId" 0,
       -- 471: Temporal.Now.instant
       Obj.builtin (.temporal (.now .instant)) "instant" 0,
       -- 472: Temporal.Now.plainDateTimeISO
       Obj.builtin (.temporal (.now .plainDateTimeISO)) "plainDateTimeISO" 0,
       -- 473: Temporal.Now.zonedDateTimeISO
       Obj.builtin (.temporal (.now .zonedDateTimeISO)) "zonedDateTimeISO" 0,
       -- 474: Temporal.Now.plainDateISO
       Obj.builtin (.temporal (.now .plainDateISO)) "plainDateISO" 0,
       -- 475: Temporal.Now.plainTimeISO
       Obj.builtin (.temporal (.now .plainTimeISO)) "plainTimeISO" 0 ]

end Tarski

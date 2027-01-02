import Js
import Tarski.Ast
import Tarski.Json
import Tarski.Monad
import Tarski.Format
import Tarski.Temporal

/-! The evaluator: a definitional interpreter over `EvalM`.

Every primitive operation delegates to the `Js` library — the same
definitions `thales` proves against — and the evaluator adds only
dispatch. Nothing here is `partial` in Lean's sense: the recursion is
defined by `partial_fixpoint`, so the equations are theorems and a
non-terminating program is `none`, not an axiom.

The non-recursive helpers live outside the `mutual` block on purpose:
their equations are ordinary and `simp` may use them freely. The rule for
the recursive ones is not "recursive" but "recursive on something other
than syntax" — `evalExpr` and its neighbours recurse on a concrete AST,
which runs out, while a loop recurses until a heap value says stop, a
prototype walk until a heap link does, and a join until an array's length
does, and `simp` unfolds all three under a binder it has not resolved,
forever. So the loop arms — `evalWhile`, `evalDoWhile`, `evalFor`, and
`evalForOf` — and the list walks — `joinElements`, `listFromArrayLike`,
`forInNext`, the step from one object of a `for`-`in` to its prototype,
and the five walks that run until an iterator says stop (`iteratorToList`,
`fromEntriesInto`, `groupByInto`, `fromIterable`) — never join a simp set at all and are
unfolded one step at a time with `rw`, as are the three steps a bound
function's target is reached by — `callBound`, `constructBound`, and
`instanceOfBound`. `getFromUp`, `findPropertyUp`,
`protoChainHas`, and `construct` join `tarski_eval` only as *guarded
simprocs* (`Tarski/Simp.lean`), which fire when the reference they are
handed is a literal — which is what a concrete heap has already
resolved, and what the manual `rw` used to wait for. `getProp` and
`getFrom` are plain members: the first is the dispatch onto the second,
and the second answers an own property without recursing — the two
prototype *steps* are what recurse, and they are the two guarded
definitions above. What decides membership in the block is
whether a definition can reach user code: `getProp`, `toPrimitive`, and
`setProp` can (a getter or a setter is user code, ToPrimitive calls
`valueOf`, and ArraySetLength coerces its value with ToNumber, which is
ToPrimitive on an object), so they are inside; `instantiateBlock` and
`makeFunction` only touch the heap, so they are outside.

## The property protocol

Every own property carries the four attributes 6.1.7.1 gives it, and
`Tarski/Value.lean`'s `Obj.applyDescriptor` is 10.1.6.3 as a pure
function, so the table that decides whether a redefinition is legal is
`#guard`-testable without a heap. What is here is the part that throws.

OrdinaryGet is unchanged in shape. **OrdinarySet finds the first own
property on the chain** — `findProperty`, which replaced the old
accessor-only search — and refuses a non-writable data property or an
accessor with no setter; an own write that would *add* a key to a
non-extensible object refuses too. `[[Delete]]` refuses a
non-configurable key. Every one of those refusals is a strict-mode
`TypeError`, this epic having no sloppy mode to be silent in.

NamedEvaluation is one definition, `evalNamed`, called from the four
places the specification gives an anonymous function a name: a
declarator, an assignment to an identifier, an object literal's member,
and a class field. An anonymous function that reaches `evalExpr` any
other way is named `""`, which is what the specification gives it too.

## The iteration protocol

GetIterator, IteratorStepValue, and IteratorClose (7.4.3, 7.4.8, 7.4.11)
are `getIterator`, `iteratorStep`, and `iteratorClose`, three ordinary
members of the block. An Iterator Record here is a `{ iterator, next }`
pair with `next` read **once**, as the specification reads it, and no
`[[Done]]` field at all: *done* is which code path a throw took. A throw
from `next`, from the result's `done`, or from its `value` escapes an
`attempt`-free call and no `return` is called; a throw from anything
between two steps is caught with `attempt` and closes the iterator. That
is 7.4.8–7.4.11 read as control flow, and it is what keeps `iteratorStep`
a plain member and each walk one `attempt`.

Destructuring is one walk, `bindPattern`, for both pattern families:
ESTree gives them one node family and 14.3.3 and 13.15.5 are the same
order. `BindMode` says how a leaf is *written* — `.init` is
InitializeReferencedBinding on a cell instantiation allocated, `.var` and
`.assign` are PutValue — and `LeafRef` is a leaf's reference evaluated
**before** the value is stepped or read, which 13.15.5.4 and 13.15.5.5
require of an assignment pattern and a binding pattern never needs. A
computed member's key is evaluated then and carried as a *value*: its
ToPropertyKey is PutValue's, so it runs at the write, after the read.

`evalForOf` is ForIn/OfBodyEvaluation for `iterate`: the per-iteration
binding is *inside* the `attempt`, because step 6.h closes the iterator
when the binding itself fails, and every exit but exhaustion and a throw
from the iterator closes — a `break`, a `continue` this loop does not
answer for, a `return`, a body throw. Spread and an array literal's
holes are `evalArgs` and `evalArrayElements`: ArgumentListEvaluation and
ArrayAccumulation, each iterating a `.spread` and counting a `.hole`
without defining anything.

`for`-`in` is EnumerateObjectProperties' informative algorithm, 14.7.5.9:
each object's own string keys are snapshotted when that object is
reached, a key is visited only if it is *still* own and enumerable when
its turn comes, and every key already seen shadows the prototypes'. The
keys of one level are data, so only the step to the next object
(`forInNext`) is `rw`'s: a proof unfolds object levels, not keys. The
head is a `ForInLeft` and `bindForIn` the per-iteration binder for a
`for`-`of` too: the two heads are the same production.

A block's declarations are instantiated before its first statement runs.
That is one mechanism answering three needs: the temporal dead zone (a
cell exists but holds nothing until its declarator runs), a function
declaration callable above its own text, and two declarations that call
each other.

Four bindings in the scope chain are the evaluator's own rather than any
source name's: `thisName`, `homeName`, `newTargetName`, and
`activeFunctionName`. `this` is a keyword and the other three are
spelled with a `%` or a `.`, so no identifier collides with one; putting
them in the chain rather than in a frame is what lets an arrow see all
four lexically, and what makes a derived constructor's "before
`super()`" the ordinary temporal dead zone with a message of its own.

A class declaration is hoisted like a `let` and is in that same dead zone
until its declaration runs. `evalClass` is ClassDefinitionEvaluation,
`constructClass` a class constructor's `[[Construct]]`, and a field is a
*definition* — never a write — evaluated per instance after `super()`
has returned.

FunctionDeclarationInstantiation (10.2.11) is `instantiateFunction`, the
one place a call's scope is built. Parameters are cells in a dead zone of
their own, initialized left to right, so a default may read a parameter
to its left and not one to its right. With an initializer present the
`var`s get a scope of their own whose cells start from the parameters'
values (step 28); without one they share the parameters' cells (step
27). A pattern parameter's names are cells exactly as a plain
parameter's are, and a rest parameter takes every argument left over as a
fresh array. `arguments` is a source name bound to an immutable cell
when — and only when — the function's own code spells it, which
`mentionsArguments` decides once per function object; without `eval` and the `Function`
constructor, both outside this epic, an unspelled `arguments` cannot be
observed. A function's `length` is ExpectedArgumentCount, an own data
property `makeFunction` and `evalClass` define.

A `var` is instantiated somewhere else and at another time. `varNames`
collects VarDeclaredNames over a whole function body or script — through
blocks, loops, `switch` clauses, and `try` parts, but never into a
nested function — and `hoistVars` gives each of them a cell holding
`undefined` before the body runs. That is why a `var` has no dead zone,
why a block's `var` outlives the block, and why a `var` naming a
parameter or an existing global keeps the binding already there rather
than erasing it.

## The `Temporal` surface

`Temporal` is three layers. `Js/Temporal` is the arithmetic: calendars,
rounding, balancing, the ISO 8601 grammar, each `toString`, all total
functions over `Int`. `Tarski/Temporal.lean` is what an operation decides
from its options once they are read. What is here is the rest: reading an
argument or an option off a value **in the order the specification reads
it**, since a user getter or `valueOf` observes that order; turning a
`none` from below into the `TypeError` or `RangeError`; and allocating
the result. An instance is an ordinary object whose kind is
`.temporal slot`.

`callTemporalNative` dispatches to one definition per class, outside the
simp set for `callStringNative`'s reason. Intl is outside the model, so
the one calendar is `iso8601` and no slot records it. For the same
reason there is no time zone database: a time zone is `UTC` or a fixed
offset (`Js/Temporal/TimeZone.lean`), and a string naming any other is
the `RangeError` an unavailable identifier is. A wall-clock time then
has exactly one exact time, so `disambiguation` is read and validated
and changes nothing, and no zone has a transition. A `relativeTo` is a
plain date or, when it names a time zone, a zoned date-time
(`RelativeTo`). `Temporal.Now` reads the run's `Clock`, which is one
reading for the whole run: the epoch in `UTC` unless whoever started the
run (`runScriptAt`) said otherwise.

A date-time, a year-month, and a month-day share their accessors with a
date and a time, so `temporalFieldValue` answers them by the accessor's
name. A year-month's slot is an ISO date whose day is the reference day,
and a month-day's one whose year is the reference year.

## The `Array` surface

Every member of `Array.prototype` is **generic over an array-like**, as
23.1.3 has each of them: the receiver goes through `toObjectValue` — so a
string receiver meets lakatos-ts/lakatos#391's refusal until the wrapper object exists —
its length through `lengthOfArrayLike`, its elements are read with
`getProp` and their presence asked with `hasProperty`, so that a hole is
a key that is not there; writes go through `setProp` (Set with Throw
true), deletes through `deleteProp` (DeletePropertyOrThrow), and a result
is filled in with `createDataPropertyOrThrow`. `arraySpeciesCreate` is
ArraySpeciesCreate whole, **`@@species` read and all**, and `spreadInto`
carries IsConcatSpreadable whole: both symbols are in the realm as of
lakatos-ts/lakatos#392, and `get Array[@@species]` is the intrinsic that makes a subclass
its own species.

`callArrayNative` is the surface's own dispatcher, outside the simp set
as `callReflectNative` is and for the same reason. The walks it performs
recurse on a length the heap named rather than on syntax, so each is a
`rw`'s and none joins a simp set: `visitElements` — the seven callback
members in one definition over a `VisitKind` — `reduceFrom`,
`reduceRightFrom`, `firstPresent`, `lastPresent`, `indexOfFrom`,
`lastIndexOfFrom`, `includesFrom`, `fillFrom`, `reverseFrom`,
`copyElements`, `moveElements`, `deleteFrom`, `flattenInto`,
`toLocaleStringFrom`, `collectPresent`, `mergeSortValues`,
`mergeValues`, `fromArrayLike`, and ES2023's three — `findLastFrom`,
`copyThrough`, and `reverseInto`.

## The messages the evaluator raises

Every runtime error the evaluator itself throws is here, verbatim,
V8-shaped where that was free. test262 never inspects a message; the
table exists so the tests can pin what the binary prints, and so that a
new refusal is written against a list rather than invented.

| Situation                                         | Class            | Message                                                     |
| ------------------------------------------------- | ---------------- | ----------------------------------------------------------- |
| a name that resolves nowhere                       | `ReferenceError` | `{name} is not defined`                                      |
| a read or write in the temporal dead zone          | `ReferenceError` | `Cannot access '{name}' before initialization`               |
| assignment to a `const`                            | `TypeError`      | `Assignment to constant variable.`                           |
| calling a non-function                             | `TypeError`      | `not a function`                                             |
| `new` on anything without `[[Construct]]`          | `TypeError`      | `not a constructor`                                          |
| a property read on `undefined` or `null`           | `TypeError`      | `Cannot read properties of {undefined|null} (reading '{key}')` |
| the same, refused before the key is converted      | `TypeError`      | `Cannot read properties of {undefined|null}`                 |
| a property write on a primitive                    | `TypeError`      | `Cannot set properties of {base} (setting '{key}')`          |
| a write to `undefined` or `null`, refused before the key is converted | `TypeError` | `Cannot set properties of {undefined|null}`     |
| ToPrimitive with no primitive to give              | `TypeError`      | `Cannot convert object to primitive value`                   |
| `instanceof` a non-callable                        | `TypeError`      | `Right-hand side of 'instanceof' is not callable`            |
| `instanceof` a function with a non-object prototype | `TypeError`     | `Function has non-object prototype in instanceof check`      |
| `Error.prototype.toString` on a primitive          | `TypeError`      | `Error.prototype.toString called on non-object`              |
| `xs.length = v` with a `v` that is not a uint32, or `apply` over an array-like whose `length` is 2^32 or more | `RangeError` | `Invalid array length`                     |
| `Object.keys` of `undefined` or `null`             | `TypeError`      | `Cannot convert undefined or null to object`                 |
| `Object(v)` or `hasOwnProperty` on a string primitive | `TypeError`  | `Cannot convert a primitive to an object`                     |
| `reduce` of an empty array with no initial value    | `TypeError`      | `Reduce of empty array with no initial value`                 |
| `sort` or `toSorted` with a comparator that is not a function | `TypeError` | `The comparison function must be either a function or undefined` |
| `with` at an index outside `[-len, len)`           | `RangeError`     | `Invalid index`                                               |
| a `push`, `unshift`, `splice`, `toSpliced`, `concat`, `flat`, or `flatMap` whose result would pass 2^53 - 1 elements | `TypeError` | `Array length exceeds 2**53 - 1` |
| `Number.prototype.{toString,valueOf,toFixed,toExponential,toPrecision,toLocaleString}` off a Number | `TypeError` | `Number.prototype.<name> requires that 'this' be a Number` |
| `Boolean.prototype.toString` off a Boolean         | `TypeError`      | `Boolean.prototype.toString requires that 'this' be a Boolean` |
| `Boolean.prototype.valueOf` off a Boolean          | `TypeError`      | `Boolean.prototype.valueOf requires that 'this' be a Boolean`  |
| `(1).toString(r)` with an `r` outside 2–36         | `RangeError`     | `toString() radix must be between 2 and 36`                   |
| `(1).toFixed(f)` with an `f` outside 0–100         | `RangeError`     | `toFixed() digits argument must be between 0 and 100`         |
| `(1).toExponential(f)` with an `f` outside 0–100   | `RangeError`     | `toExponential() argument must be between 0 and 100`          |
| `(1).toPrecision(p)` with a `p` outside 1–100      | `RangeError`     | `toPrecision() argument must be between 1 and 100`            |
| a write through an accessor with no setter         | `TypeError`      | `Cannot set property {key} of #<Object> which has only a getter` |
| a super write onto a receiver whose own property is an accessor | `TypeError` | `Cannot redefine property: {key}` |
| a class constructor called without `new`           | `TypeError`      | `Class constructor cannot be invoked without 'new'`           |
| `extends` something that is neither a constructor nor `null` | `TypeError` | `Class extends value {v} is not a constructor or null`   |
| a parent whose `prototype` is neither an object nor `null` | `TypeError` | `Class extends value does not have valid prototype property {p}` |
| `this` read, or a derived constructor finishing, before `super()` | `ReferenceError` | `Must call super constructor in derived class before accessing 'this' or returning from derived constructor` |
| `super()` a second time                            | `ReferenceError` | `Super constructor may only be called once`                   |
| `delete` of a `super` property                     | `ReferenceError` | `Unsupported reference to 'super'`                            |
| a derived constructor returning a non-`undefined` primitive | `TypeError` | `Derived constructors may only return object or undefined`   |
| `super` where no method is active                  | `SyntaxError`    | `'super' keyword unexpected here`                             |
| the parent of a derived class not a constructor    | `TypeError`      | `Super constructor null of anonymous class is not a constructor` |
| a private name not in scope                        | `SyntaxError`    | `Private field '#{name}' must be declared in an enclosing class` |
| a private read on an object without the element    | `TypeError`      | `Cannot read private member #{name} from an object whose class did not declare it` |
| a private write on an object without the element   | `TypeError`      | `Cannot write private member #{name} to an object whose class did not declare it` |
| a private method written                           | `TypeError`      | `Private method '#{name}' is not writable`                    |
| a private accessor read with no getter             | `TypeError`      | `'#{name}' was defined without a getter`                      |
| a private accessor written with no setter          | `TypeError`      | `'#{name}' was defined without a setter`                      |
| a private field initialized twice                  | `TypeError`      | `Cannot initialize #{name} twice on the same object`          |
| private methods stamped on an object twice         | `TypeError`      | `Cannot initialize private methods twice on the same object`  |
| `arguments.callee` read or written                 | `TypeError`      | `'caller', 'callee', and 'arguments' properties may not be accessed on strict mode functions or the arguments objects for calls to them` |
| a write to a non-writable data property            | `TypeError`      | `Cannot assign to read only property '{key}' of object '#<Object>'` |
| a write adding a key to a non-extensible object    | `TypeError`      | `Cannot add property {key}, object is not extensible`         |
| `delete` of a non-configurable key                 | `TypeError`      | `Cannot delete property '{key}' of #<Object>`                 |
| a refused `[[DefineOwnProperty]]`                  | `TypeError`      | `Cannot redefine property: {key}`                             |
| a definition adding a key to a non-extensible object | `TypeError`    | `Cannot define property {key}, object is not extensible`      |
| `Object.defineProperty` on a primitive             | `TypeError`      | `Object.defineProperty called on non-object`                  |
| `Object.defineProperties` on a primitive           | `TypeError`      | `Object.defineProperties called on non-object`                |
| a descriptor argument that is not an object        | `TypeError`      | `Property description must be an object: {v}`                 |
| a descriptor with both kinds of field              | `TypeError`      | `Invalid property descriptor. Cannot both specify accessors and a value or writable attribute` |
| a descriptor `get` that is neither callable nor `undefined` | `TypeError` | `Getter must be a function: {v}`                          |
| a descriptor `set` that is neither callable nor `undefined` | `TypeError` | `Setter must be a function: {v}`                          |
| a prototype that is neither an object nor `null`   | `TypeError`      | `Object prototype may only be an Object or null: {v}`         |
| `Object.setPrototypeOf` on `undefined` or `null`   | `TypeError`      | `Object.setPrototypeOf called on null or undefined`           |
| a prototype change on a non-extensible object      | `TypeError`      | `#<Object> is not extensible`                                 |
| a prototype change on `Object.prototype`           | `TypeError`      | `Immutable prototype object '#<Object>' cannot have their prototype set` |
| a prototype change that would make a cycle         | `TypeError`      | `Cyclic __proto__ value`                                      |
| `in` with a non-object right operand (`{key}` is `#x` for a brand check) | `TypeError` | `Cannot use 'in' operator to search for '{key}' in {v}` |
| `delete` of a bare identifier                      | `SyntaxError`    | `Delete of an unqualified identifier in strict mode.`         |
| `Function.prototype.toString` off a function       | `TypeError`      | `Function.prototype.toString requires that 'this' be a Function` |
| `Function.prototype.bind` off a function           | `TypeError`      | `Bind must be called on a function`                           |
| `Function.prototype.apply` off a function          | `TypeError`      | `Function.prototype.apply was called on {v}, which is not a function` |
| `apply`'s second argument a non-object             | `TypeError`      | `CreateListFromArrayLike called on non-object`                |
| `Function(...)` reached through an alias           | `TypeError`      | `Function constructor is out of scope`                        |
| GetIterator with no callable `@@iterator`          | `TypeError`      | `{v} is not iterable`                                         |
| an `@@iterator` that answers a primitive           | `TypeError`      | `Result of the Symbol.iterator method is not an object`       |
| a `next` or `return` that answers a primitive      | `TypeError`      | `Iterator result {v} is not an object`                        |
| an iterator's `next` off an iterator of its kind    | `TypeError`      | `next method called on incompatible receiver {v}`             |
| an `Iterator.from` wrapper's `return` off a wrapper | `TypeError`      | `return method called on incompatible receiver {v}`           |
| `Iterator` called without `new`                    | `TypeError`      | `Constructor Iterator requires 'new'`                         |
| `new Iterator()`, NewTarget being `Iterator` itself | `TypeError`      | `Abstract class Iterator not directly constructable`          |
| `Iterator.from` of a primitive that is not a String, or an `Iterator.prototype` method off an object | `TypeError` | `{method} called on non-object` |
| `Iterator.prototype.reduce` of an empty iterator with no initial value | `TypeError` | `Reduce of empty iterator with no initial value` |
| `take` or `drop` with a limit that is NaN, negative, or finite and past 2^53 - 1 | `RangeError` | `Iterator limit must be a non-negative number` |
| `includes` with a `skippedElements` that is not `undefined`, an integral Number, or an infinity (`TypeError`), or that is negative or finite and past 2^53 - 1 (`RangeError`) | either | `skippedElements must be a non-negative integer or Infinity` |
| `chunks` or `windows` with a size that is not an integral Number (`TypeError`) or is outside `[1, 2^32 - 1]` (`RangeError`) | either | `{chunkSize\|windowSize} must be an integer between 1 and 2**32 - 1` |
| `windows` with an `undersized` that is not `undefined`, `"only-full"`, or `"allow-partial"` | `TypeError` | `undersized must be "only-full" or "allow-partial"` |
| `Iterator.zip` or `zipKeyed` handed a primitive for its iterables, or among them | `TypeError` | `{Iterator.zip\|Iterator.zipKeyed} iterables is not an object`, `… iterable is not an object` |
| `Iterator.zip` or `zipKeyed` with options that are not `undefined` or an object, a `mode` that is not one of the three strings, or a `padding` that is neither `undefined` nor an object | `TypeError` | `options is not an object`, `mode must be "shortest", "longest", or "strict"`, `padding is not an object` |
| `Iterator.zip` or `zipKeyed` under `"strict"` when the iterators do not end in the same round | `TypeError` | `Iterator.zip: iterators have different lengths` |
| a `flatMap` mapper answering a primitive            | `TypeError`      | `Iterator.prototype.flatMap mapper result is not an object`   |
| an Iterator Helper's `next` or `return` while it is running | `TypeError` | `Generator is already running`                          |
| an object pattern destructuring `undefined` or `null` | `TypeError`   | `Cannot destructure '{v}' as it is {undefined\|null}.`        |
| `Object.fromEntries` over a non-object entry       | `TypeError`      | `Iterator value {v} is not an entry object`                   |
| a `.spread` reached outside a list                 | `SyntaxError`    | `Unexpected token '...'`                                      |
| a `.hole` reached outside an array literal         | `SyntaxError`    | `Unexpected token ','`                                        |
| `includes`, `startsWith`, or `endsWith` given a regular expression | `TypeError` | `First argument to String.prototype.{who} must not be a regular expression` |
| `replaceAll` given a regular expression without the `g` flag | `TypeError` | `String.prototype.replaceAll called with a non-global RegExp argument` |
| a `Temporal` constructor called without `new`       | `TypeError`      | `Constructor Temporal.{C} requires 'new'`                     |
| a `Temporal` member off an object of another kind   | `TypeError`      | `Temporal.{C}.prototype.{member} called on incompatible receiver {v}` |
| a `Temporal` argument that is neither a string nor an object, or a property bag naming none of the class's fields | `TypeError` | `Cannot convert {v} to a Temporal.{C}` |
| `with` handed a `Temporal` date or time, or an object with a `calendar` or `timeZone` | `TypeError` | `{v} is not a partial Temporal object` |
| `valueOf` on a `Temporal` instance                  | `TypeError`      | `Cannot convert a Temporal.{C} to a primitive value`          |
| `round` or `total` with no argument                 | `TypeError`      | `{smallestUnit\|unit} is required`                             |
| a required `Temporal` option that is absent         | `RangeError`     | `{key} is required`                                           |
| a `Temporal` option whose value is not one it accepts | `RangeError`   | `Invalid value for option {key}`                              |
| `Temporal` rounding options that do not fit together: a unit outside the operation's group, a `largestUnit` smaller than the `smallestUnit`, an increment that does not divide the next unit | `RangeError` | `Invalid rounding options` |
| a `Temporal` field that is a NaN or an infinity, or not integral where a duration needs it to be | `RangeError` | `{x} is not a finite number`, `{x} is not an integer` |
| a time or a duration out of range                   | `RangeError`     | `Invalid time`, `Invalid duration`                            |
| a string that is not the ISO 8601 form the operation reads | `RangeError` | `Invalid ISO 8601 string: {s}`                              |
| a duration with years, months, or weeks where no `relativeTo` says how long they are | `RangeError` | `A duration with years, months, or weeks needs a relativeTo` |
| a BigInt where a Number is wanted: unary `+`, ToNumber in a built-in | `TypeError` | `Cannot convert a BigInt value to a number`               |
| `new BigInt(…)`                                     | `TypeError`      | `BigInt is not a constructor`                                 |
| ToIndex of a value below 0 or above 2^53 - 1        | `RangeError`     | `Invalid index`                                               |
| a `BigInt.prototype` member off a receiver that is no BigInt | `TypeError` | `BigInt.prototype.{member} requires that 'this' be a BigInt` |
| ToBigInt of `undefined`, `null`, a Number, or a Symbol (`TypeError`), or of a String that is not a BigInt (`SyntaxError`) | either | `Cannot convert {v} to a BigInt` |
| `BigInt(x)` with a Number that is not an integer    | `RangeError`     | `The number {x} cannot be converted to a BigInt because it is not an integer` |
| an arithmetic, shift, or bitwise operator on a BigInt and a non-BigInt | `TypeError` | `Cannot mix BigInt and other types, use explicit conversions` |
| `>>>` on two BigInts                                | `TypeError`      | `BigInts have no unsigned right shift, use >> instead`        |
| a BigInt divided by, or its remainder by, `0n`      | `RangeError`     | `Division by zero`                                            |
| a BigInt raised to a negative exponent              | `RangeError`     | `Exponent must be non-negative`                               |
| a date property bag without a year, a day, or either spelling of the month | `TypeError` | `A required Temporal field is missing`             |
| weeks, days, or a time added to a `Temporal.PlainYearMonth` | `RangeError` | `A year-month takes only years and months`                 |
| a date that does not exist under `reject`, is outside the representable range, or whose month and month code disagree | `RangeError` | `Invalid date` |
| a `month` or `day` that is not positive, a `monthCode` or `offset` that is not well formed | `RangeError` | `Invalid value for field {name}` |
| a `monthCode` or `offset` that is not a String        | `TypeError`      | `{name} must be a string`                                     |
| a calendar that is neither a string nor a `Temporal` date (`TypeError`), or a string naming no calendar (`RangeError`) | either | `Cannot convert {v} to a calendar`, `Invalid calendar: {s}` |
| a time zone that is neither a string nor a `Temporal.ZonedDateTime` (`TypeError`), or a string naming no zone there is (`RangeError`) | either | `Cannot convert {v} to a time zone`, `Invalid time zone: {s}` |
| an exact time outside the representable instants    | `RangeError`     | `Invalid epoch nanoseconds`                                   |
| an `offset` that is not the time zone's, unless the `offset` option says to use, ignore, or overrule it | `RangeError` | `The offset does not match the time zone` |
| `until` or `since` in days or larger units between zoned date-times in different time zones | `RangeError` | `A difference in days or larger units needs both date-times in the same time zone` |
| days or a calendar unit added to a `Temporal.Instant` | `RangeError`   | `An instant takes only hours and smaller units`               |

The last two `SyntaxError`s are unreachable through the decoder, which
never places a spread or a hole outside the lists that iterate them;
they are stated as the placeholder rows they are. The other three stand
in for early errors the epic does not
check: they are raised where the construct is *used* rather than where
the script is parsed. `Object.prototype.toString`'s tags are not
messages and are not here.

`Tarski/Monad.lean` holds two more, for the two arms a reference the
evaluator handed out cannot reach. -/

namespace Tarski

open Js

/-- Whether a declaration form produces writable bindings. -/
def DeclKind.isMutable : DeclKind → Bool
  | .«let» => true
  | .«const» => false
  | .«var» => true

/-- One step of an update operator, applied to the number ToNumeric
gave. `++` and `--` are the two, and neither saturates: the arithmetic is
the library's binary64, so `Infinity++` is `Infinity`. -/
def UpdateOp.step : UpdateOp → Float → Float
  | .inc, x => x + 1.0
  | .dec, x => x - 1.0

/-- ToNumeric on a primitive (7.1.3): a BigInt is itself and everything
else is its ToNumber. One arm per constructor, so each reduces by its own
equation. -/
def toNumericPrim : JsVal → JsVal
  | .bigint i => .bigint i
  | .num x => .num x
  | .str s => .num (Number.stringToNumber s.toStringLossy)
  | .bool b => .num (if b then 1.0 else 0.0)
  | .undef => .num floatNaN
  | .null => .num 0.0

/-- The step on a numeric: a BigInt by `1n`, a Number by `1`. The last
arm is never reached from `toNumericPrim`'s answers. -/
def UpdateOp.stepNumeric (op : UpdateOp) : JsVal → JsVal
  | .bigint i => .bigint (match op with | .inc => i + 1 | .dec => i - 1)
  | .num x => .num (op.step x)
  | _ => .num floatNaN

/-- ToNumber on primitives. Not `JsVal.toNumber`, whose wrong-tag throw
is the prover refusing a coercion rather than JS performing one: here the
coercion is the semantics. An object never reaches this — ToPrimitive
runs first — and the `str` arm is the library's StringToNumber, so
`Number("0.1")` and the literal `0.1` are the same term. -/
def toNumberPrim : JsVal → Float
  | .num x => x
  | .bool b => if b then 1.0 else 0.0
  | .undef => floatNaN
  | .null => 0.0
  | .str s => Number.stringToNumber s.toStringLossy
  | .bigint _ => floatNaN

/-- ToString on primitives. An object never reaches this — ToPrimitive
runs first — and the number arm is the library's `Number::toString`.
`toPropertyKey` is this and then `JsString.toKey`, and so is the string
arm of `+`. -/
def toStringPrim : JsVal → JsString
  | .str s => s
  | .num x => Number.toDecimalString x
  | .bool b => if b then "true" else "false"
  | .undef => "undefined"
  | .null => "null"
  -- BigInt::toString has no suffix: the `n` is the literal's (#8).
  | .bigint i => toString i

/-- Whether a primitive is a string, which is what makes `+`
concatenation rather than addition. Not `JsVal.isStr`: the library owns
that namespace, and the evaluator may not grow it. -/
def isStrPrim : JsVal → Bool
  | .str _ => true
  | _ => false

/-- The refusal a symbol operand of a coercing operator raises. `+` with
a string on the other side is ToString and every other route into the
operators is ToNumeric, and V8 spells the two differently. -/
def symbolOperandRefusal (op : BinaryOp) (other : Value) : String :=
  match op, other with
  | .add, .prim p =>
    if isStrPrim p then "Cannot convert a Symbol value to a string"
    else "Cannot convert a Symbol value to a number"
  | _, _ => "Cannot convert a Symbol value to a number"

/-- ToBoolean, which is total and never calls user code, so it takes a
whole `Value`: every object is truthy. NaN is the one binary64 value
unequal to itself, which is how the number arm rejects it — the library
models `Number` by Lean's own `Float`, and neither it nor Lean names an
`isNaN` the arithmetic boundary would allow here. -/
def toBooleanPrim : Value → Bool
  | .prim (.num x) => !(x == 0.0) && x == x
  | .prim (.bool b) => b
  | .prim .undef => false
  | .prim .null => false
  | .prim (.str s) => !s.isEmpty
  | .prim (.bigint i) => i != 0
  | .obj _ => true
  | .sym _ => true

/-- Whether a short-circuiting operator goes on to its right operand,
given the value of its left: `&&` when that is truthy, `||` when it is
falsy, `??` when it is `null` or `undefined`. One test for the infix
operators and for the logical assignments, which make it on the target's
value before deciding whether to write at all. -/
def LogicalOp.takesRight : LogicalOp → Value → Bool
  | .and, l => toBooleanPrim l
  | .or, l => !toBooleanPrim l
  | .coalesce, .prim .undef => true
  | .coalesce, .prim .null => true
  | .coalesce, _ => false

/-- `===` on values: the library's test on primitives, reference identity
on objects, and `false` across the two. -/
def strictEqValue : Value → Value → Bool
  | .prim a, .prim b => JsVal.strictEq a b
  | .obj r₁, .obj r₂ => r₁ == r₂
  | .sym a, .sym b => a.id == b.id
  | .prim _, .obj _ => false
  | .prim _, .sym _ => false
  | .obj _, .prim _ => false
  | .obj _, .sym _ => false
  | .sym _, .prim _ => false
  | .sym _, .obj _ => false

/-- A Number against a primitive under `==`: IsLooselyEqual's rows with a
Number on one side, which is where every conversion among primitives
ends. A Number is IEEE equality, a String and a Boolean are their
ToNumber, and `undefined` and `null` are equal to no number — `null == 0`
is `false`, though ToNumber of `null` is 0. -/
def looseEqNum (x : Float) : JsVal → Bool
  | .num y => JsVal.strictEq (.num x) (.num y)
  | .str s => JsVal.strictEq (.num x) (.num (toNumberPrim (.str s)))
  | .bool b => JsVal.strictEq (.num x) (.num (toNumberPrim (.bool b)))
  | .undef => false
  | .null => false
  -- Step 13: the same mathematical value, compared exactly.
  | .bigint i => BigInt.equalsNumber i x

/-- IsLooselyEqual (7.2.13) on two primitives, where it is total and runs
no user code. `null` and `undefined` equal each other and nothing else; a
Boolean on either side is replaced by its ToNumber and the comparison
starts again, which lands in `looseEqNum`; a Number and a String compare
as numbers; a BigInt and a String compare as BigInts when the String is
one (StringToBigInt) and are unequal when it is not; and what is left is
two operands of one type, which is `===`. A BigInt against a Number is
`looseEqNum`'s last row. -/
def looseEqPrim : JsVal → JsVal → Bool
  | .undef, .null => true
  | .null, .undef => true
  | .bool b, r => looseEqNum (toNumberPrim (.bool b)) r
  | l, .bool b => looseEqNum (toNumberPrim (.bool b)) l
  | .num x, r => looseEqNum x r
  | l, .num y => looseEqNum y l
  | .bigint a, .str s => (BigInt.ofString? s.toStringLossy).elim false (a == ·)
  | .str s, .bigint b => (BigInt.ofString? s.toStringLossy).elim false (· == b)
  | l, r => JsVal.strictEq l r

/-- IsLooselyEqual on two values neither of which is an object: the
primitives' table, and for a Symbol identity — a Symbol is equal only to
itself, and against a String or a Number the answer is `false`, not the
TypeError its ToNumber would be. -/
def looseEqValue : Value → Value → Bool
  | .prim a, .prim b => looseEqPrim a b
  | l, r => strictEqValue l r

/-- SameValueZero (7.2.11): `===` but for NaN, which is equal to itself.
`Array.prototype.includes` is the one member that asks. -/
def sameValueZeroValue (a b : Value) : Bool :=
  strictEqValue a b || sameValueValue a b

/-- 2^53 - 1, the length past which `push`, `unshift`, `splice`,
`concat`, `flat`, and `flatMap` refuse to grow an array-like. -/
def maxArrayLength : Nat := 9007199254740991

/-- The clamp 23.1.3 repeats for `copyWithin`, `fill`, `includes`,
`indexOf`, `slice`, and `splice`: ToIntegerOrInfinity of the argument,
a negative counting back from the end and floored at 0, a non-negative
capped at the length. The **signs of the two infinities are read off the
float** rather than off `integerOrInfinity?`, which folds them both to
`none` — `-∞` is 0 and `+∞` is the length. `at` is the one member that
does *not* clamp, and writes its own arithmetic out. -/
def relativeIndex (x : Float) (len : Nat) : Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | some i =>
    if i < 0 then (if (len : Int) + i < 0 then 0 else ((len : Int) + i).toNat)
    else if (len : Int) ≤ i then len else i.toNat
  | none => if x < 0.0 then 0 else len

/-- Which of the seven callback members `visitElements` is running. Their
algorithms — 23.1.3.6, .29, .9, .10, .15, .21, .8 — differ only in what
they do with the call's result and in whether a hole is visited at all,
so they are one walk over this rather than seven walks. -/
inductive VisitKind where
  /-- `every`: stop at the first falsy result. -/
  | every
  /-- `some`: stop at the first truthy one. -/
  | some
  /-- `find`: answer the element, and visit a hole as `undefined`. -/
  | find
  /-- `findIndex`: answer the index, `-1` for none; visits a hole too. -/
  | findIndex
  /-- `forEach`: answer `undefined` whatever the results were. -/
  | forEach
  /-- `map`: define the result at the same index. -/
  | map
  /-- `filter`: define the element at a running index of its own. -/
  | filter
deriving Repr, DecidableEq, Inhabited

/-- What an eager `Iterator.prototype` method does with its callback's
answer. `forEach`, `some`, `every`, and `find` (27.1.4.7, .11, .3, .5)
are one walk that differs only here, as the `Array` four are one walk
over `VisitKind`. -/
inductive IterVisitKind where
  /-- `forEach`: run to the end and answer `undefined`. -/
  | forEach
  /-- `some`: stop, and close, at the first truthy answer. -/
  | some
  /-- `every`: stop, and close, at the first falsy one. -/
  | every
  /-- `find`: stop, and close, at the first truthy one, answering the value. -/
  | find
deriving Repr, DecidableEq, Inhabited

/-- `flat`'s depth (23.1.3.13 step 4). `none` is `+∞` — an unbounded
flatten — and a negative or `-∞` is 0, which copies. -/
def flatDepth (x : Float) : Option Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | none => if x < 0.0 then Option.some 0 else Option.none
  | Option.some i => if i ≤ 0 then Option.some 0 else Option.some i.toNat

/-- `lastIndexOf`'s starting index (23.1.3.20 steps 4–6), which is not
`relativeIndex`'s clamp: a non-negative `fromIndex` is capped at the last
element rather than at the length, a negative one that falls off the
front is `none` — the answer is -1 without a single element read — and so
is `-∞`. The signs of the infinities are read off the float, as
`relativeIndex` reads them. -/
def lastIndexStart (x : Float) (len : Nat) : Option Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | none => if x < 0.0 then none else some (len - 1)
  | some i =>
    if 0 ≤ i then some (min i.toNat (len - 1))
    else if (len : Int) + i < 0 then none
    else some ((len : Int) + i).toNat

/-- `splice`'s `deleteCount` (23.1.3.31 step 7.c), clamped into
`[0, room]` with no counting back from the end: a negative is 0 and `+∞`
is the whole tail. -/
def spliceDeleteCount (x : Float) (room : Nat) : Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | none => if x < 0.0 then 0 else room
  | some i => if i ≤ 0 then 0 else min i.toNat room

/-- `Array.prototype.with`'s index (23.1.3.39 steps 4–6): relative from
the end when negative, and `none` — the caller's `RangeError` — rather
than a clamp when it lands outside `[0, len)`, an infinity of either
sign included. -/
def withIndex (rel : Option Int) (len : Nat) : Option Nat :=
  match rel with
  | none => none
  | some i =>
    if 0 ≤ i then (if i < len then some i.toNat else none)
    else if (len : Int) + i < 0 then none
    else some ((len : Int) + i).toNat

/-- Whether a value is an object, as a `Bool` rather than a `match`:
`arraySpeciesCreate` and `spreadInto` each ask it to decide whether a
symbol-keyed read happens at all, and `partial_fixpoint`'s monotonicity
prover wants that decision flat rather than nested in a bind.

The shape is deliberate. A `match` on a monadic result inside another
`match`'s arm is what `split` cannot see through; a pure predicate ahead
of an `if` is what it can. -/
def isObjectValue : Value → Bool
  | .obj _ => true
  | _ => false

/-- ArraySpeciesCreate's step 4.b: a `null` **`@@species` read** is set to
`undefined`, so it falls through to ArrayCreate at step 5. A `null`
`constructor` never reaches this — step 4 runs only for an object, and
step 6's IsConstructor is what refuses `null` — which is why the mapping
belongs to the read rather than to the value. -/
def speciesOfRead : Value → Value
  | .prim .null => .prim .undef
  | v => v

/-- Whether a value is `undefined`, the other flat test the block wants
ahead of an `if` rather than inside a bind. -/
def isUndefValue : Value → Bool
  | .prim .undef => true
  | _ => false

/-- IsConcatSpreadable (23.1.3.2.1) once the `@@isConcatSpreadable` read
has happened: `undefined` defers to IsArray — the `isArray` argument —
and anything else is ToBoolean of itself. -/
def concatSpreadable (flag : Value) (isArray : Bool) : Bool :=
  match flag with
  | .prim .undef => isArray
  | v => toBooleanPrim v

/-- Which hint ToPrimitive was called with. `number` is what the
relations and the unary operators use; `string` is what `String(v)`,
`join`, and ToPropertyKey use; `default` is `+`'s, and OrdinaryToPrimitive
treats it exactly as `number` (7.1.1 step 2.d). The three differ only in
the order the two methods are tried in and in the string an
`@@toPrimitive` handler is handed. -/
inductive PrimHint where
  | number
  | string
  | «default»
deriving Repr, DecidableEq, Inhabited

/-- The two method names OrdinaryToPrimitive tries, in the hint's
order. `default` is `number`'s order, as 7.1.1 step 2.d has it. -/
def hintOrder : PrimHint → String × String
  | .number => ("valueOf", "toString")
  | .string => ("toString", "valueOf")
  | .«default» => ("valueOf", "toString")

/-- The hint as an `@@toPrimitive` handler is handed it. -/
def PrimHint.name : PrimHint → String
  | .number => "number"
  | .string => "string"
  | .«default» => "default"

/-- ToUint32 restricted to the values that are already one: an array
`length` and an `Array(n)` argument are integers in `[0, 2^32)` or a
`RangeError`, so nothing here wraps. The conversion is the library's
ToIntegerOrInfinity — every `Float`-to-`Nat` spelling is behind the
arithmetic boundary, and this is the sanctioned route — with integrality
and the range demanded here, so a fractional value and an infinity are
both `none`. Both zeros are `0`. -/
def uint32Of? (x : Float) : Option Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | some i =>
    if 0 ≤ i && i < 4294967296 && Number.FloatOps.tsIsInteger x then some i.toNat else none
  | none => none

/-- The index keys of something `length` long, as string values —
`Object.keys` of an array-like whose own properties are its indices. -/
def indexKeys (n : Nat) : List Value :=
  (List.range n).map (fun i => .prim (.str (Nat.repr i)))

/-- CreateDataProperty (7.3.5) on a reference: the definition
`JSON.parse`'s reviver performs, whose `false` the specification does not
report. -/
def createDataProperty (r : Ref) (key : Key) (v : Value) : EvalM Unit := do
  let o ← readObj r
  match o.applyDescriptor key (Property.ordinary v).toDescriptor with
  | some o' => writeObj r o'
  | none => pure ()

/-- `[[Delete]]` with its answer dropped, which is what 25.5.1.1 does to
a member the reviver replaced with `undefined`: a non-configurable one
simply stays. -/
def removeIfConfigurable (r : Ref) (key : Key) : EvalM Unit := do
  let o ← readObj r
  match o.getOwnProperty key with
  | some p => if p.configurable then writeObj r (o.remove key) else pure ()
  | none => pure ()

/-- `Symbol.keyFor`'s scan of `%SymbolRegistry%` (20.4.2.3): the key
whose value is this symbol, or `undefined`. A linear scan, the registry
being a dozen entries at most in any program this evaluator runs. -/
def registryKeyFor : List (Key × Property) → Symbol → Value
  | [], _ => .prim .undef
  | (k, p) :: rest, sy =>
    match k.str?, p.value? with
    | some text, some (.sym s) =>
      if s.id == sy.id then .prim (.str text) else registryKeyFor rest sy
    | _, _ => registryKeyFor rest sy

/-- A run of spaces, `JSON.stringify`'s gap from a numeric `space`. -/
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- `JSON.stringify`'s state, built once from its three arguments
(25.5.2 steps 4–6) and carried down the walk: a callable replacer, an
array replacer's PropertyList, and the indent one level costs. -/
structure JsonState where
  /-- The replacer, when it is callable. -/
  replacer : Option Value := none
  /-- An array replacer's keys; `none` is every enumerable own key. -/
  propertyList : Option (List String) := none
  /-- What one level of indentation adds; empty for the compact form. -/
  gap : String := ""
deriving Inhabited

/-- Whether a built-in has a `[[Construct]]`. `Math` is not a function at
all, so it is not here; a `String.prototype` method is a function and not
a constructor, so it is not either. -/
def NativeFn.constructs : NativeFn → Bool
  | .errorCtor _ => true
  | .stringCtor => true
  | .objectCtor => true
  | .arrayCtor => true
  | .numberCtor => true
  | .booleanCtor => true
  -- `Function` is a constructor in the specification, and test262's
  -- `isConstructor.js` asks; what it *does* is the decoder's refusal.
  | .functionCtor => true
  -- 20.4.1: `Symbol` has a `[[Construct]]`, so `isConstructor(Symbol)`
  -- is true and `class X extends Symbol` is well-formed; what it *does*
  -- is `constructNative`'s `TypeError`.
  | .symbolCtor => true
  | .aggregateErrorCtor => true
  -- 27.1.3.1: `Iterator` has a `[[Construct]]`, which is what lets a
  -- class extend it; a direct `new` is `constructNative`'s `TypeError`.
  | .iteratorCtor => true
  -- 21.2.1: `BigInt` has a `[[Construct]]` that refuses, as `Symbol`'s does.
  | .bigint .ctor => true
  | .temporal (.plainTime .ctor) | .temporal (.duration .ctor)
  | .temporal (.plainDate .ctor) | .temporal (.plainDateTime .ctor)
  | .temporal (.plainYearMonth .ctor) | .temporal (.plainMonthDay .ctor) => true
  | .temporal (.instant .ctor) | .temporal (.zonedDateTime .ctor) => true
  | _ => false

/-- `Number.prototype.toString`'s radix: ToIntegerOrInfinity of the
argument, accepted only in `[2, 36]`. NaN, an infinity, a negative, and 37
all answer `none`, which the caller reports as the `RangeError` —
ToIntegerOrInfinity's own zero and infinity are outside the range either
way, so neither needs a case of its own. -/
def radix? (x : Float) : Option Nat :=
  match Number.FloatOps.integerOrInfinity? x with
  | some i => if 2 ≤ i && i ≤ 36 then some i.toNat else none
  | none => none

/-- thisNumberValue: the `[[NumberData]]` of the receiver, which may be
the primitive itself or a wrapper around one. `who` names the method, so
the message says which one was called off a Number. -/
def thisNumberValue (who : String) (v : Value) : EvalM Float := do
  match v with
  | .prim (.num x) => pure x
  | .obj r =>
    match (← readObj r).kind with
    | .number x => pure x
    | _ => throwJsError .typeError s!"Number.prototype.{who} requires that 'this' be a Number"
  | _ => throwJsError .typeError s!"Number.prototype.{who} requires that 'this' be a Number"

/-- ThisBigIntValue (21.2.3.4.1): the BigInt itself or the
`[[BigIntData]]` of a wrapper around one. -/
def thisBigIntValue (who : String) (v : Value) : EvalM Int := do
  match v with
  | .prim (.bigint i) => pure i
  | .obj r =>
    match (← readObj r).kind with
    | .bigint i => pure i
    | _ => throwJsError .typeError s!"BigInt.prototype.{who} requires that 'this' be a BigInt"
  | _ => throwJsError .typeError s!"BigInt.prototype.{who} requires that 'this' be a BigInt"

/-- thisSymbolValue (20.4.3): the receiver's symbol, which is the symbol
itself or the `[[SymbolData]]` of a wrapper around one. -/
def thisSymbolValue (who : String) (v : Value) : EvalM Symbol := do
  match v with
  | .sym s => pure s
  | .obj r =>
    match (← readObj r).kind with
    | .symbol s => pure s
    | _ => throwJsError .typeError s!"Symbol.prototype.{who} requires that 'this' be a Symbol"
  | _ => throwJsError .typeError s!"Symbol.prototype.{who} requires that 'this' be a Symbol"

/-- thisStringValue (22.1.3.1): `[[StringData]]`, from the primitive or
from a wrapper around one — the twin of `thisNumberValue`, and the only
thing `toString` and `valueOf` accept. -/
def thisStringValue (who : String) (v : Value) : EvalM JsString := do
  match v with
  | .prim (.str s) => pure s
  | .obj r =>
    match (← readObj r).kind with
    | .string s => pure s
    | _ => throwJsError .typeError s!"String.prototype.{who} requires that 'this' be a String"
  | _ => throwJsError .typeError s!"String.prototype.{who} requires that 'this' be a String"

/-- thisBooleanValue, the mirror of `thisNumberValue`. -/
def thisBooleanValue (who : String) (v : Value) : EvalM Bool := do
  match v with
  | .prim (.bool b) => pure b
  | .obj r =>
    match (← readObj r).kind with
    | .boolean b => pure b
    | _ => throwJsError .typeError s!"Boolean.prototype.{who} requires that 'this' be a Boolean"
  | _ => throwJsError .typeError s!"Boolean.prototype.{who} requires that 'this' be a Boolean"

/-- The eight spellings `typeof` answers with. The library's
`TypeofResult` is a closed enum with no string in it, because a proof
compares tags; a script compares strings. -/
def typeofName : TypeofResult → String
  | .number => "number"
  | .string => "string"
  | .bigint => "bigint"
  | .boolean => "boolean"
  | .undefined => "undefined"
  | .object => "object"
  | .function => "function"
  | .symbol => "symbol"

/-- Apply a prefix operator to an operand ToPrimitive has already run
on. `not`, `typeof`, and `void` never coerce, so `evalExpr` answers them
before reaching here; the arms are still written out, because a total
function of the operator is easier to reason about than a partial one. -/
def applyUnary : UnaryOp → JsVal → Value
  | .neg, v => .prim (.num (-(toNumberPrim v)))
  | .plus, v => .prim (.num (toNumberPrim v))
  | .not, v => .prim (.bool (!toBooleanPrim (.prim v)))
  | .typeof, v => .prim (.str (typeofName v.typeof))
  | .void, _ => .prim .undef
  | .bitNot, v => .prim (.num (Number.FloatOps.tsBitNot (toNumberPrim v)))

/-- Apply a coercing infix operator to its two operands, both of which
ToPrimitive has already run on, left first. Two operators look at the
operands' types. `+` is concatenation when either side is a string and
addition otherwise. Each of the four relations is code-point string
order when *both* sides are strings and numeric otherwise, which is
IsLessThan's own split: `"10" < "9"` is true and `"a" < 1` is false,
the latter because ToNumber of `"a"` is NaN and every relation on a NaN
is false.
A string is a sequence of UTF-16 code units, so the four relations are
IsLessThan step 3 exactly — **code-unit** order, under which
`"\u{10000}" < "\uFFFF"` is true, where code-point order says the
opposite.
`%` is the library's `tsRem` — C `fmod`, not the IEEE remainder — `**` is
its `tsPow`, which is `Math.pow`'s definition too, the shifts and the
bitwise operators are its `tsShl` through `tsBitXor` over ToInt32 and
ToUint32, and the numeric relations are Lean's binary64 order, which is
the library's model of it, so a NaN operand answers `false` on all four. -/
def applyBinary : BinaryOp → JsVal → JsVal → Value
  | .add, l, r =>
    if isStrPrim l || isStrPrim r then .prim (.str (toStringPrim l ++ toStringPrim r))
    else .prim (.num (toNumberPrim l + toNumberPrim r))
  | .sub, l, r => .prim (.num (toNumberPrim l - toNumberPrim r))
  | .mul, l, r => .prim (.num (toNumberPrim l * toNumberPrim r))
  | .div, l, r => .prim (.num (toNumberPrim l / toNumberPrim r))
  | .rem, l, r => .prim (.num (Number.FloatOps.tsRem (toNumberPrim l) (toNumberPrim r)))
  -- `**` and `Math.pow` are one library definition.
  | .exponent, l, r =>
    .prim (.num (Number.FloatOps.tsPow (toNumberPrim l) (toNumberPrim r)))
  | .shl, l, r => .prim (.num (Number.FloatOps.tsShl (toNumberPrim l) (toNumberPrim r)))
  | .sar, l, r => .prim (.num (Number.FloatOps.tsSar (toNumberPrim l) (toNumberPrim r)))
  | .shr, l, r => .prim (.num (Number.FloatOps.tsShr (toNumberPrim l) (toNumberPrim r)))
  | .bitAnd, l, r => .prim (.num (Number.FloatOps.tsBitAnd (toNumberPrim l) (toNumberPrim r)))
  | .bitOr, l, r => .prim (.num (Number.FloatOps.tsBitOr (toNumberPrim l) (toNumberPrim r)))
  | .bitXor, l, r => .prim (.num (Number.FloatOps.tsBitXor (toNumberPrim l) (toNumberPrim r)))
  | .lt, l, r =>
    if isStrPrim l && isStrPrim r then .prim (.bool (decide (toStringPrim l < toStringPrim r)))
    else .prim (.bool (decide (toNumberPrim l < toNumberPrim r)))
  | .le, l, r =>
    if isStrPrim l && isStrPrim r then .prim (.bool (decide (toStringPrim l ≤ toStringPrim r)))
    else .prim (.bool (decide (toNumberPrim l ≤ toNumberPrim r)))
  | .gt, l, r =>
    if isStrPrim l && isStrPrim r then .prim (.bool (decide (toStringPrim r < toStringPrim l)))
    else .prim (.bool (decide (toNumberPrim r < toNumberPrim l)))
  | .ge, l, r =>
    if isStrPrim l && isStrPrim r then .prim (.bool (decide (toStringPrim r ≤ toStringPrim l)))
    else .prim (.bool (decide (toNumberPrim r ≤ toNumberPrim l)))
  | .strictEq, l, r => .prim (.bool (strictEqValue (.prim l) (.prim r)))
  | .strictNe, l, r => .prim (.bool (!strictEqValue (.prim l) (.prim r)))
  | .looseEq, l, r => .prim (.bool (looseEqPrim l r))
  | .looseNe, l, r => .prim (.bool (!looseEqPrim l r))
  -- `evalExpr` answers `instanceof` and `in` before reaching here, as it
  -- answers `!` and `typeof` before `applyUnary`. Unlike those, these two
  -- arms cannot state their operator's meaning — one walks a prototype
  -- chain and the other asks the heap for a key — so they state what is
  -- true of the primitives they would have been handed: neither is an
  -- instance of anything, and no primitive has a property.
  | .instanceof, _, _ => .prim (.bool false)
  | .«in», _, _ => .prim (.bool false)

/-! ## BigInt operands

`applyUnary` and `applyBinary` above are the Number and String rows and
are total. A BigInt operand can make an operator *refuse* — mixing it with
a Number, dividing by `0n`, a negative exponent, `>>>`, unary `+` — so its
rows are a second table that answers an `Except`, which `applyCoercing`
and the unary arm of `evalExpr` consult first whenever an operand is a
BigInt. Nothing about a program with no BigInt in it changes. -/

/-- An operator's refusal: the error and its message. -/
abbrev Refusal := ErrorKind × String

/-- Whether a primitive is a BigInt. -/
def isBigIntPrim : JsVal → Bool
  | .bigint _ => true
  | _ => false

/-- IsLessThan (7.2.12) with a BigInt on at least one side; `none` is
its `undefined`. Against a String the String is read as a BigInt, and one
that is not is unordered; against anything else the other side is its
ToNumber and the two compare as mathematical values, a NaN unordered. -/
def bigintLessThan? : JsVal → JsVal → Option Bool
  | .bigint a, .bigint b => some (decide (a < b))
  | .bigint a, .str s => (BigInt.ofString? s.toStringLossy).map fun b => decide (a < b)
  | .str s, .bigint b => (BigInt.ofString? s.toStringLossy).map fun a => decide (a < b)
  | .bigint a, r => (BigInt.compareNumber? a (toNumberPrim r)).map (· == .lt)
  | l, .bigint b => (BigInt.compareNumber? b (toNumberPrim l)).map (· == .gt)
  | _, _ => none

/-- An arithmetic, shift, or bitwise operator on two BigInts (6.1.6.2).
The other operators never reach here. -/
def bigintArith (op : BinaryOp) (a b : Int) : Except Refusal Value :=
  let ok (i : Int) : Except Refusal Value := .ok (.prim (.bigint i))
  match op with
  | .add => ok (a + b)
  | .sub => ok (a - b)
  | .mul => ok (a * b)
  | .div => (BigInt.divide? a b).elim (.error (.rangeError, "Division by zero")) ok
  | .rem => (BigInt.remainder? a b).elim (.error (.rangeError, "Division by zero")) ok
  | .exponent =>
    (BigInt.exponentiate? a b).elim (.error (.rangeError, "Exponent must be non-negative")) ok
  | .shl => ok (BigInt.leftShift a b)
  | .sar => ok (BigInt.signedRightShift a b)
  | .shr => .error (.typeError, "BigInts have no unsigned right shift, use >> instead")
  | .bitAnd => ok (BigInt.bitwiseAnd a b)
  | .bitOr => ok (BigInt.bitwiseOr a b)
  | .bitXor => ok (BigInt.bitwiseXor a b)
  | _ => .ok (.prim .undef)

/-- A coercing operator with a BigInt on at least one side. The four
relations never refuse. `+` is still concatenation when either side is a
String. Every other operator is ToNumeric on both sides, after which two
BigInts are `bigintArith` and a BigInt with a Number is the `TypeError`
(13.15.3 step 7) — whatever the Number came from, so `1n * "2"` refuses
too. -/
def bigintBinary (op : BinaryOp) (l r : JsVal) : Except Refusal Value :=
  let arith : Except Refusal Value :=
    match l, r with
    | .bigint a, .bigint b => bigintArith op a b
    | _, _ => .error (.typeError, "Cannot mix BigInt and other types, use explicit conversions")
  match op with
  | .lt => .ok (.prim (.bool (bigintLessThan? l r == some true)))
  | .gt => .ok (.prim (.bool (bigintLessThan? r l == some true)))
  | .le => .ok (.prim (.bool (bigintLessThan? r l == some false)))
  | .ge => .ok (.prim (.bool (bigintLessThan? l r == some false)))
  | .add => if isStrPrim l || isStrPrim r then .ok (applyBinary .add l r) else arith
  | .strictEq | .strictNe | .looseEq | .looseNe | .instanceof | .«in» =>
    .ok (applyBinary op l r)
  | _ => arith

/-- A coercing prefix operator on a BigInt: `-` and `~` are BigInt's own,
and unary `+` is ToNumber, which a BigInt refuses. -/
def bigintUnary (op : UnaryOp) (i : Int) : Except Refusal Value :=
  match op with
  | .neg => .ok (.prim (.bigint (-i)))
  | .bitNot => .ok (.prim (.bigint (BigInt.bitwiseNot i)))
  | .plus => .error (.typeError, "Cannot convert a BigInt value to a number")
  | _ => .ok (applyUnary op (.bigint i))

/-- A refusal raised, or the answer. -/
def liftRefusal : Except Refusal Value → EvalM Value
  | .ok v => pure v
  | .error (kind, message) => throwJsError kind message

/-- Whether a value is `undefined` or `null`, the two an object is never
loosely equal to and is not converted to find out. -/
def isNullish : Value → Bool
  | .prim .undef => true
  | .prim .null => true
  | _ => false

/-- The two strict-equality operators, which answer on whole values:
neither coerces, so an object operand is compared by identity and is
never handed to ToPrimitive. -/
def applyStrict : BinaryOp → Value → Value → Value
  | .strictNe, l, r => .prim (.bool (!strictEqValue l r))
  | _, l, r => .prim (.bool (strictEqValue l r))

/-- Whether a `continue` is this loop's. An unlabelled one always is —
the innermost loop catches it — and a labelled one is exactly when the
label is among those the loop was reached through. -/
def loopContinues (labels : List String) : Option String → Bool
  | none => true
  | some l => labels.contains l

/-- The `default` clause and everything after it, or nothing when there
is no `default`. Pure, and a search over syntax, so it is outside the
fixpoint block. -/
def dropUntilDefault : List SwitchCase → List SwitchCase
  | [] => []
  | c :: rest => if c.test.isNone then c :: rest else dropUntilDefault rest

/-- Put a reified completion back into the monad: the answer `attempt`
gave, resumed. -/
def liftCompletion : Except Completion (Option Value) → EvalM (Option Value)
  | .ok v => pure v
  | .error c => throwCompletion c

/-- `undefined`, the value `if` and `while` complete with when their body
produced none, a missing argument binds to, and a `return` without an
argument carries. Both statements start from it rather than from empty —
`eval("1; if (true) {}")` is `undefined`, not `1` — while a block that
runs nothing completes empty and leaves the previous value standing. -/
def undefValue : Value := .prim .undef

/-- An argument by position, `undefined` past the end — the `args[i]` of
every built-in's specification text. -/
def argAt (args : List Value) (i : Nat) : Value := args[i]?.getD undefValue

/-- The name an ordinary call's receiver is bound under. `this` is a
keyword, so no identifier can collide with it, and a binding in the scope
chain is exactly what the spec means by an environment record's
`[[ThisBindingStatus]]`. An arrow pushes no such binding, so `this`
inside one resolves outward like any other name.

It is one of **four reserved bindings**, the other three below. `%` and
`.` are not identifier characters and `this` is a keyword, so no source
name collides with any of them; an arrow sees all four lexically for
free, which is the whole of why an arrow in a constructor may call
`super()`. -/
def thisName : String := "this"

/-- `[[HomeObject]]`'s binding: the object `super.x` reads through,
pushed by a call to a function that has one. -/
def homeName : String := "%home"

/-- NewTarget's binding, spelled as the meta-property itself. Every
function that is not an arrow pushes one: `runConstructor` with the
NewTarget it was entered with, a plain call and a field initializer with
`undefined`, so that neither reads an enclosing constructor's through
its closure. `Expr.newTarget` and `super()` read it. -/
def newTargetName : String := "new.target"

/-- The running class constructor's own function object, which is what
`super()` reads the parent constructor off. -/
def activeFunctionName : String := "%function"

/-- The name an `arguments` object is bound under. Unlike the four
above it *is* a source name — `arguments` is an ordinary identifier that
a strict-mode function may not declare or assign, which is an early
error rather than anything checked here — so the binding is pushed only
when the function's own code spells it. -/
def argumentsName : String := "arguments"

/-- Whether a value is a function: an object with a `[[Call]]`. -/
def isCallable (v : Value) : EvalM Bool := do
  match v with
  | .prim _ => pure false
  | .sym _ => pure false
  | .obj r => pure (← readObj r).callable.isSome

/-- IsConstructor: whether `new` may be applied to a value. An ordinary
function and a class constructor may; an arrow and a method may not, and
neither may a built-in without a `[[Construct]]` of its own. `extends`
asks this of its heritage. -/
def isConstructor (v : Value) : EvalM Bool := do
  match v with
  | .prim _ => pure false
  | .sym _ => pure false
  | .obj r =>
    match (← readObj r).callable with
    | none => pure false
    | some (.native n) => pure n.constructs
    -- BoundFunctionCreate decided this once, from a target whose
    -- constructibility cannot change, so no walk is needed.
    | some (.bound b) => pure b.constructs
    | some (.closure c) =>
      match c.kind with
      | .ordinary => pure true
      | .classCtor _ _ => pure true
      | .arrow | .method => pure false

/-- `typeof`'s answer. The object case is the only one needing the heap,
which is why this is not `applyUnary`'s job. -/
def typeofValue (v : Value) : EvalM String := do
  match v with
  | .prim p => pure (typeofName p.typeof)
  | .sym _ => pure "symbol"
  | .obj r => pure (if (← readObj r).callable.isSome then "function" else "object")

mutual

/-- ContainsArguments (10.2.11 step 18 reads it through
CreateUnmappedArgumentsObject's guard) over this AST: whether a
function's own code spells the name `arguments` anywhere in its
parameters' initializers or its body.

It descends into an arrow — an arrow has no `arguments` of its own, so
one inside a function body is the function's — and into a class's
`extends` expression, which is evaluated where the class is written. It
stops at a `funcExpr`, a `funcDecl`, and every element of a class body,
each of which has an `arguments` of its own; an `arguments` in a field
initializer is an early error, which this epic does not check.

Pure and structural, so a call still reduces under `simp`. -/
def mentionsArgumentsExpr : Expr → Bool
  | .ident name => name == "arguments"
  | .numLit _ | .bigintLit _ | .strLit _ | .boolLit _ | .undefLit | .nullLit | .this
  | .newTarget => false
  | .unary _ operand => mentionsArgumentsExpr operand
  | .binary _ l r => mentionsArgumentsExpr l || mentionsArgumentsExpr r
  | .logical _ l r => mentionsArgumentsExpr l || mentionsArgumentsExpr r
  | .cond t c a =>
    mentionsArgumentsExpr t || mentionsArgumentsExpr c || mentionsArgumentsExpr a
  | .comma l r => mentionsArgumentsExpr l || mentionsArgumentsExpr r
  | .member object _ => mentionsArgumentsExpr object
  | .index object key => mentionsArgumentsExpr object || mentionsArgumentsExpr key
  | .privateMember object _ => mentionsArgumentsExpr object
  | .privateIn _ object => mentionsArgumentsExpr object
  | .superMember _ => false
  | .superIndex key => mentionsArgumentsExpr key
  | .superCall args => mentionsArgumentsExprs args
  | .call callee args => mentionsArgumentsExpr callee || mentionsArgumentsExprs args
  | .new callee args => mentionsArgumentsExpr callee || mentionsArgumentsExprs args
  | .arrayLit elements => mentionsArgumentsExprs elements
  | .objectLit props => mentionsArgumentsPropDefs props
  | .assignPattern p value =>
    mentionsArgumentsPattern p || mentionsArgumentsExpr value
  | .spread argument => mentionsArgumentsExpr argument
  | .hole => false
  | .unsupported _ => false
  | .template _ exprs => mentionsArgumentsExprs exprs
  | .taggedTemplate tag _ _ exprs =>
    mentionsArgumentsExpr tag || mentionsArgumentsExprs exprs
  -- A function of its own: its `arguments` is its own.
  | .funcExpr _ _ _ => false
  | .arrow params body => mentionsArgumentsParams params || mentionsArgumentsArrow body
  | .assign target value => mentionsArgumentsTarget target || mentionsArgumentsExpr value
  | .compoundAssign _ target value =>
    mentionsArgumentsTarget target || mentionsArgumentsExpr value
  | .logicalAssign _ target value =>
    mentionsArgumentsTarget target || mentionsArgumentsExpr value
  | .update _ _ target => mentionsArgumentsTarget target
  | .delete operand => mentionsArgumentsExpr operand
  | .classExpr cls => mentionsArgumentsClass cls

/-- A list of expressions; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsExprs : List Expr → Bool
  | [] => false
  | e :: rest => mentionsArgumentsExpr e || mentionsArgumentsExprs rest

/-- An object literal's members; see `mentionsArgumentsExpr`. A method's
body and parameters are not descended into — a method has an `arguments`
of its own — but its *key* is, because a computed key is evaluated where
the literal is written. -/
def mentionsArgumentsPropDefs : List PropDef → Bool
  | [] => false
  | .init key value :: rest =>
    mentionsArgumentsPropKey key || mentionsArgumentsExpr value
      || mentionsArgumentsPropDefs rest
  | .method _ key _ _ :: rest =>
    mentionsArgumentsPropKey key || mentionsArgumentsPropDefs rest
  | .proto value :: rest =>
    mentionsArgumentsExpr value || mentionsArgumentsPropDefs rest
  | .spread value :: rest =>
    mentionsArgumentsExpr value || mentionsArgumentsPropDefs rest

/-- An object literal member's key; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsPropKey : PropKey → Bool
  | .name _ => false
  | .computed e => mentionsArgumentsExpr e

/-- An assignment target; see `mentionsArgumentsExpr`. A bare
`arguments = 1` is an early error in strict mode, so the target's own
name is not what this is looking for — but its object expression is. -/
def mentionsArgumentsTarget : Target → Bool
  | .ident name => name == "arguments"
  | .member object _ => mentionsArgumentsExpr object
  | .index object key => mentionsArgumentsExpr object || mentionsArgumentsExpr key
  | .privateMember object _ => mentionsArgumentsExpr object
  | .superMember _ => false
  | .superIndex key => mentionsArgumentsExpr key

/-- An arrow's body; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsArrow : ArrowBody → Bool
  | .expr value => mentionsArgumentsExpr value
  | .block body => mentionsArgumentsStmts body

/-- A parameter list's targets and initializers; see
`mentionsArgumentsExpr`. -/
def mentionsArgumentsParams : List Param → Bool
  | [] => false
  | ⟨t, none, _⟩ :: rest => mentionsArgumentsPattern t || mentionsArgumentsParams rest
  | ⟨t, some d, _⟩ :: rest =>
    mentionsArgumentsPattern t || mentionsArgumentsExpr d || mentionsArgumentsParams rest

/-- A pattern's defaults, computed keys, and member leaves; see
`mentionsArgumentsExpr`. -/
def mentionsArgumentsPattern : Pattern → Bool
  | .target t => mentionsArgumentsTarget t
  | .array elements rest =>
    mentionsArgumentsElems elements || mentionsArgumentsPatternOpt rest
  | .object props rest =>
    mentionsArgumentsProps props ||
      (match rest with | none => false | some t => mentionsArgumentsTarget t)

/-- An `ArrayPattern`'s elements; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsElems : List (Option PatternElem) → Bool
  | [] => false
  | none :: rest => mentionsArgumentsElems rest
  | some ⟨t, none⟩ :: rest => mentionsArgumentsPattern t || mentionsArgumentsElems rest
  | some ⟨t, some d⟩ :: rest =>
    mentionsArgumentsPattern t || mentionsArgumentsExpr d || mentionsArgumentsElems rest

/-- An `ObjectPattern`'s properties; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsProps : List PatternProp → Bool
  | [] => false
  | ⟨k, t, none⟩ :: rest =>
    mentionsArgumentsPropKey k || mentionsArgumentsPattern t || mentionsArgumentsProps rest
  | ⟨k, t, some d⟩ :: rest =>
    mentionsArgumentsPropKey k || mentionsArgumentsPattern t || mentionsArgumentsExpr d ||
      mentionsArgumentsProps rest

/-- An `ArrayPattern`'s rest; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsPatternOpt : Option Pattern → Bool
  | none => false
  | some p => mentionsArgumentsPattern p

/-- A class's heritage; see `mentionsArgumentsExpr`. The elements are
not descended into: each has an `arguments` of its own. -/
def mentionsArgumentsClass : ClassDef → Bool
  | ⟨_, none, _⟩ => false
  | ⟨_, some e, _⟩ => mentionsArgumentsExpr e

/-- A statement list; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsStmts : List Stmt → Bool
  | [] => false
  | s :: rest => mentionsArgumentsStmt s || mentionsArgumentsStmts rest

/-- One statement; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsStmt : Stmt → Bool
  | .exprStmt value => mentionsArgumentsExpr value
  | .varDecl _ declarators => mentionsArgumentsDecls declarators
  -- A nested function declaration has an `arguments` of its own.
  | .funcDecl _ _ _ => false
  | .returnStmt none => false
  | .returnStmt (some e) => mentionsArgumentsExpr e
  | .ifStmt test consequent none => mentionsArgumentsExpr test || mentionsArgumentsStmt consequent
  | .ifStmt test consequent (some alternate) =>
    mentionsArgumentsExpr test || mentionsArgumentsStmt consequent ||
      mentionsArgumentsStmt alternate
  | .whileStmt test body => mentionsArgumentsExpr test || mentionsArgumentsStmt body
  | .doWhileStmt body test => mentionsArgumentsStmt body || mentionsArgumentsExpr test
  | .forStmt init none none body => mentionsArgumentsForInit init || mentionsArgumentsStmt body
  | .forStmt init (some t) none body =>
    mentionsArgumentsForInit init || mentionsArgumentsExpr t || mentionsArgumentsStmt body
  | .forStmt init none (some u) body =>
    mentionsArgumentsForInit init || mentionsArgumentsExpr u || mentionsArgumentsStmt body
  | .forStmt init (some t) (some u) body =>
    mentionsArgumentsForInit init || mentionsArgumentsExpr t || mentionsArgumentsExpr u ||
      mentionsArgumentsStmt body
  | .forInStmt (.decl _ p) right body =>
    mentionsArgumentsPattern p || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .forInStmt (.target t) right body =>
    mentionsArgumentsTarget t || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .forInStmt (.pattern p) right body =>
    mentionsArgumentsPattern p || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .forOfStmt (.decl _ p) right body =>
    mentionsArgumentsPattern p || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .forOfStmt (.target t) right body =>
    mentionsArgumentsTarget t || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .forOfStmt (.pattern p) right body =>
    mentionsArgumentsPattern p || mentionsArgumentsExpr right || mentionsArgumentsStmt body
  | .switchStmt discriminant cases =>
    mentionsArgumentsExpr discriminant || mentionsArgumentsCases cases
  | .empty => false
  | .block body => mentionsArgumentsStmts body
  | .throwStmt argument => mentionsArgumentsExpr argument
  | .tryStmt block none none => mentionsArgumentsStmts block
  | .tryStmt block (some ⟨p, handler⟩) none =>
    mentionsArgumentsStmts block || mentionsArgumentsPatternOpt p ||
      mentionsArgumentsStmts handler
  | .tryStmt block none (some finalizer) =>
    mentionsArgumentsStmts block || mentionsArgumentsStmts finalizer
  | .tryStmt block (some ⟨p, handler⟩) (some finalizer) =>
    mentionsArgumentsStmts block || mentionsArgumentsPatternOpt p ||
      mentionsArgumentsStmts handler || mentionsArgumentsStmts finalizer
  | .labeled _ body => mentionsArgumentsStmt body
  | .breakStmt _ | .continueStmt _ => false
  | .classDecl _ cls => mentionsArgumentsClass cls

/-- A `for` head; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsForInit : Option ForInit → Bool
  | none => false
  | some (.decl _ declarators) => mentionsArgumentsDecls declarators
  | some (.expr value) => mentionsArgumentsExpr value

/-- A declaration's targets and initializers; see
`mentionsArgumentsExpr`. -/
def mentionsArgumentsDecls : List Declarator → Bool
  | [] => false
  | ⟨t, none⟩ :: rest => mentionsArgumentsPattern t || mentionsArgumentsDecls rest
  | ⟨t, some e⟩ :: rest =>
    mentionsArgumentsPattern t || mentionsArgumentsExpr e || mentionsArgumentsDecls rest

/-- A `switch`'s clauses; see `mentionsArgumentsExpr`. -/
def mentionsArgumentsCases : List SwitchCase → Bool
  | [] => false
  | ⟨none, body⟩ :: rest => mentionsArgumentsStmts body || mentionsArgumentsCases rest
  | ⟨some e, body⟩ :: rest =>
    mentionsArgumentsExpr e || mentionsArgumentsStmts body || mentionsArgumentsCases rest

end

/-- ContainsArguments over a whole function: its parameters'
initializers and its body. `makeFunction` and `evalClass` compute it once
into `Closure.needsArguments`. -/
def mentionsArguments (params : List Param) (body : List Stmt) : Bool :=
  mentionsArgumentsParams params || mentionsArgumentsStmts body

/-- CreateUnmappedArgumentsObject (10.4.4.7), which is the only kind this
epic has: the epic is strict-mode only, and a strict function's
`arguments` does not alias its parameters, so writing `arguments[0]` does
not move `a` and writing `a` does not move `arguments[0]`.

`length` is the *argument* count, not the parameter count, and it is
writable and configurable but not enumerable; the indices are ordinary
data properties, as CreateDataProperty makes them; `callee` is a
non-enumerable, non-configurable accessor whose getter and setter are
both `%ThrowTypeError%`, the one object the realm holds for it.
`@@iterator` is `%Array.prototype.values%` itself (10.4.4.6 step 8), an
ordinary method property, so `[...arguments]` iterates the indices. -/
def makeArguments (args : List Value) : EvalM Value := do
  let r ← allocObj
    { proto := some objectProtoRef,
      kind := .arguments,
      properties :=
        (Key.str "length", Property.method (Value.ofNat args.length)) :: indexProps 0 args ++
          [(WellKnownSymbol.iterator.key, Property.method (.obj arrayValuesRef)),
           (Key.str "callee",
            { slot := .accessor { getter := some (.obj throwTypeErrorRef),
                                  setter := some (.obj throwTypeErrorRef) },
              enumerable := false, configurable := false })] }
  pure (.obj r)

/-- How a destructuring leaf is written. `.init` is
InitializeReferencedBinding on a cell an instantiation already
allocated — a `let`, a `const`, a parameter, a `catch` parameter, a
`for`-`of` declaration head; `.var` and `.assign` are PutValue, which is
`putIdent`, `setProp`, or `writePrivate` by the leaf's shape. -/
inductive BindMode where
  /-- InitializeReferencedBinding into an allocated cell. -/
  | init
  /-- PutValue into a `var`'s binding. -/
  | «var»
  /-- PutValue into an assignment target. -/
  | assign
deriving Repr, DecidableEq, Inhabited

/-- A leaf target's *reference*, evaluated before the value that will be
written to it. 13.15.5.4 and 13.15.5.5 evaluate an assignment pattern's
non-pattern target's reference before the property is read or the
iterator is stepped, which is observable when the object expression has
an effect.

Evaluating a reference is not converting its key. `target[key]` evaluates
`target` and `key` here, but ToPropertyKey on the key's value belongs to
PutValue, which comes after the source has been read — so a computed
leaf carries its key as a `Value` and `writeLeaf` converts it (#68). -/
inductive LeafRef where
  /-- An `Identifier` leaf. -/
  | ident (name : String)
  /-- A `MemberExpression` leaf with a static key, its base evaluated. -/
  | prop (base : Value) (key : Key)
  /-- A computed `MemberExpression` leaf: base and key both evaluated,
  the key not yet a property key. -/
  | propValue (base : Value) (key : Value)
  /-- A private-element leaf. -/
  | priv (base : Value) (name : String)
  /-- A `super` member leaf: the search starts at `parent`, the write
  goes to `receiver`. -/
  | superProp (parent : Option Ref) (receiver : Value) (key : Key)
  /-- A computed `super` member leaf, its key likewise unconverted. -/
  | superPropValue (parent : Option Ref) (receiver : Value) (key : Value)
deriving Repr, Inhabited

/-- CreateIterResultObject (7.4.14): an ordinary object with `value` and
then `done`, in that order, both ordinary data properties. -/
def createIterResult (v : Value) (done : Bool) : EvalM Value := do
  let r ← newObject
  modifyObj r (fun o =>
    (o.define "value" (Property.ordinary v)).define "done"
      (Property.ordinary (.prim (.bool done))))
  pure (.obj r)

/-- The tag `Object.prototype.toString` answers with, 20.1.3.6 steps
4–14 in the specification's order: an Array first, then anything
callable, then the internal-slot classes this slice has. -/
def builtinTag (o : Obj) : String :=
  if o.isArray then "Array"
  else if o.callable.isSome then "Function"
  else
    match o.kind with
    | .arguments => "Arguments"
    | .error => "Error"
    | .boolean _ => "Boolean"
    | .number _ => "Number"
    | .string _ => "String"
    -- 20.1.3.6's table has no `Symbol` row: a Symbol wrapper's
    -- `[object Symbol]` comes from `Symbol.prototype`'s
    -- `@@toStringTag`, which the step after this one reads.
    | _ => "Object"

/-- The NativeFunction form 20.2.3.5 allows for a function whose
`[[SourceText]]` is unavailable. The bridge keeps no source text — the
evaluator is handed an AST, not a script — so this is what every
function's `toString` answers, native, closure, and bound alike. -/
def functionSourceText (name : String) : String :=
  "function " ++ name ++ "() { [native code] }"

/-- A function's `name` as `Function.prototype.toString` reads it: the
own data property, and the empty string for anything else. It is the
stand-in for `[[InitialName]]`, which 20.2.3.5 reads without calling
anything, so this reads the property list rather than going through
`getProp`. `bind`, whose step 12 *is* a `Get`, does not use it. -/
def nameOf (v : Value) : EvalM String := do
  match v with
  | .prim _ => pure ""
  | .sym _ => pure ""
  | .obj r =>
    match (← readObj r).getOwn "name" with
    | some (.prim (.str s)) => pure s.toStringLossy
    | _ => pure ""

/-- The refusal a property reference makes of a `null` or `undefined`
base when it is read, for the sites that hold the key still as a *value*.
GetValue (6.2.5.5) runs ToObject on the base before ToPropertyKey on the
key, so a base that is refused is refused with the key unconverted — its
`toString` never runs — which is why the message cannot name the key as
`getProp`'s does. Every other base passes, and the caller converts the
key and reads.

Outside the fixpoint block: it only throws. -/
def requireReadableBase (base : Value) : EvalM Unit :=
  match base with
  | .prim .undef => throwJsError .typeError "Cannot read properties of undefined"
  | .prim .null => throwJsError .typeError "Cannot read properties of null"
  | _ => pure ()

/-- `requireReadableBase`'s counterpart for a plain assignment to a
computed member. PutValue (6.2.5.6) runs ToObject on the base before
ToPropertyKey on the key, and both after the right side has been
evaluated, so `null[k] = f()` runs `f` and then refuses the base with
`k` unconverted. Every other base passes on to `setProp`, which names the
key in what it refuses.

Outside the fixpoint block: it only throws. -/
def requireWritableBase (base : Value) : EvalM Unit :=
  match base with
  | .prim .undef => throwJsError .typeError "Cannot set properties of undefined"
  | .prim .null => throwJsError .typeError "Cannot set properties of null"
  | _ => pure ()

/-- ToObject (7.1.18) on a value, shared by the `Object` natives and by
`Object.prototype`'s methods. A Number, a Boolean, or a String gets a
fresh wrapper; a bigint is still the refusal lakatos-ts/lakatos#392 removes.

Outside the fixpoint block: it allocates and it throws, but it cannot
reach user code. -/
def toObjectValue (v : Value) : EvalM Ref :=
  match v with
  | .prim .undef => throwJsError .typeError "Cannot convert undefined or null to object"
  | .prim .null => throwJsError .typeError "Cannot convert undefined or null to object"
  | .obj r => pure r
  | .prim (.num x) => allocObj { proto := some numberProtoRef, kind := .number x }
  | .prim (.bool b) => allocObj { proto := some booleanProtoRef, kind := .boolean b }
  | .sym s => allocObj { proto := some symbolProtoRef, kind := .symbol s }
  | .prim (.str s) => allocObj (Obj.stringWrapper (some stringProtoRef) s)
  | .prim (.bigint i) => allocObj { proto := some bigintProtoRef, kind := .bigint i }

/-- ArrayCreate (10.4.2.2), with the `RangeError` its step 1 raises.
`newArrayOfLength` has no such check — `Array(n)` makes its own, through
`uint32Of?` — so the check is here, where every species allocation and
every result built by this surface goes through it. -/
def arrayCreate (len : Nat) : EvalM Value := do
  if 4294967296 ≤ len then throwJsError .rangeError "Invalid array length"
  else newArrayOfLength len

/-- The callback check the seven iteration members and `flatMap` make
**before** any element is read, so that `[].every(1)` still throws. -/
def requireCallable (v : Value) : EvalM Unit := do
  if ← isCallable v then pure () else throwJsError .typeError "not a function"

/-- `sort`'s and `toSorted`'s comparator (23.1.3.30 step 1, 23.1.3.35
step 1): `undefined` is none, a callable is itself, and anything else
is the refusal — made **first**, ahead of ToObject, so that
`Array.prototype.sort.call(undefined, 1)` is this refusal and not the
one ToObject would make. -/
def sortComparator (v : Value) : EvalM (Option Value) := do
  match v with
  | .prim .undef => pure none
  | v => do
    let callable ← isCallable v
    if callable then pure (some v)
    else
      throwJsError .typeError
        "The comparison function must be either a function or undefined"

/-- `[[Delete]]` (10.1.10) behind the `delete` operator, with the
strict-mode `TypeError` at the one refusal: a non-configurable own
property. A key that is not there is `true`, and so is every primitive
base but a string's own `length` or index, which are non-configurable
own properties of the String exotic object. An array's `length` is one
too. Deleting an array element leaves the length alone — the result is a
hole. -/
def deleteProp (base : Value) (key : Key) : EvalM Bool :=
  match base with
  | .prim .undef =>
    throwJsError .typeError s!"Cannot read properties of undefined (reading '{key}')"
  | .prim .null =>
    throwJsError .typeError s!"Cannot read properties of null (reading '{key}')"
  | .prim (.str s) =>
    if key == Key.str "length" || (key.arrayIndex?.any (fun i => i < s.length)) then
      throwJsError .typeError s!"Cannot delete property '{key}' of #<Object>"
    else pure true
  | .prim _ => pure true
  | .sym _ => pure true
  | .obj r => do
    let o ← readObj r
    match o.ownProperty key with
    | none => pure true
    | some p =>
      if p.configurable then do
        writeObj r (o.remove key)
        pure true
      else throwJsError .typeError s!"Cannot delete property '{key}' of #<Object>"

/-- FromPropertyDescriptor (6.2.6.4): the object
`Object.getOwnPropertyDescriptor` answers, whose keys are in the
specification's order — `value`, `writable` or `get`, `set`, then
`enumerable` and `configurable` — each an ordinary data property. -/
def fromProperty (p : Property) : EvalM Value := do
  let r ← newObject
  match p.slot with
  | .data v w =>
    modifyObj r (fun o =>
      (o.define "value" (Property.ordinary v)).define "writable"
        (Property.ordinary (.prim (.bool w))))
  | .accessor a =>
    modifyObj r (fun o =>
      (o.define "get" (Property.ordinary (a.getter.getD (.prim .undef)))).define "set"
        (Property.ordinary (a.setter.getD (.prim .undef))))
  modifyObj r (fun o =>
    (o.define "enumerable" (Property.ordinary (.prim (.bool p.enumerable)))).define "configurable"
      (Property.ordinary (.prim (.bool p.configurable))))
  pure (.obj r)

/-- Allocate a function object, in the order the specification builds
one: OrdinaryFunctionCreate sets `length`, SetFunctionName sets `name`,
and MakeConstructor sets `prototype`, so
`Object.getOwnPropertyNames(function f(a) {})` is
`["length", "name", "prototype"]`.

`length` is ExpectedArgumentCount — the parameters before the first
default. It and `name` are non-writable, non-enumerable, and configurable,
which is what makes `f.name = "x"` a strict-mode refusal while
`Object.defineProperty(f, "name", …)` succeeds. An ordinary function also
gets a fresh `prototype` object whose `constructor` points back at it,
which is what `new` links an instance to; that property is writable and
nothing else, and the object is created against `Object.prototype` like
any other. An arrow gets neither, because it cannot be constructed. The
function object's own `[[Prototype]]` is `Function.prototype`.

The `name` is NamedEvaluation's: `evalNamed` hands the binding's
spelling down, and an anonymous function reached any other way is named
`""`. -/
def makeFunction (c : Closure) (name : String) : EvalM Value := do
  -- Every function but an arrow gets `needsArguments` computed from its
  -- own text here, once, rather than at each call.
  let needsArguments :=
    match c.kind with
    | .arrow => false
    | _ => mentionsArguments c.params c.body
  let f ← allocObj
    { proto := some functionProtoRef,
      callable := some (.closure { c with needsArguments }),
      properties :=
        [ ("length", Property.attribute (Value.ofNat (expectedArgumentCount c.params))),
          ("name", Property.attribute (.prim (.str name))) ] }
  match c.kind with
  -- A method has no `prototype` because it cannot be constructed, and a
  -- class constructor's is built by `evalClass`, which needs the object
  -- before the closure that names it exists.
  | .arrow | .method | .classCtor _ _ => pure (.obj f)
  | .ordinary => do
    let proto ← newObject
    modifyObj proto (fun o => o.define "constructor" (Property.method (.obj f)))
    modifyObj f (fun o => o.define "prototype" (Property.functionPrototype (.obj proto)))
    pure (.obj f)

/-- FunctionDeclarationInstantiation step 21: a mutable, *uninitialized*
cell per parameter name, pushed in order. The cells exist before any
initializer runs, which is what puts a parameter in its own temporal
dead zone — `function f(a = b, b = 1) {}` called with no arguments reads
`b` before initialization — and what lets a default read a parameter to
its left. `initParams` is the step that fills them; the two are separate
because filling one may run user code and allocating cannot. Duplicate
parameter names are a strict-mode early error, so nothing deduplicates
here. -/
def allocNames (env : Env) (mutable : Bool) : List String → EvalM Env
  | [] => pure env
  | n :: rest => do
    let r ← allocCell { mutable }
    allocNames ((n, r) :: env) mutable rest

/-- A cell per parameter-bound name; see `allocNames`. A pattern
parameter's leaves are names like any other. -/
def allocParams (env : Env) (ps : List Param) : EvalM Env :=
  allocNames env true (Param.names ps)

/-- Pass one of block instantiation: a cell per declared name, holding
nothing. A `let` or `const` cell stays uninitialized until its declarator
runs, which is the temporal dead zone; a function declaration's is filled
in by pass two. -/
def hoistDeclarators (env : Env) (mutable : Bool) (ds : List Declarator) : EvalM Env :=
  allocNames env mutable (ds.flatMap (·.target.boundNames))

mutual

/-- VarDeclaredNames (8.2.5) over what this AST has: every name a `var`
declares anywhere inside a function body or script, in source order. It
descends through blocks, both loops, a `switch`'s clauses, and a `try`'s
three parts, because none of those is a variable scope; it stops at a
function declaration and at every expression, because a nested function's
`var`s are its own. Pure and structural, so `evalProgram` and
`callFunction` still reduce under `simp`. -/
def varNames : List Stmt → List String
  | [] => []
  | s :: rest => varNamesStmt s ++ varNames rest

/-- One statement's VarDeclaredNames; see `varNames`. -/
def varNamesStmt : Stmt → List String
  | .varDecl .«var» declarators => declarators.flatMap (·.target.boundNames)
  | .block body => varNames body
  | .ifStmt _ consequent none => varNamesStmt consequent
  | .ifStmt _ consequent (some alternate) => varNamesStmt consequent ++ varNamesStmt alternate
  | .whileStmt _ body => varNamesStmt body
  | .doWhileStmt body _ => varNamesStmt body
  | .forStmt (some (.decl .«var» declarators)) _ _ body =>
    declarators.flatMap (·.target.boundNames) ++ varNamesStmt body
  | .forStmt _ _ _ body => varNamesStmt body
  -- A `for`-`in` head declares a `var` exactly as a `for` head does; a
  -- `let`, a `const`, and an assignment target declare nothing.
  | .forInStmt (.decl .«var» p) _ body => p.boundNames ++ varNamesStmt body
  | .forInStmt _ _ body => varNamesStmt body
  | .forOfStmt (.decl .«var» p) _ body => p.boundNames ++ varNamesStmt body
  | .forOfStmt _ _ body => varNamesStmt body
  | .switchStmt _ cases => varNamesCases cases
  | .tryStmt block none none => varNames block
  | .tryStmt block (some ⟨_, handler⟩) none => varNames block ++ varNames handler
  | .tryStmt block none (some finalizer) => varNames block ++ varNames finalizer
  | .tryStmt block (some ⟨_, handler⟩) (some finalizer) =>
    varNames block ++ varNames handler ++ varNames finalizer
  | .labeled _ body => varNamesStmt body
  | _ => []

/-- A `switch`'s clauses' VarDeclaredNames, in source order. -/
def varNamesCases : List SwitchCase → List String
  | [] => []
  | ⟨_, body⟩ :: rest => varNames body ++ varNamesCases rest

end

/-- VarDeclaredNames instantiated: a cell per name, holding `undefined`
rather than nothing, which is the whole of why a `var` has no dead zone.
`skip` is what is already bound and must stay bound — a function's
parameters (10.2.11 step 27) and the global environment's own names
(16.1.7 step 17) — so `function f(a) { var a; }` keeps the argument and
`var Error;` at top level leaves `Error` where it was. A name already
handled by this pass joins `skip`, so `var x = 1; var x = 2;` allocates
one cell. -/
def hoistVars (env : Env) (skip : List String) : List String → EvalM Env
  | [] => pure env
  | n :: rest =>
    if skip.contains n then hoistVars env skip rest
    else do
      let r ← allocCell { mutable := true, value := some undefValue }
      hoistVars ((n, r) :: env) (n :: skip) rest

/-- FunctionDeclarationInstantiation step 28, the branch a parameter
list *with* an initializer takes: the `var`s get a scope of their own,
on top of the parameters', and a name that is also a parameter starts
from that parameter's current value rather than from `undefined`. The
copy is what makes the separate scope observable without `eval` — in
`function f(g = () => a, a = 1) { var a = 2; return g(); }` the closure
the default made keeps the parameter's cell, so `f()` is 1 while the
body's `a` ends at 2. `params` is the parameter names, `seen` the names
this pass has already given a cell, so `var x; var x;` allocates one. -/
def hoistVarsFrom (env : Env) (params : List String) (seen : List String) :
    List String → EvalM Env
  | [] => pure env
  | n :: rest =>
    if seen.contains n then hoistVarsFrom env params seen rest
    else do
      let v ←
        if params.contains n then
          match Env.lookup env n with
          | some r => pure ((← getCell r).value.getD undefValue)
          | none => pure undefValue
        else pure undefValue
      let r ← allocCell { mutable := true, value := some v }
      hoistVarsFrom ((n, r) :: env) params (n :: seen) rest

/-- Point a name at another cell, innermost binding first. Replacing
rather than pushing is what keeps a scope chain the same length across a
loop's iterations, so a thousand-iteration loop does not leave a
thousand shadowed copies for `Env.lookup` to walk. -/
def Env.rebind : Env → String → CellRef → Env
  | [], _, _ => []
  | (n, r) :: rest, name, fresh =>
    if n == name then (name, fresh) :: rest else (n, r) :: Env.rebind rest name fresh

/-- CreatePerIterationEnvironment (14.7.4.4): a fresh cell per name,
holding what the current one holds, with every other binding left alone.
A `for`'s `let` head is copied this way before the first test and again
after each body, so a closure the body made keeps that iteration's cell
while the update writes the next iteration's. A name still in its dead
zone copies as one — the cell is fresh and holds nothing. -/
def copyBindings (env : Env) : List String → EvalM Env
  | [] => pure env
  | n :: rest => do
    let c ← match Env.lookup env n with
      | some r => getCell r
      | none => pure { mutable := true, value := none }
    let fresh ← allocCell c
    copyBindings (Env.rebind env n fresh) rest

/-- Pass one over a statement list's direct statements. Nested blocks are
not descended into: each has its own scope and instantiates itself. A
`var` is not a block's — `hoistVars` gave it a cell in the enclosing
function or script — so it is skipped here. -/
def hoistNames (env : Env) : List Stmt → EvalM Env
  | [] => pure env
  | s :: rest => do
    let env' ← match s with
      | .varDecl .«var» _ => pure env
      | .varDecl kind declarators => hoistDeclarators env kind.isMutable declarators
      | .funcDecl name _ _ => do
        let r ← allocCell { mutable := true }
        pure ((name, r) :: env)
      -- A class declaration hoists like a `let`: the cell exists from
      -- here and holds nothing until the declaration runs.
      | .classDecl name _ => do
        let r ← allocCell { mutable := true }
        pure ((name, r) :: env)
      | _ => pure env
    hoistNames env' rest

/-- Pass two: every function declaration's object, built in the finished
environment and stored in the cell pass one allocated. Building them all
against the same environment is what lets two declarations call each
other, and what lets one be called above its own text. -/
def initFunctions (env : Env) : List Stmt → EvalM Unit
  | [] => pure ()
  | s :: rest => do
    match s with
    | .funcDecl name params body => do
      let f ← makeFunction { params, body, env, kind := .ordinary } name
      match Env.lookup env name with
      | some r => initCell r f
      | none => pure ()
    | _ => pure ()
    initFunctions env rest

/-- BlockDeclarationInstantiation over what this slice declares. Run
before a statement list's first statement, and the only thing that grows
an environment — which is why `evalStmt` does not answer one. -/
def instantiateBlock (env : Env) (body : List Stmt) : EvalM Env := do
  let env' ← hoistNames env body
  initFunctions env' body
  pure env'

/-- PutValue to an identifier reference: the dead-zone read, the `const`
refusal, and the write. One definition rather than three copies, because
plain assignment, compound assignment, and `++` all write the same way
and differ only in what they wrote. It needs no user code, so it lives
outside the fixpoint block. -/
def putIdent (env : Env) (name : String) (v : Value) : EvalM Unit :=
  match Env.lookup env name with
  | some r => do
    let cell ← getCell r
    match cell.value with
    | none =>
      throwJsError .referenceError s!"Cannot access '{name}' before initialization"
    | some _ =>
      if cell.mutable then writeCell r v
      else throwJsError .typeError "Assignment to constant variable."
  | none => throwJsError .referenceError s!"{name} is not defined"

/-- Resolve a private name's spelling to the cell that *is* the name.
The cell is bound under `"#" ++ name` in the class's scope, so an
unbound spelling is a use outside every class that declares it — an
early error in the specification, reported here as a `SyntaxError` at
the point of use, early errors being outside this epic. -/
def privateName (env : Env) (name : String) : EvalM PrivateName :=
  match Env.lookup env ("#" ++ name) with
  | some r => pure r
  | none =>
    throwJsError .syntaxError
      s!"Private field '#{name}' must be declared in an enclosing class"

/-- PrivateFieldAdd and PrivateMethodOrAccessorAdd: the element must not
already be there. It can be, through the return-override trick, and the
specification makes that a `TypeError` rather than a second element of
one name. -/
def addPrivateElement (target : Ref) (name : String) (k : PrivateName) (e : PrivateElement) :
    EvalM Unit := do
  match (← readObj target).getPrivate k with
  | some _ => throwJsError .typeError s!"Cannot initialize #{name} twice on the same object"
  | none => modifyObj target (fun o => o.addPrivate k e)

/-- One immutable cell per `#name` the class declares, pushed under the
spelling `"#name"`. The cell's *reference* is the Private Name; its
contents are never read, so it holds `undefined`. -/
def bindPrivateNames (env : Env) : List String → EvalM Env
  | [] => pure env
  | n :: rest => do
    let r ← allocCell { mutable := false, value := some undefValue }
    bindPrivateNames (("#" ++ n, r) :: env) rest

/-- A getter and a setter of one private name are one accessor element:
`e` joins the list, merging into an accessor already there. Anything
else of the same name is an early error the epic does not check; `e`'s
halves win. -/
def mergePrivate (k : PrivateName) (e : PrivateElement)
    (l : List (PrivateName × PrivateElement)) : List (PrivateName × PrivateElement) :=
  match privateGet l k, e with
  | none, _ => (k, e) :: l
  | some (.accessor g' s'), .accessor g s =>
    privateSet l k (.accessor (match g with | some _ => g | none => g')
      (match s with | some _ => s | none => s'))
  | some _, _ => privateSet l k e

/-- MethodDefinitionEvaluation over a class body. A public method,
getter, or setter goes on its home object — the prototype for an
instance element, the constructor for a `static` one — as a
non-enumerable, configurable property, a getter and a setter of one
name merging into one accessor. A private one is an element rather than
a property: a static one goes on the constructor here, and an instance
one into the answered list that becomes `[[PrivateMethods]]`, a getter
and a setter of one name merging the same way in either case. Each
function's `name` is the key for a method and `"get x"` or `"set x"` for
an accessor half, `#` and all. Constructors and fields are not here: the
first is the closure `evalClass` built, the second runs per instance.

Outside the fixpoint block, like `instantiateBlock` and `initFunctions`
and for the same reason: a method's body is closed over here, never run,
so nothing this does can reach user code. -/
def defineMethods (env : Env) (F proto : Ref) :
    List ClassElement → EvalM (List (PrivateName × PrivateElement))
  | [] => pure []
  | .method kind isStatic (.«public» name) params body :: rest => do
    let target := if isStatic then F else proto
    let fname := match kind with
      | .method => name
      | .getter => "get " ++ name
      | .setter => "set " ++ name
    let f ← makeFunction { params, body, env, kind := .method, homeObject := some target } fname
    modifyObj target (fun o =>
      match kind with
      | .method => o.define name (Property.method f)
      | .getter => o.defineAccessorHalf name (some f) none false true
      | .setter => o.defineAccessorHalf name none (some f) false true)
    defineMethods env F proto rest
  | .method kind isStatic (.«private» name) params body :: rest => do
    let target := if isStatic then F else proto
    let fname := match kind with
      | .method => "#" ++ name
      | .getter => "get #" ++ name
      | .setter => "set #" ++ name
    let f ← makeFunction { params, body, env, kind := .method, homeObject := some target } fname
    let k ← privateName env name
    let element : PrivateElement := match kind with
      | .method => .method f
      | .getter => .accessor (some f) none
      | .setter => .accessor none (some f)
    if isStatic then
      -- The constructor is fresh, so only this body's own elements are there.
      modifyObj F (fun o => { o with privates := mergePrivate k element o.privates })
      defineMethods env F proto rest
    else
      pure (mergePrivate k element (← defineMethods env F proto rest))
  | _ :: rest => defineMethods env F proto rest

/-- GetTemplateObject (13.2.8.4). The realm's `[[TemplateMap]]` is
`%TemplateMap%`, an object whose own keys are the decoder's site numbers,
so one site evaluated twice hands its tag the *identical* object and two
sites with the same text do not. The template object is an array of the
cooked strings — `undefined` where the cooked value is absent — carrying
the raw strings as `raw`, a non-writable, non-enumerable, non-configurable
property; both arrays are frozen, as steps 12 and 15 have them, so a
write to either is the strict-mode `TypeError` a frozen write is.

Outside the fixpoint block with `makeFunction`: it only touches the
heap, and nothing it does can reach user code. -/
def getTemplateObject (site : Nat) (strings : List TemplateString) : EvalM Value := do
  let key := Nat.repr site
  match (← readObj templateMapRef).getOwn key with
  | some t => pure t
  | none => do
    let raw ← allocObj ((Obj.array (some arrayProtoRef)
      (strings.map (fun s => Value.prim (.str s.raw)))).setIntegrity true)
    let t ← allocObj ((Obj.array (some arrayProtoRef)
      (strings.map (fun s =>
        match s.cooked with
        | some c => Value.prim (.str c)
        | none => undefValue))).define "raw" (Property.constant (.obj raw)) |>.setIntegrity true)
    modifyObj templateMapRef (fun o => o.setOwn key (.obj t))
    pure (.obj t)

/-! ## Temporal: what needs no recursion

The `Temporal` natives' pure parts are `Js/Temporal` and
`Tarski/Temporal.lean`; these are the pieces that touch the heap or a
Number without calling back into the evaluator. -/

/-- truncate(ℝ(x)), and `none` for a NaN or an infinity: the range check
ToIntegerWithTruncation makes. -/
def truncatedInteger? (x : Float) : Option Int :=
  if x != x then none else Number.FloatOps.integerOrInfinity? x

/-- ℝ(x) for an integral Number, and `none` otherwise: ToIntegerIfIntegral's
check. -/
def integralInteger? (x : Float) : Option Int :=
  match truncatedInteger? x with
  | some n => if floatOfInt n == x then some n else none
  | none => none

/-- floor(ℝ(x)), and `none` for a NaN or an infinity. -/
def flooredInteger? (x : Float) : Option Int :=
  (truncatedInteger? x).map fun n => if x < floatOfInt n then n - 1 else n

/-- GetOptionsObject: `undefined` is a fresh object with no prototype, an
object is itself, and anything else is the `TypeError`. -/
def temporalOptionsObject (v : Value) : EvalM Value :=
  match v with
  | .prim .undef => do pure (.obj (← allocObj { proto := none }))
  | .obj _ => pure v
  | _ => throwJsError .typeError "options is not an object"

/-- A `Temporal` instance of an intrinsic class: the object the
`CreateTemporal…` operations answer when no NewTarget is in play. -/
def createTemporal (proto : Ref) (slot : TemporalSlot) : EvalM Value := do
  pure (.obj (← allocObj { proto := some proto, kind := .temporal slot }))

/-- A string as a value. -/
def temporalString (s : String) : Value := .prim (.str (JsString.ofString s))

/-- RequireInternalSlot for `[[InitializedTemporalTime]]`. -/
def thisPlainTime (who : String) (v : Value) : EvalM Temporal.IsoTime := do
  let refuse : EvalM Temporal.IsoTime := throwJsError .typeError
    s!"Temporal.PlainTime.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainTime t) => pure t
    | _ => refuse
  | _ => refuse

/-- RequireInternalSlot for `[[InitializedTemporalDuration]]`. -/
def thisDuration (who : String) (v : Value) : EvalM Temporal.Duration := do
  let refuse : EvalM Temporal.Duration := throwJsError .typeError
    s!"Temporal.Duration.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.duration d) => pure d
    | _ => refuse
  | _ => refuse

/-- A `Temporal.Duration` from a record the caller has already made valid. -/
def createDuration (d : Temporal.Duration) : EvalM Value :=
  createTemporal durationProtoRef (.duration d)

/-- A `Temporal.PlainTime`. -/
def createPlainTime (t : Temporal.IsoTime) : EvalM Value :=
  createTemporal plainTimeProtoRef (.plainTime t)

/-- RequireInternalSlot for `[[InitializedTemporalInstant]]`: the epoch
nanoseconds. -/
def thisInstant (who : String) (v : Value) : EvalM Int := do
  let refuse : EvalM Int := throwJsError .typeError
    s!"Temporal.Instant.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.instant ns) => pure ns
    | _ => refuse
  | _ => refuse

/-- A `Temporal.Instant` from epoch nanoseconds the caller has already
found valid. -/
def createInstant (epochNs : Int) : EvalM Value :=
  createTemporal instantProtoRef (.instant epochNs)

/-- A `Temporal.Instant` from epoch nanoseconds that may be out of range:
IsValidEpochNanoseconds' `RangeError` otherwise. -/
def createInstantChecked (epochNs : Int) : EvalM Value :=
  if Temporal.isValidEpochNanoseconds epochNs then createInstant epochNs
  else throwJsError .rangeError "Invalid epoch nanoseconds"

/-- A `Temporal.ZonedDateTime` from epoch nanoseconds the caller has
already found valid. -/
def createZonedDateTime (epochNs : Int) (timeZone : Temporal.TimeZone) : EvalM Value :=
  createTemporal zonedDateTimeProtoRef (.zonedDateTime epochNs timeZone)

/-- RequireInternalSlot for `[[InitializedTemporalZonedDateTime]]`: the
epoch nanoseconds and the time zone. -/
def thisZonedDateTime (who : String) (v : Value) : EvalM (Int × Temporal.TimeZone) := do
  let refuse : EvalM (Int × Temporal.TimeZone) := throwJsError .typeError
    s!"Temporal.ZonedDateTime.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.zonedDateTime ns timeZone) => pure (ns, timeZone)
    | _ => refuse
  | _ => refuse

/-- A `Temporal.ZonedDateTime` at the exact time a conversion found, or
the `RangeError` where there is none: outside the representable
instants. -/
def createZonedDateTimeChecked (epochNs : Option Int) (timeZone : Temporal.TimeZone) :
    EvalM Value :=
  match epochNs with
  | some ns => createZonedDateTime ns timeZone
  | none => throwJsError .rangeError "Invalid epoch nanoseconds"

/-- InterpretISODateTimeOffset's refusal as the error it is. -/
def throwZonedError {α : Type} : Temporal.ZonedError → EvalM α
  | .range => throwJsError .rangeError "Invalid epoch nanoseconds"
  | .offset => throwJsError .rangeError "The offset does not match the time zone"

/-- The last steps of ToTemporalZonedDateTime and of a zoned
GetTemporalRelativeToOption, once the item has said what date, time, and
offset it means: a `Z` is the exact time, no offset leaves the wall clock
to decide, and a stated offset is checked as `offsetOption` says. -/
def interpretZonedDateTime (date : Temporal.IsoDate) (time : Option Temporal.IsoTime)
    (offset : Option String) (z matchMinutes : Bool) (timeZone : Temporal.TimeZone)
    (offsetOption : Temporal.OffsetOption) : EvalM Int :=
  let behaviour : Temporal.OffsetBehaviour :=
    if z then .exact else if offset.isNone then .wall else .option
  let offsetNs := if behaviour == .option then
    (offset.bind (Temporal.parseUtcOffset? ·)).getD 0 else 0
  match Temporal.interpretIsoDateTimeOffset date time behaviour offsetNs timeZone offsetOption
      matchMinutes with
  | .ok ns => pure ns
  | .error e => throwZonedError e

/-- Whether a string's offset, if it states one, is matched to the minute
(~match-minutes~): it is unless it has seconds of its own. -/
def offsetMatchesMinutes (offset : Option String) : Bool :=
  offset.all fun o => (Temporal.parseUtcOffset? o (subMinutePrecision := false)).isSome

/-- ToTemporalTimeZoneIdentifier: a `Temporal.ZonedDateTime`'s zone, or a
string naming one. There is no time zone database, so a name other than
`UTC` is the `RangeError` an unavailable identifier is. -/
def toTemporalTimeZone (v : Value) : EvalM Temporal.TimeZone := do
  let refuse : EvalM Temporal.TimeZone :=
    throwJsError .typeError s!"Cannot convert {formatValue v} to a time zone"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.zonedDateTime _ timeZone) => pure timeZone
    | _ => refuse
  | .prim (.str s) =>
    match Temporal.TimeZone.ofString? s.toStringLossy with
    | some timeZone => pure timeZone
    | none => throwJsError .rangeError s!"Invalid time zone: {s.toStringLossy}"
  | _ => refuse

/-- RequireInternalSlot for `[[InitializedTemporalDate]]`. -/
def thisPlainDate (who : String) (v : Value) : EvalM Temporal.IsoDate := do
  let refuse : EvalM Temporal.IsoDate := throwJsError .typeError
    s!"Temporal.PlainDate.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainDate d) => pure d
    | _ => refuse
  | _ => refuse

/-- The date-time a duration reaches from a `relativeTo` date at
midnight: its time, days counted as 24 hours, carried into the date. -/
def durationTargetFrom (d : Temporal.Duration) (relativeTo : Temporal.IsoDate) :
    Option Temporal.IsoDateTime := do
  let internal ← d.toInternalWith24HourDays
  let (days, time) := Temporal.addTime {} internal.time
  let dateDuration ← Temporal.DateDuration.mk? { internal.date with days }
  let date ← Temporal.dateAdd relativeTo dateDuration .constrain
  pure { date, time }

/-- A Calendar Fields Record's refusal as the error it is. -/
def throwFieldError {α : Type} : Temporal.FieldError → EvalM α
  | .type => throwJsError .typeError "A required Temporal field is missing"
  | .range => throwJsError .rangeError "Invalid date"

/-- ToTemporalCalendarIdentifier: a `Temporal` date's calendar, or a
string naming one. The only calendar is `iso8601`. -/
def toTemporalCalendarIdentifier (v : Value) : EvalM Unit := do
  let refuse : EvalM Unit :=
    throwJsError .typeError s!"Cannot convert {formatValue v} to a calendar"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.duration _) | .temporal (.plainTime _) | .temporal (.instant _) => refuse
    | .temporal _ => pure ()
    | _ => refuse
  | .prim (.str s) =>
    match Temporal.parseCalendarString s.toStringLossy with
    | some _ => pure ()
    | none => throwJsError .rangeError s!"Invalid calendar: {s.toStringLossy}"
  | _ => refuse

/-- What a `Temporal.PlainDate` accessor answers: a function of the date
alone, kept out of the dispatcher so that it stays small. `era` and
`eraYear` are `undefined` in the ISO calendar, and a member that is not
an accessor is not asked. -/
def plainDateField (f : PlainDateFn) (d : Temporal.IsoDate) : Value :=
  match f with
  | .getCalendarId => temporalString "iso8601"
  | .getYear => Value.ofInt d.year
  | .getMonth => Value.ofInt d.month
  | .getMonthCode => temporalString (Temporal.monthCode d.month)
  | .getDay => Value.ofInt d.day
  | .getDayOfWeek => Value.ofInt d.dayOfWeek
  | .getDayOfYear => Value.ofInt d.dayOfYear
  | .getWeekOfYear => Value.ofInt d.weekOfYear.1
  | .getYearOfWeek => Value.ofInt d.weekOfYear.2
  | .getDaysInWeek => Value.ofInt 7
  | .getDaysInMonth => Value.ofInt (Temporal.daysInMonth d.year d.month)
  | .getDaysInYear => Value.ofInt (Temporal.daysInYear d.year)
  | .getMonthsInYear => Value.ofInt 12
  | .getInLeapYear => .prim (.bool (Temporal.isLeapYear d.year))
  | _ => .prim .undef

/-- RequireInternalSlot for `[[InitializedTemporalDateTime]]`. -/
def thisPlainDateTime (who : String) (v : Value) : EvalM Temporal.IsoDateTime := do
  let refuse : EvalM Temporal.IsoDateTime := throwJsError .typeError
    s!"Temporal.PlainDateTime.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainDateTime dt) => pure dt
    | _ => refuse
  | _ => refuse

/-- RequireInternalSlot for `[[InitializedTemporalYearMonth]]`. -/
def thisPlainYearMonth (who : String) (v : Value) : EvalM Temporal.IsoDate := do
  let refuse : EvalM Temporal.IsoDate := throwJsError .typeError
    s!"Temporal.PlainYearMonth.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainYearMonth d) => pure d
    | _ => refuse
  | _ => refuse

/-- RequireInternalSlot for `[[InitializedTemporalMonthDay]]`. -/
def thisPlainMonthDay (who : String) (v : Value) : EvalM Temporal.IsoDate := do
  let refuse : EvalM Temporal.IsoDate := throwJsError .typeError
    s!"Temporal.PlainMonthDay.prototype.{who} called on incompatible receiver {formatValue v}"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainMonthDay d) => pure d
    | _ => refuse
  | _ => refuse

/-- CreateTemporalDateTime: a date-time outside the representable range
is its `RangeError`. -/
def createPlainDateTime (dt : Temporal.IsoDateTime) : EvalM Value :=
  if dt.withinLimits then createTemporal plainDateTimeProtoRef (.plainDateTime dt)
  else throwJsError .rangeError "Invalid date"

/-- CreateTemporalYearMonth, with the same check. -/
def createPlainYearMonth (d : Temporal.IsoDate) : EvalM Value :=
  if Temporal.yearMonthWithinLimits d.year d.month then
    createTemporal plainYearMonthProtoRef (.plainYearMonth d)
  else throwJsError .rangeError "Invalid date"

/-- CreateTemporalMonthDay, with the same check. -/
def createPlainMonthDay (d : Temporal.IsoDate) : EvalM Value :=
  if d.withinLimits then createTemporal plainMonthDayProtoRef (.plainMonthDay d)
  else throwJsError .rangeError "Invalid date"

/-- What an accessor of a date-time, a year-month, or a month-day answers,
by the accessor's own name: the three classes share their accessors with
`Temporal.PlainDate` and `Temporal.PlainTime`, so one table serves them.
A name that is not an accessor's answers `undefined`, as `era` does. -/
def temporalFieldValue (name : String) (d : Temporal.IsoDate) (t : Temporal.IsoTime) : Value :=
  match name with
  | "get calendarId" => temporalString "iso8601"
  | "get year" => Value.ofInt d.year
  | "get month" => Value.ofInt d.month
  | "get monthCode" => temporalString (Temporal.monthCode d.month)
  | "get day" => Value.ofInt d.day
  | "get hour" => Value.ofInt t.hour
  | "get minute" => Value.ofInt t.minute
  | "get second" => Value.ofInt t.second
  | "get millisecond" => Value.ofInt t.millisecond
  | "get microsecond" => Value.ofInt t.microsecond
  | "get nanosecond" => Value.ofInt t.nanosecond
  | "get dayOfWeek" => Value.ofInt d.dayOfWeek
  | "get dayOfYear" => Value.ofInt d.dayOfYear
  | "get weekOfYear" => Value.ofInt d.weekOfYear.1
  | "get yearOfWeek" => Value.ofInt d.weekOfYear.2
  | "get daysInWeek" => Value.ofInt 7
  | "get daysInMonth" => Value.ofInt (Temporal.daysInMonth d.year d.month)
  | "get daysInYear" => Value.ofInt (Temporal.daysInYear d.year)
  | "get monthsInYear" => Value.ofInt 12
  | "get inLeapYear" => .prim (.bool (Temporal.isLeapYear d.year))
  | _ => .prim .undef

/-- A constructor's `calendar` argument: `undefined`, or a String naming
the ISO calendar. -/
def temporalCtorCalendar : Value → EvalM Unit
  | .prim .undef => pure ()
  | .prim (.str s) =>
    if (Temporal.canonicalizeCalendar s.toStringLossy).isNone then
      throwJsError .rangeError s!"Invalid calendar: {s.toStringLossy}"
    else pure ()
  | v => throwJsError .typeError s!"Cannot convert {formatValue v} to a calendar"

/-- A duration that must be valid to be answered: CreateTemporalDuration's
`RangeError` otherwise. -/
def createDurationChecked (d : Option Temporal.Duration) : EvalM Value :=
  match d.bind Temporal.Duration.mk? with
  | some d => createDuration d
  | none => throwJsError .rangeError "Invalid duration"

/-- SystemUTCEpochNanoseconds: the run's clock, clamped to the instants
there are, as HostSystemUTCEpochNanoseconds requires. -/
def systemUtcEpochNanoseconds : EvalM Int := do
  let ns := (← get).clock.epochNs
  pure (max (-Temporal.nsMaxInstant) (min Temporal.nsMaxInstant ns))

/-- The time zone a `Temporal.Now` function answers in: the system's when
the argument is `undefined`, and otherwise the one it names. -/
def systemOrGivenTimeZone (temporalTimeZoneLike : Value) : EvalM Temporal.TimeZone := do
  match temporalTimeZoneLike with
  | .prim .undef => pure (← get).clock.timeZone
  | like => toTemporalTimeZone like

/-- `Temporal.Now`'s functions. None reads `this`. -/
def callNowNative (f : NowFn) (args : List Value) : EvalM Value := do
  match f with
  | .timeZoneId => pure (temporalString (← get).clock.timeZone.id)
  | .instant => do createInstant (← systemUtcEpochNanoseconds)
  | .zonedDateTimeISO => do
    let timeZone ← systemOrGivenTimeZone (argAt args 0)
    createZonedDateTime (← systemUtcEpochNanoseconds) timeZone
  | .plainDateTimeISO => do
    let timeZone ← systemOrGivenTimeZone (argAt args 0)
    createPlainDateTime (timeZone.isoDateTimeFor (← systemUtcEpochNanoseconds))
  | .plainDateISO => do
    let timeZone ← systemOrGivenTimeZone (argAt args 0)
    createTemporal plainDateProtoRef
      (.plainDate (timeZone.isoDateTimeFor (← systemUtcEpochNanoseconds)).date)
  | .plainTimeISO => do
    let timeZone ← systemOrGivenTimeZone (argAt args 0)
    createPlainTime (timeZone.isoDateTimeFor (← systemUtcEpochNanoseconds)).time

-- The interpreter's block is one `partial_fixpoint` strongly connected
-- component of some ninety definitions, and both elaboration and code
-- generation run past the default heartbeat limit on it. That limit
-- guards against a search that will not stop; there is no search here,
-- only a large definition, so raising it is the knob rather than
-- splitting a block whose whole point is that its members may call one
-- another. The iteration protocol and the `Array` surface pushed it past
-- a million, splitting `setProp` for the super write past two million,
-- the Iterator helpers, `Iterator.zip` last, past three, and `Temporal`
-- past four. (A budget that doubling does not cure is a different
-- problem: an untyped nested `do` in one member did that, and the cure
-- was to move it out of the block.)
--
-- The recursion depth is the same story: the fixpoint is taken over one
-- tuple of every member, and the last three `Temporal` classes made that
-- tuple deeper than the default 512 allows.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2000 in
mutual

/-- Evaluate an expression. -/
def evalExpr (env : Env) : Expr → EvalM Value
  | .numLit x => pure (.prim (.num x))
  | .bigintLit i => pure (.prim (.bigint i))
  | .strLit s => pure (.prim (.str s))
  | .boolLit b => pure (.prim (.bool b))
  | .undefLit => pure (.prim .undef)
  | .nullLit => pure (.prim .null)
  | .ident name =>
    match Env.lookup env name with
    | some r => readCell name r
    | none => throwJsError .referenceError s!"{name} is not defined"
  | .this =>
    -- No global object yet, so an unbound `this` is `undefined` rather
    -- than a `ReferenceError`: lakatos-ts/lakatos#389 gives the top level a receiver. A
    -- *bound but uninitialized* one is a derived constructor before its
    -- `super()`, and that has a message of its own rather than the
    -- dead zone's.
    match Env.lookup env thisName with
    | some r => do
      match (← getCell r).value with
      | some v => pure v
      | none =>
        throwJsError .referenceError
          ("Must call super constructor in derived class before accessing 'this' " ++
            "or returning from derived constructor")
    | none => pure undefValue
  | .newTarget =>
    -- Unbound only at the top level of a script, which the bridge
    -- refuses as an early error, so no document reaches this arm; a
    -- hand-built AST can, and gets `undefined`, as `this` does there.
    match Env.lookup env newTargetName with
    | some r => readCell newTargetName r
    | none => pure undefValue
  | .unary op operand =>
    match op with
    | .not => do
      let v ← evalExpr env operand
      pure (.prim (.bool (!toBooleanPrim v)))
    | .typeof => do
      -- `typeof` evaluates a *reference*, and an unresolvable one
      -- answers `"undefined"` instead of throwing. That is the whole of
      -- the exception, so only a bare identifier with no binding takes
      -- this arm; every other operand is evaluated as usual.
      match operand with
      | .ident name =>
        match Env.lookup env name with
        | none => pure (.prim (.str "undefined"))
        | some _ => do
          let v ← evalExpr env operand
          pure (.prim (.str (← typeofValue v)))
      | _ => do
        let v ← evalExpr env operand
        pure (.prim (.str (← typeofValue v)))
    | .void => do
      -- `void e` evaluates its operand for the effects and answers
      -- `undefined`; the value is discarded uncoerced, so `void {}` does
      -- not reach ToPrimitive.
      let _ ← evalExpr env operand
      pure undefValue
    | _ => do
      let v ← evalExpr env operand
      match ← toPrimitive .number v with
      | .prim (.bigint i) => liftRefusal (bigintUnary op i)
      | .prim p => pure (applyUnary op p)
      | other => throwJsError .typeError (symbolOperandRefusal .sub other)
  | .binary op left right => do
    let l ← evalExpr env left
    let r ← evalExpr env right
    match op with
    | .instanceof => pure (.prim (.bool (← instanceOf l r)))
    | .«in» => do
      -- RelationalExpression : RelationalExpression `in` ShiftExpression
      -- (13.10.1): ToPropertyKey first, then HasProperty, so a poisoned
      -- key's `toString` runs even against a primitive right operand.
      let key ← toPropertyKey l
      match r with
      | .obj o => pure (.prim (.bool (← hasProperty o key)))
      | _ =>
        throwJsError .typeError
          s!"Cannot use 'in' operator to search for '{key}' in {formatValue r}"
    | .looseEq => do pure (.prim (.bool (← looselyEqual l r)))
    | .looseNe => do pure (.prim (.bool (!(← looselyEqual l r))))
    | _ =>
      if op.coerces then applyCoercing op l r
      else pure (applyStrict op l r)
  | .logical op left right => do
    -- Short-circuiting: the answer is one of the operands, never a
    -- boolean of its own, and the right one may not run at all.
    let l ← evalExpr env left
    if op.takesRight l then evalExpr env right else pure l
  | .cond test consequent alternate => do
    let t ← evalExpr env test
    if toBooleanPrim t then evalExpr env consequent else evalExpr env alternate
  | .comma left right => do
    -- The left operand runs for its effects only: its value is dropped
    -- uncoerced, and a throw in it means the right one never runs.
    let _ ← evalExpr env left
    evalExpr env right
  | .member object name => do
    let o ← evalExpr env object
    getProp o name
  | .index object key => do
    -- GetValue (6.2.5.5): a `null` or `undefined` base is refused before
    -- the key is converted, so the key's `toString` never runs (#121).
    let o ← evalExpr env object
    let k ← evalExpr env key
    requireReadableBase o
    getProp o (← toPropertyKey k)
  | .privateMember object name => do
    let o ← evalExpr env object
    readPrivate env o name
  | .privateIn name object => do
    -- 13.10.1: the right operand first; presence only, so a getter is not called.
    let r ← evalExpr env object
    match r with
    | .obj o => do
      let k ← privateName env name
      pure (.prim (.bool ((← readObj o).getPrivate k).isSome))
    | _ =>
      throwJsError .typeError
        s!"Cannot use 'in' operator to search for '#{name}' in {formatValue r}"
  | .superMember name => do
    let (parent, receiver) ← superBase env
    superRead parent receiver name
  | .superIndex key => do
    let (parent, receiver, k) ← superRef env key
    superRead parent receiver (← toPropertyKey k)
  | .superCall args => evalSuperCall env args
  | .classExpr cls => evalClass env cls ""
  | .delete operand =>
    -- 13.5.1. A bare identifier is the strict-mode early error, reported
    -- here rather than at parse time; a property reference is
    -- `[[Delete]]`; anything else is evaluated for its effects and
    -- answers `true`, references being the only things `delete` deletes.
    match operand with
    | .ident _ =>
      throwJsError .syntaxError "Delete of an unqualified identifier in strict mode."
    | .member object name => do
      let base ← evalExpr env object
      pure (.prim (.bool (← deleteProp base name)))
    | .index object key => do
      -- 13.5.1.2 step 5: ToObject on the base, then ToPropertyKey.
      let base ← evalExpr env object
      let k ← evalExpr env key
      requireReadableBase base
      pure (.prim (.bool (← deleteProp base (← toPropertyKey k))))
    -- 13.5.1.2 step 5.b: the super reference is built (`this` read, the
    -- key evaluated but not converted) and then refused.
    | .superMember _ => do
      let _ ← superBase env
      throwJsError .referenceError "Unsupported reference to 'super'"
    | .superIndex key => do
      let _ ← superRef env key
      throwJsError .referenceError "Unsupported reference to 'super'"
    | e => do
      let _ ← evalExpr env e
      pure (.prim (.bool true))
  | .call callee args => do
    let fr ← evalCallee env callee
    callFunction fr.1 fr.2 (← evalArgs env args)
  | .new callee args => do
    let f ← evalExpr env callee
    construct f f (← evalArgs env args)
  | .objectLit props => do
    let r ← newObject
    evalPropDefs env props r
    pure (.obj r)
  | .template strings exprs => evalTemplate env strings exprs ""
  -- 13.3.11.1: the tag's reference first, then GetTemplateObject, then
  -- the substitutions, which the tag receives after the template object.
  | .taggedTemplate tag site strings exprs => do
    let fr ← evalCallee env tag
    let t ← getTemplateObject site strings
    callFunction fr.1 fr.2 (t :: (← evalExprs env exprs))
  -- ArrayLiteral (13.2.4.2): a fresh array, then ArrayAccumulation,
  -- then `Set(array, "length", n)` — which on an array nobody else has
  -- seen is one field write.
  | .arrayLit elements => do
    let r ← allocObj (Obj.array (some arrayProtoRef) [])
    let n ← evalArrayElements env r 0 elements
    modifyObj r (fun o => { o with kind := .array n true })
    pure (.obj r)
  -- DestructuringAssignmentEvaluation (13.15.5): the value of the whole
  -- expression is the *right* operand's, whatever the pattern wrote.
  | .assignPattern p value => do
    let v ← evalExpr env value
    bindPattern env .assign p v
    pure v
  -- Neither can be reached through the decoder, which places a spread
  -- only in a list that iterates it and a hole only in an array literal.
  | .spread _ => throwJsError .syntaxError "Unexpected token '...'"
  | .hole => throwJsError .syntaxError "Unexpected token ','"
  -- A literal with no value in the model. Not a throw: no `catch` may
  -- take it, or a test that expects *some* error would pass on it.
  -- A regular expression may sit in a top-level `const` that nothing
  -- then uses (test262's `temporalHelpers.js` has one), so it evaluates to
  -- an opaque object and the refusal waits for a read or a write of it.
  | .unsupported kind =>
    if kind == "RegularExpressionLiteral" then do
      let r ← newObject
      modifyObj r (fun o => { o with kind := .opaque kind })
      pure (.obj r)
    else throwCompletion (.unsupported kind)

  | .funcExpr name params body =>
    match name with
    -- An anonymous function reached any way but NamedEvaluation's four
    -- is named the empty string, which is what the specification gives
    -- it: `(function () {}).name` is `""`.
    | none => makeFunction { params, body, env, kind := .ordinary } ""
    | some n => do
      -- A named function expression binds its own name, immutably, in a
      -- scope holding nothing else, so the body can recurse through it
      -- and no outer binding is shadowed for anyone else.
      let r ← allocCell { mutable := false }
      let inner := (n, r) :: env
      let f ← makeFunction { params, body, env := inner, kind := .ordinary } n
      initCell r f
      pure f
  | .arrow params body =>
    -- A concise body is a `return` of its expression: the two forms
    -- differ in syntax only, so `Closure` carries one shape.
    match body with
    | .block b => makeFunction { params, body := b, env, kind := .arrow } ""
    | .expr e =>
      makeFunction { params, body := [.returnStmt (some e)], env, kind := .arrow } ""
  | .assign target value =>
    match target with
    | .ident name => do
      -- NamedEvaluation: `x = function () {}` names the function `x`.
      let v ← evalNamed env name value
      putIdent env name v
      pure v
    | .member object name => do
      let base ← evalExpr env object
      let v ← evalExpr env value
      setProp base name v
      pure v
    | .index object key => do
      let base ← evalExpr env object
      let k ← evalExpr env key
      let v ← evalExpr env value
      -- PutValue (6.2.5.6) refuses a `null` or `undefined` base once the
      -- right side has run and before the key is converted.
      requireWritableBase base
      setProp base (← toPropertyKey k) v
      pure v
    | .privateMember object name => do
      let base ← evalExpr env object
      let v ← evalExpr env value
      writePrivate env base name v
      pure v
    | .superMember name => do
      let (parent, receiver) ← superBase env
      let v ← evalExpr env value
      superWrite parent receiver name v
      pure v
    | .superIndex key => do
      let (parent, receiver, k) ← superRef env key
      let v ← evalExpr env value
      superWrite parent receiver (← toPropertyKey k) v
      pure v
  | .compoundAssign op target value =>
    -- 13.15.2 in its own order: the target's *reference* is evaluated
    -- once and read, then the right operand, then the operator, then the
    -- write. So `let x = 1; x += (x = 2)` is 3 — the left read happened
    -- before the right side moved it — and `o[k()].p += 1` calls `k`
    -- once. Reading a computed target refuses a `null` or `undefined`
    -- base before it converts the key, so `null[k] += f()` is a TypeError
    -- that runs neither `k`'s `toString` nor `f` (#114); the one
    -- conversion then serves the read and the write.
    match target with
    | .ident name => do
      let l ← evalExpr env (.ident name)
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      putIdent env name result
      pure result
    | .member object name => do
      let base ← evalExpr env object
      let l ← getProp base name
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      setProp base name result
      pure result
    | .index object key => do
      let base ← evalExpr env object
      let kv ← evalExpr env key
      requireReadableBase base
      let k ← toPropertyKey kv
      let l ← getProp base k
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      setProp base k result
      pure result
    | .privateMember object name => do
      let base ← evalExpr env object
      let l ← readPrivate env base name
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      writePrivate env base name result
      pure result
    | .superMember name => do
      let (parent, receiver) ← superBase env
      let l ← superRead parent receiver name
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      superWrite parent receiver name result
      pure result
    | .superIndex key => do
      let (parent, receiver, kv) ← superRef env key
      let k ← toPropertyKey kv
      let l ← superRead parent receiver k
      let r ← evalExpr env value
      let result ← applyCoercing op l r
      superWrite parent receiver k result
      pure result
  | .logicalAssign op target value =>
    -- 13.15.2's three short-circuiting rows. The target's reference is
    -- evaluated once and read, as for a compound assignment, and there the
    -- likeness ends: when the operator's test on that value does not ask
    -- for the right operand, it is not evaluated and *nothing is written*
    -- — no setter runs and a `const` is not refused — and the value is the
    -- one read. A computed target's base is refused before its key is
    -- converted, as compound assignment's is.
    match target with
    | .ident name => do
      let l ← evalExpr env (.ident name)
      if op.takesRight l then
        -- NamedEvaluation: `f ??= function () {}` names the function `f`.
        let v ← evalNamed env name value
        putIdent env name v
        pure v
      else pure l
    | .member object name => do
      let base ← evalExpr env object
      let l ← getProp base name
      if op.takesRight l then
        let v ← evalExpr env value
        setProp base name v
        pure v
      else pure l
    | .index object key => do
      let base ← evalExpr env object
      let kv ← evalExpr env key
      requireReadableBase base
      let k ← toPropertyKey kv
      let l ← getProp base k
      if op.takesRight l then
        let v ← evalExpr env value
        setProp base k v
        pure v
      else pure l
    | .privateMember object name => do
      let base ← evalExpr env object
      let l ← readPrivate env base name
      if op.takesRight l then
        let v ← evalExpr env value
        writePrivate env base name v
        pure v
      else pure l
    | .superMember name => do
      let (parent, receiver) ← superBase env
      let l ← superRead parent receiver name
      if op.takesRight l then
        let v ← evalExpr env value
        superWrite parent receiver name v
        pure v
      else pure l
    | .superIndex key => do
      let (parent, receiver, kv) ← superRef env key
      let k ← toPropertyKey kv
      let l ← superRead parent receiver k
      if op.takesRight l then
        let v ← evalExpr env value
        superWrite parent receiver k v
        pure v
      else pure l
  | .update op isPrefix target =>
    -- 13.4.2–13.4.5: read the reference (a computed target's base is
    -- refused before its key is converted, as compound assignment's is),
    -- ToNumeric it, step it, write it
    -- back, and answer the new numeric for the prefix form and the old one
    -- for the postfix form. A BigInt steps by `1n` and a Number by the
    -- library's binary64 `1`.
    match target with
    | .ident name => do
      let old ← toNumericValue (← evalExpr env (.ident name))
      let stepped := op.stepNumeric old
      putIdent env name (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
    | .member object name => do
      let base ← evalExpr env object
      let old ← toNumericValue (← getProp base name)
      let stepped := op.stepNumeric old
      setProp base name (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
    | .index object key => do
      let base ← evalExpr env object
      let kv ← evalExpr env key
      requireReadableBase base
      let k ← toPropertyKey kv
      let old ← toNumericValue (← getProp base k)
      let stepped := op.stepNumeric old
      setProp base k (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
    | .privateMember object name => do
      let base ← evalExpr env object
      let old ← toNumericValue (← readPrivate env base name)
      let stepped := op.stepNumeric old
      writePrivate env base name (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
    | .superMember name => do
      let (parent, receiver) ← superBase env
      let old ← toNumericValue (← superRead parent receiver name)
      let stepped := op.stepNumeric old
      superWrite parent receiver name (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
    | .superIndex key => do
      let (parent, receiver, kv) ← superRef env key
      let k ← toPropertyKey kv
      let old ← toNumericValue (← superRead parent receiver k)
      let stepped := op.stepNumeric old
      superWrite parent receiver k (.prim stepped)
      pure (.prim (if isPrefix then stepped else old))
  partial_fixpoint

/-- SuperCall (13.3.7.1). The parent is the *active function object's*
prototype rather than anything lexical, which is what makes
`Object.setPrototypeOf` on a class change what `super()` reaches; the
NewTarget passed on is the one this constructor was entered with, so a
grandchild's `super()` chain still allocates against the grandchild.

Binding the answer to `this` is BindThisValue: the cell is immutable and
uninitialized, so a second `super()` finds it full and refuses. The
fields run only after the parent has returned, which is why a parent
constructor cannot see a child's field. -/
def evalSuperCall (env : Env) (args : List Expr) : EvalM Value := do
  match Env.lookup env activeFunctionName with
  | none => throwJsError .syntaxError "'super' keyword unexpected here"
  | some fr => do
    match ← readCell activeFunctionName fr with
    | .obj r =>
      -- GetSuperConstructor is the active function's `[[Prototype]]`.
      -- `class A extends null {}` gives that `%Function.prototype%`
      -- (15.7.14 step 10.b), which is callable and not a constructor, so
      -- the refusal is the same one a missing parent gets.
      match ← superConstructor r with
      | none =>
        throwJsError .typeError
          "Super constructor null of anonymous class is not a constructor"
      | some parent => do
        let newTarget ←
          match Env.lookup env newTargetName with
          | some ntr => readCell newTargetName ntr
          | none => pure undefValue
        let argv ← evalArgs env args
        let result ← construct (.obj parent) newTarget argv
        match Env.lookup env thisName with
        | none => throwJsError .syntaxError "'super' keyword unexpected here"
        | some tr =>
          match (← getCell tr).value with
          | some _ => throwJsError .referenceError "Super constructor may only be called once"
          | none => initCell tr result
        initializeInstance r result
        pure result
    | _ => throwJsError .syntaxError "'super' keyword unexpected here"
  partial_fixpoint

/-- ApplyStringOrNumericBinaryOperator (13.15.3), and IsLessThan for the
four relations. `a op b` and `a op= b` are the same computation once
each side has a value, which is what this names.

The order of the conversions depends on the operator. A numeric-only one
(`BinaryOp.numericOnly`) is `ToNumeric(l)` and then `ToNumeric(r)`, so
the left operand is converted completely — ToPrimitive, then ToNumber —
before the right is touched. ToNumber on a primitive fails only on a
symbol, so that is the one check that has to sit between the two
ToPrimitives: a symbol on the left is refused before the right operand's
`valueOf` runs. `+` and the relations run ToPrimitive on both operands
first and only then convert either.

A BigInt on either side sends the two primitives to `bigintBinary`, whose
answer may be a refusal; with none, the table is `applyBinary`. -/
def applyCoercing (op : BinaryOp) (l r : Value) : EvalM Value := do
  let hint := match op with | .add => PrimHint.«default» | _ => PrimHint.number
  let lp ← toPrimitive hint l
  if op.numericOnly then
    if let .sym _ := lp then
      throwJsError .typeError "Cannot convert a Symbol value to a number"
  let rp ← toPrimitive hint r
  match lp, rp with
  | .prim a, .prim b =>
    if isBigIntPrim a || isBigIntPrim b then liftRefusal (bigintBinary op a b)
    else pure (applyBinary op a b)
  | .sym _, _ => throwJsError .typeError (symbolOperandRefusal op rp)
  | _, .sym _ => throwJsError .typeError (symbolOperandRefusal op lp)
  -- ToPrimitive never answers an object, so the last two arms cannot be
  -- reached; the message is the one a failed ToPrimitive would give.
  | _, _ => throwJsError .typeError "Cannot convert object to primitive value"
  partial_fixpoint

/-- IsLooselyEqual (7.2.13) on whole values. Two objects compare by
identity and neither is converted; an object against `undefined` or
`null` is `false`, again unconverted; an object against anything else is
ToPrimitive under the **default** hint and the comparison starts again
on the result, which `looseEqValue` finishes.

At most one operand is ever converted — two objects never are — so there
is no left-before-right order to keep between conversions. The
specification converts a Boolean operand to a Number *before* the
object's ToPrimitive; that step runs no user code, so doing it after, in
`looseEqPrim`, is not observable. -/
def looselyEqual (l r : Value) : EvalM Bool :=
  match l, r with
  | .obj a, .obj b => pure (a == b)
  | .obj _, _ =>
    if isNullish r then pure false
    else do pure (looseEqValue (← toPrimitive .«default» l) r)
  | _, .obj _ =>
    if isNullish l then pure false
    else do pure (looseEqValue l (← toPrimitive .«default» r))
  | _, _ => pure (looseEqValue l r)
  partial_fixpoint

/-- GetIterator (7.4.3) for the sync hint. `next` is read once, here,
which is what makes replacing it mid-loop unobservable. A nullish operand
is answered before the lookup, as V8 answers it. -/
def getIterator (v : Value) : EvalM IteratorRecord := do
  match v with
  | .prim .undef | .prim .null =>
    throwJsError .typeError s!"{formatValue v} is not iterable"
  | _ => do
    let m ← getProp v WellKnownSymbol.iterator.key
    if ← isCallable m then
      match ← callFunction m v [] with
      | .obj r => do
        let next ← getProp (.obj r) "next"
        pure { iterator := .obj r, next }
      | _ =>
        throwJsError .typeError "Result of the Symbol.iterator method is not an object"
    else throwJsError .typeError s!"{formatValue v} is not iterable"
  partial_fixpoint

/-- IteratorStepValue (7.4.8): one step, `none` when the iterator said it
was done. A throw from the call, from `done`, or from `value` propagates
uncaught — 7.4.8 sets `[[Done]]` and rethrows, and nothing closes an
iterator that threw for itself. -/
def iteratorStep (ir : IteratorRecord) : EvalM (Option Value) := do
  match ← callFunction ir.next ir.iterator [] with
  | .obj r => do
    if toBooleanPrim (← getProp (.obj r) "done") then pure none
    else pure (some (← getProp (.obj r) "value"))
  | v => throwJsError .typeError s!"Iterator result {formatValue v} is not an object"
  partial_fixpoint

/-- IteratorClose (7.4.11). When the completion being carried out is a
throw, every outcome of reading and calling `return` is discarded (step
5), so the original throw is what reaches the caller; otherwise a
`return` that is absent or nullish is nothing, a non-callable one is the
ordinary `not a function`, a throwing one propagates, and one answering a
primitive is the `Iterator result` refusal. The caller rethrows the
completion it was carrying. -/
def iteratorClose (ir : IteratorRecord) (c : Option Completion) : EvalM Unit := do
  match c with
  | some (.throw _) => do
    let _ ← attempt (do
      match ← getProp ir.iterator "return" with
      | .prim .undef | .prim .null => pure ()
      | ret => do
        let _ ← callFunction ret ir.iterator []
        pure ())
    pure ()
  | _ => do
    match ← getProp ir.iterator "return" with
    | .prim .undef | .prim .null => pure ()
    | ret => do
      match ← callFunction ret ir.iterator [] with
      | .obj _ => pure ()
      | v => throwJsError .typeError s!"Iterator result {formatValue v} is not an object"
  partial_fixpoint

/-- IteratorToList (7.4.13): step until the iterator says stop. A throw
escapes, the iterator having thrown for itself. Recurses until a heap
value says stop, so it is `rw`'s and never a simp set's. -/
def iteratorToList (ir : IteratorRecord) : EvalM (List Value) := do
  match ← iteratorStep ir with
  | none => pure []
  | some v => do pure (v :: (← iteratorToList ir))
  partial_fixpoint

/-- A leaf target's reference, evaluated before the value it will be
written. An `Identifier` has nothing to evaluate; a member's object —
and a computed member's key — are evaluated here and once. The key is
left a value: converting it is `writeLeaf`'s, after the source is read. -/
def evalLeafRef (env : Env) : Target → EvalM LeafRef
  | .ident n => pure (.ident n)
  | .member object name => do pure (.prop (← evalExpr env object) name)
  | .index object key => do
    let base ← evalExpr env object
    let k ← evalExpr env key
    pure (.propValue base k)
  | .privateMember object name => do pure (.priv (← evalExpr env object) name)
  | .superMember name => do
    let (parent, receiver) ← superBase env
    pure (.superProp parent receiver name)
  | .superIndex key => do
    let (parent, receiver, k) ← superRef env key
    pure (.superPropValue parent receiver k)
  partial_fixpoint

/-- Write one value through an already-evaluated leaf reference.
`.init` ends a cell's dead zone, which is what a declaration, a
parameter, a `catch` parameter, and a `for`-`of` declaration head do; the
other two modes are PutValue, and PutValue is where a computed leaf's key
becomes a property key. A missing cell under `.init` cannot happen —
`allocNames` ran — and is `pure ()` as `initParams` has it. -/
def writeLeaf (env : Env) (mode : BindMode) : LeafRef → Value → EvalM Unit
  | .ident n, v =>
    match mode with
    | .init =>
      match Env.lookup env n with
      | some r => initCell r v
      | none => pure ()
    | _ => putIdent env n v
  | .prop base key, v => setProp base key v
  | .propValue base key, v => do setProp base (← toPropertyKey key) v
  | .priv base name, v => writePrivate env base name v
  | .superProp parent receiver key, v => superWrite parent receiver key v
  | .superPropValue parent receiver key, v => do
    superWrite parent receiver (← toPropertyKey key) v
  partial_fixpoint

/-- One walk for both pattern families (14.3.3 and 13.15.5), `mode`
deciding how a leaf is written. An object pattern is RequireObjectCoercible
and then its properties in source order; an array pattern is GetIterator,
its elements, its rest, and then IteratorClose on every exit but
exhaustion. -/
def bindPattern (env : Env) (mode : BindMode) : Pattern → Value → EvalM Unit
  | .target t, v => do writeLeaf env mode (← evalLeafRef env t) v
  | .object props rest, v => do
    match v with
    | .prim .undef | .prim .null =>
      throwJsError .typeError
        s!"Cannot destructure '{formatValue v}' as it is {formatValue v}."
    | _ => pure ()
    let seen ← bindProps env mode v [] props
    match rest with
    | none => pure ()
    | some t => do
      -- The rest's reference first, then a fresh ordinary object holding
      -- every own enumerable key the listed properties did not take.
      let lr ← evalLeafRef env t
      let r ← newObject
      copyDataProperties r v seen
      writeLeaf env mode lr (.obj r)
  | .array elements rest, v => do
    let ir ← getIterator v
    let (r, done) ← bindElements env mode ir false elements
    let (r', done') ←
      match r, rest with
      | .ok (), some p => bindRest env mode ir done p
      | _, _ => pure (r, done)
    if !done' then
      iteratorClose ir (match r' with | .ok () => none | .error c => some c)
    match r' with
    | .ok () => pure ()
    | .error c => throwCompletion c
  partial_fixpoint

/-- An assignment pattern evaluates a leaf target's *reference* before
the value is read or stepped (13.15.5.4, 13.15.5.5); a binding pattern
has none to evaluate, and neither does a nested pattern. -/
def patternLeafRef (env : Env) (mode : BindMode) : Pattern → EvalM (Option LeafRef)
  | .target t =>
    match mode with
    | .assign => do pure (some (← evalLeafRef env t))
    | _ => pure none
  | _ => pure none
  partial_fixpoint

/-- Write one destructuring element: the default in place of an
`undefined` value, then the leaf reference an assignment pattern already
evaluated or the nested pattern. It is one definition so that each caller
can hand the whole of it to `attempt` as a plain application, which is
what the monotonicity prover can see through. -/
def bindOne (env : Env) (mode : BindMode) (l : Option LeafRef) (target : Pattern)
    (dflt : Option Expr) (v : Value) : EvalM Unit := do
  let value ←
    match dflt, v with
    | some d, .prim .undef =>
      -- NamedEvaluation: a SingleNameBinding's default is named for it;
      -- a pattern's and a member leaf's are not.
      match target with
      | .target (.ident n) => evalNamed env n d
      | _ => evalExpr env d
    | _, _ => pure v
  match l with
  | some leaf => writeLeaf env mode leaf value
  | none => bindPattern env mode target value
  partial_fixpoint

/-- An object pattern's properties, in source order, answering the keys
it read so the rest can exclude them. The key is evaluated first, then —
in an assignment pattern with a leaf target — the target's reference,
then GetV, then the default, then the write (13.15.5.4). -/
def bindProps (env : Env) (mode : BindMode) (v : Value) (seen : List Key) :
    List PatternProp → EvalM (List Key)
  | [] => pure seen
  | p :: rest => do
    let k ← evalPropKey env p.key
    let lr ← patternLeafRef env mode p.target
    let x ← getProp v k
    bindOne env mode lr p.target p.default x
    bindProps env mode v (k :: seen) rest
  partial_fixpoint

/-- An array pattern's elements (14.3.3.2, 13.15.5.5). An elision steps
the iterator and binds nothing. An element evaluates its leaf's reference
first in an assignment pattern, then steps, then takes its default, then
writes; the step's own throw escapes, and every other throw is reified so
the caller can close. The `Bool` is whether the iterator is exhausted. -/
def bindElements (env : Env) (mode : BindMode) (ir : IteratorRecord) (done : Bool) :
    List (Option PatternElem) → EvalM (Except Completion Unit × Bool)
  | [] => pure (.ok (), done)
  | none :: rest => do
    let done' ←
      if done then pure true
      else
        match ← iteratorStep ir with
        | none => pure true
        | some _ => pure false
    bindElements env mode ir done' rest
  | some e :: rest => do
    match ← attempt (patternLeafRef env mode e.target) with
    | .error c => pure (.error c, done)
    | .ok l => do
      let (v, done') ←
        if done then pure (undefValue, true)
        else
          match ← iteratorStep ir with
          | none => pure (undefValue, true)
          | some v => pure (v, false)
      match ← attempt (bindOne env mode l e.target e.default v) with
      | .ok () => bindElements env mode ir done' rest
      | .error c => pure (.error c, done')
  partial_fixpoint

/-- An array pattern's `RestElement`: every value left, as a fresh array.
The leaf's reference comes first in an assignment pattern, and the walk
to exhaustion is what makes the answer's second component `true` — a rest
never leaves an iterator open. -/
def bindRest (env : Env) (mode : BindMode) (ir : IteratorRecord) (done : Bool)
    (p : Pattern) : EvalM (Except Completion Unit × Bool) := do
  match ← attempt (patternLeafRef env mode p) with
  | .error c => pure (.error c, done)
  | .ok l => do
    let xs ← if done then pure ([] : List Value) else iteratorToList ir
    let arr ← newArray xs
    match ← attempt (bindOne env mode l p none arr) with
    | .ok () => pure (.ok (), true)
    | .error c => pure (.error c, true)
  partial_fixpoint

/-- CopyDataProperties (7.3.26). A nullish source copies nothing; every
other primitive goes through ToObject, which is where a string meets
lakatos-ts/lakatos#391's refusal until the wrapper object exists. -/
def copyDataProperties (target : Ref) (source : Value) (excluded : List Key) :
    EvalM Unit := do
  match source with
  | .prim .undef | .prim .null => pure ()
  | _ => do
    let src ← toObjectValue source
    copyKeys target src excluded (← readObj src).ownKeys
  partial_fixpoint

/-- CopyDataProperties' key walk: each own enumerable key not excluded,
read through the source and *defined* on the target. -/
def copyKeys (target src : Ref) (excluded : List Key) : List Key → EvalM Unit
  | [] => pure ()
  | k :: rest => do
    if excluded.contains k then pure ()
    else
      -- `ownProperty` rather than `getOwnProperty`, so a String exotic
      -- object's synthesized indices are seen: `{ ..."ab" }` is two
      -- members.
      match (← readObj src).ownProperty k with
      | some prop =>
        if prop.enumerable then createDataProperty target k (← getProp (.obj src) k)
        else pure ()
      | none => pure ()
    copyKeys target src excluded rest
  partial_fixpoint

/-- ArgumentListEvaluation (13.3.8.1): the arguments left to right, a
`.spread` iterated in place. It replaces `evalExprs` at the three call
sites that admit a spread; a template's substitutions cannot have one and
keep `evalExprs`. -/
def evalArgs (env : Env) : List Expr → EvalM (List Value)
  | [] => pure []
  | .spread e :: rest => do
    let ir ← getIterator (← evalExpr env e)
    let vs ← iteratorToList ir
    let ws ← evalArgs env rest
    pure (vs ++ ws)
  | e :: rest => do
    let v ← evalExpr env e
    let vs ← evalArgs env rest
    pure (v :: vs)
  partial_fixpoint

/-- ArrayAccumulation (13.2.4.1) into an already-allocated array,
answering the next index. A hole advances the index and defines nothing,
which is what makes `1 in [1, , 2]` false; a spread is iterated and its
values defined one by one. -/
def evalArrayElements (env : Env) (r : Ref) (i : Nat) : List Expr → EvalM Nat
  | [] => pure i
  | .hole :: rest => evalArrayElements env r (i + 1) rest
  | .spread e :: rest => do
    let ir ← getIterator (← evalExpr env e)
    let vs ← iteratorToList ir
    let n ← defineFrom r i vs
    evalArrayElements env r n rest
  | e :: rest => do
    let v ← evalExpr env e
    createDataProperty r (Nat.repr i) v
    evalArrayElements env r (i + 1) rest
  partial_fixpoint

/-- CreateDataPropertyOrThrow at consecutive indices, answering the next
one. On a fresh array no definition can refuse. -/
def defineFrom (r : Ref) (i : Nat) : List Value → EvalM Nat
  | [] => pure i
  | v :: rest => do
    createDataProperty r (Nat.repr i) v
    defineFrom r (i + 1) rest
  partial_fixpoint

/-- AddEntriesFromIterable (24.1.1.2) for `Object.fromEntries`: each
value must be an object, its `"0"` is the key and its `"1"` the value,
and any throw between two steps closes the iterator. -/
def fromEntriesInto (ir : IteratorRecord) (obj : Ref) : EvalM Unit := do
  match ← iteratorStep ir with
  | none => pure ()
  | some e =>
    match ← attempt (do
      match e with
      | .obj _ => do
        let k ← getProp e "0"
        let v ← getProp e "1"
        createDataProperty obj (← toPropertyKey k) v
      | _ =>
        throwJsError .typeError
          s!"Iterator value {formatValue e} is not an entry object") with
    | .ok () => fromEntriesInto ir obj
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
  partial_fixpoint

/-- GroupBy (7.3.35) with `property` keys, for `Object.groupBy`: the
callback takes the value and the zero-based index, its answer goes
through ToPropertyKey, and each key's array is made on first sight — so
the answer's own key order is first-sight order. -/
def groupByInto (ir : IteratorRecord) (cb : Value) (groups : Ref) (k : Nat) :
    EvalM Unit := do
  match ← iteratorStep ir with
  | none => pure ()
  | some v =>
    match ← attempt (do
      let key ← toPropertyKey (← callFunction cb undefValue [v, Value.ofNat k])
      match ← getProp (.obj groups) key with
      | .prim .undef => do
        let arr ← newArray [v]
        createDataProperty groups key arr
      | arr => do
        let len ← toLengthValue (← getProp arr "length")
        pushElements arr len [v]) with
    | .ok () => groupByInto ir cb groups (k + 1)
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
  partial_fixpoint

/-- Evaluate an argument list, left to right. -/
def evalExprs (env : Env) : List Expr → EvalM (List Value)
  | [] => pure []
  | e :: rest => do
    let v ← evalExpr env e
    let vs ← evalExprs env rest
    pure (v :: vs)
  partial_fixpoint

/-- PropertyDefinitionEvaluation over an object literal's members, into
an already-allocated object: left to right, and within a member the key
before the value, so a repeated key keeps the last value and a throwing
key leaves nothing after it defined.

Every member is a *definition* rather than a write: `Obj.define`
replaces an accessor of the name rather than calling its setter, which is
what makes `{ get a() {}, a: 1 }` a data property. A method, a getter,
and a setter are each a `.method` closure whose home object is the
literal, so `super.x` inside one reads through the literal's prototype;
a getter and a setter of one name merge into one accessor property. -/
def evalPropDefs (env : Env) : List PropDef → Ref → EvalM Unit
  | [], _ => pure ()
  | .init key value :: rest, r => do
    -- CreateDataPropertyOrThrow, which is a *definition*: an object
    -- literal's member is writable, enumerable, and configurable
    -- whatever the prototype chain says. The key is NamedEvaluation's
    -- name, so `{ m: function () {} }.m.name` is `"m"` and
    -- `{ [k]: () => {} }` takes the key's ToPropertyKey.
    let k ← evalPropKey env key
    let v ← evalNamed env k.functionName value
    modifyObj r (fun o => o.define k (Property.ordinary v))
    evalPropDefs env rest r
  | .method kind key params body :: rest, r => do
    -- MethodDefinitionEvaluation with `enumerable: true` (15.4.5 step 6),
    -- which is where a literal's member differs from a class's: a class
    -- method is not enumerable, a literal's is. The name is SetFunctionName
    -- with the `get`/`set` prefix.
    let k ← evalPropKey env key
    let fname := match kind with
      | .method => k.functionName
      | .getter => "get " ++ k.functionName
      | .setter => "set " ++ k.functionName
    let f ← makeFunction { params, body, env, kind := .method, homeObject := some r } fname
    modifyObj r (fun o =>
      match kind with
      | .method => o.define k (Property.ordinary f)
      | .getter => o.defineAccessorHalf k (some f) none true true
      | .setter => o.defineAccessorHalf k none (some f) true true)
    evalPropDefs env rest r
  -- CopyDataProperties (7.3.26) with no excluded keys: every own
  -- enumerable key of the source, string and symbol both, *defined* on
  -- the literal — so a setter of that name on the literal is replaced
  -- rather than called.
  | .spread value :: rest, r => do
    copyDataProperties r (← evalExpr env value) []
    evalPropDefs env rest r
  -- B.3.1: `__proto__: v` sets `[[Prototype]]` when `v` is an object or
  -- `null`, and does nothing at all otherwise — no property is made.
  | .proto value :: rest, r => do
    match ← evalExpr env value with
    | .obj p => modifyObj r (fun o => { o with proto := some p })
    | .prim .null => modifyObj r (fun o => { o with proto := none })
    | _ => pure ()
    evalPropDefs env rest r
  partial_fixpoint

/-- An object literal member's key. A written key is already a string; a
computed one is its expression's value run through ToPropertyKey, which
is also how a numeric key gets its spelling and how `{ [s]: 1 }` gets a
symbol one. -/
def evalPropKey (env : Env) : PropKey → EvalM Key
  | .name s => pure (.str s)
  | .computed e => do toPropertyKey (← evalExpr env e)
  partial_fixpoint

/-- EvaluateCall's reference half (13.3.6.2 through 13.3.5.1): the
callee's value and the `this` a call through it passes. A property callee
passes its base as the receiver and evaluates that base *once*, which is
what `o.f()` and `o[k]()` need; a `super` callee passes the current
receiver rather than the parent; anything else passes `undefined`,
because nothing here has a `with` or a global object.

A tagged template shares this: it is EvaluateCall with a template object
in front of the substitutions, so a member tag gets its object as
`this`.

Both callers read the pair with `.1` and `.2` rather than destructuring
it in the bind: a pattern-matching bind puts a `match` on a pair between
`evalCallee` and `callFunction`, and `simp` pays for it — spelled this
way `Test/Tarski/CallSimpTest.lean` runs in the time it took before this
definition existed, and spelled the other way it took three times as
long (#34). -/
def evalCallee (env : Env) : Expr → EvalM (Value × Value)
  | .member object name => do
    let base ← evalExpr env object
    let f ← getProp base name
    pure (f, base)
  | .index object key => do
    let base ← evalExpr env object
    let k ← evalExpr env key
    requireReadableBase base
    let f ← getProp base (← toPropertyKey k)
    pure (f, base)
  | .privateMember object name => do
    let base ← evalExpr env object
    let f ← readPrivate env base name
    pure (f, base)
  -- `super.m()` is a method call on the *current* receiver: the function
  -- comes off the parent, the `this` it is handed does not.
  | .superMember name => do
    let (parent, receiver) ← superBase env
    let f ← superRead parent receiver name
    pure (f, receiver)
  | .superIndex key => do
    let (parent, receiver, k) ← superRef env key
    let f ← superRead parent receiver (← toPropertyKey k)
    pure (f, receiver)
  | callee => do
    let f ← evalExpr env callee
    pure (f, undefValue)
  partial_fixpoint

/-- SubstitutionEvaluation and TemplateStrings woven together: the cooked
string is built one substitution at a time, ToString running after each
expression is evaluated, so a later expression's throw comes after an
earlier value's `toString` has already run. The two lists are walked
together and the strings are one longer; a mismatch is a document the
decoder already refused, and answers what was built so far. -/
def evalTemplate (env : Env) : List String → List Expr → JsString → EvalM Value
  | [s], [], acc => pure (.prim (.str (acc ++ JsString.ofString s)))
  | s :: strs, e :: es, acc => do
    let v ← evalExpr env e
    let t ← toStringValue v
    evalTemplate env strs es (acc ++ JsString.ofString s ++ t)
  | _, _, acc => pure (.prim (.str acc))
  partial_fixpoint

/-- NamedEvaluation (8.6.2) as one definition rather than a hint
threaded through `evalExpr`: an anonymous function expression, arrow, or
class expression takes the name of the binding it is being given to, and
every other expression is evaluated as usual. The four call sites are
the specification's — a declarator, an assignment to an identifier, an
object literal's member, and a class field. -/
def evalNamed (env : Env) (name : String) : Expr → EvalM Value
  | .funcExpr none params body => makeFunction { params, body, env, kind := .ordinary } name
  | .arrow params (.block b) => makeFunction { params, body := b, env, kind := .arrow } name
  | .arrow params (.expr e) =>
    makeFunction { params, body := [.returnStmt (some e)], env, kind := .arrow } name
  | .classExpr cls => evalClass env cls name
  | e => evalExpr env e
  partial_fixpoint

/-- Get a property, walking the prototype chain. There is no fuel bound:
a cyclic chain is a program that does not terminate, which is `none`, and
that is the same answer the epic gives every other divergence.

Two own properties do not live in a property list. A string answers its
own `length` and its own index properties — the String exotic object's
`[[GetOwnProperty]]` — and every other key on it is read through
`String.prototype`. An array answers its own `length` out of its kind,
which is where the live length lives.

A Number, a Boolean, a String, or a Symbol base reads through its wrapper
prototype **without allocating a wrapper**: a Number's, a Boolean's, or a
Symbol's wrapper would have no own properties, and a String's own
properties are the ones answered above, so the answer is the same, and
the receiver a method call then gets is still the primitive, which is why
`thisNumberValue`, `thisStringValue`, and `thisSymbolValue` accept both. A
bigint base still answers `undefined`, `BigInt.prototype` being outside
this epic.

This is inside the fixpoint block because a getter is user code called
from here. It is no longer the walk itself, though: `getFrom` is, and
this is the dispatch onto it, so this one may join a simp set while
`getFrom` is unfolded a step at a time like every other heap
recursion. -/
def getProp (base : Value) (key : Key) : EvalM Value :=
  match base with
  | .prim .undef =>
    throwJsError .typeError s!"Cannot read properties of undefined (reading '{key}')"
  | .prim .null =>
    throwJsError .typeError s!"Cannot read properties of null (reading '{key}')"
  | .prim (.str s) =>
    if key == Key.str "length" then pure (Value.ofNat s.length)
    else
      match key.arrayIndex?.bind s.unitAt? with
      | some u => pure (.prim (.str u))
      | none => getFrom stringProtoRef key base
  | .prim (.num _) => getFrom numberProtoRef key base
  | .prim (.bool _) => getFrom booleanProtoRef key base
  | .sym _ => getFrom symbolProtoRef key base
  | .prim (.bigint _) => getFrom bigintProtoRef key base
  | .obj r => getFrom r key base
  partial_fixpoint

/-- OrdinaryGet (10.1.8.1): the prototype walk itself, carrying the
*receiver* the read started from. An own accessor property's getter is
called on that receiver rather than on the object the property was found
on, which is what makes an inherited getter see the instance; a getter-
less accessor reads `undefined`. A Number or a Boolean base starts the
walk at its wrapper prototype with the primitive as the receiver, which
is why `thisNumberValue` accepts one.

The own step is `Obj.ownProperty`, the one `[[GetOwnProperty]]`, so an
array's `length` and a String object's indices are answered here by the
same definition `findProperty` and `deleteProp` read.

The walk is `getFromUp`'s, not this one's: what recurses on the heap
rather than on syntax may never join a simp set, so the step is a
definition of its own and `getFrom` is free to be in one. -/
def getFrom (r : Ref) (key : Key) (receiver : Value) : EvalM Value := do
  let o ← readObj r
  if let .opaque kind := o.kind then throwCompletion (.unsupported kind)
  match o.ownProperty key with
  | some { slot := .accessor a, .. } =>
    match a.getter with
    | some g => callFunction g receiver []
    | none => pure undefValue
  | some { slot := .data v _, .. } => pure v
  | none =>
    match o.proto with
    | some p => getFromUp p key receiver
    | none => pure undefValue
  partial_fixpoint

/-- OrdinaryGet's last step, taken on the parent an object named. It is
the *only* recursive part of the read, which is why it is split out:
`getFrom` answers an own property without calling itself, so it may join
a simp set, and a read then costs one `rw [getFromUp]` per prototype link
it has to climb and nothing at all when it finds what it wants where it
started. -/
def getFromUp (parent : Ref) (key : Key) (receiver : Value) : EvalM Value :=
  getFrom parent key receiver
  partial_fixpoint

/-- The first own property under a key, starting at `r` and walking up:
what OrdinarySet reads to decide whether a write is allowed, and what
`in` and `Object.assign` ask for too. An array's `length` is synthesized
here — a non-enumerable, non-configurable data property whose value is
the live length and whose `[[Writable]]` is the kind's — because it is an
own property that does not live in the property list.

The step up is `findPropertyUp`'s, for the reason `getFrom` gives. -/
def findProperty (r : Ref) (key : Key) : EvalM (Option Property) := do
  let o ← readObj r
  match o.ownProperty key with
  | some p => pure (some p)
  | none =>
    match o.proto with
    | some p => findPropertyUp p key
    | none => pure none
  partial_fixpoint

/-- `findProperty`'s prototype step, split out for the reason
`getFromUp` is. -/
def findPropertyUp (parent : Ref) (key : Key) : EvalM (Option Property) :=
  findProperty parent key
  partial_fixpoint

/-- HasProperty (7.3.11): whether the key is anywhere on the chain. -/
def hasProperty (r : Ref) (key : Key) : EvalM Bool := do
  pure (← findProperty r key).isSome

/-- Set a property, OrdinarySet (10.1.9): the search from the base, then
the write on the receiver, which here is the base itself. Strict mode
throughout, so every refusal is a `TypeError` rather than a silent no-op.
Inside the fixpoint block because a setter anywhere on the chain is user
code, and so is ArraySetLength's coercion. -/
def setProp (base : Value) (key : Key) (v : Value) : EvalM Unit :=
  match base with
  | .obj r => do
    if let .opaque kind := (← readObj r).kind then throwCompletion (.unsupported kind)
    setFound (← findProperty r key) base key v
  | .prim _ =>
    throwJsError .typeError
      s!"Cannot set properties of {formatValue base} (setting '{key}')"
  | .sym _ =>
    throwJsError .typeError
      s!"Cannot set properties of {formatValue base} (setting '{key}')"
  partial_fixpoint

/-- OrdinarySetWithOwnDescriptor (10.1.9.2) once the chain has been
searched. An accessor found anywhere calls its setter on the receiver or
refuses; a non-writable data property found anywhere refuses; otherwise
the write lands on the receiver. -/
def setFound (found : Option Property) (receiver : Value) (key : Key) (v : Value) :
    EvalM Unit := do
  match found with
  | some { slot := .accessor a, .. } =>
    match a.setter with
    | some s => do
      let _ ← callFunction s receiver [v]
      pure ()
    | none =>
      throwJsError .typeError
        s!"Cannot set property {key} of #<Object> which has only a getter"
  | some { slot := .data _ false, .. } =>
    throwJsError .typeError
      s!"Cannot assign to read only property '{key}' of object '#<Object>'"
  | _ => writeOnReceiver receiver key v
  partial_fixpoint

/-- Steps 2–3 of OrdinarySetWithOwnDescriptor with a data or absent
holder: an own accessor or own non-writable property on the receiver —
read through `[[GetOwnProperty]]`, so a synthesized one counts —
refuses, an own writable one keeps its attributes and takes the value,
and a missing one is created subject to `[[Extensible]]`.

An array's own `length` is the one key whose write is not a property
write: assigning to it truncates or grows through ArraySetLength, and
assigning to an index at or past the end grows the length to hold it —
unless `length` is non-writable, in which case the write is refused as a
read-only property is. -/
def writeOnReceiver (receiver : Value) (key : Key) (v : Value) : EvalM Unit := do
  match receiver with
  | .obj r => do
    let o ← readObj r
    match o.ownProperty key with
    | some { slot := .accessor _, .. } =>
      throwJsError .typeError s!"Cannot redefine property: {key}"
    | some { slot := .data _ false, .. } =>
      throwJsError .typeError
        s!"Cannot assign to read only property '{key}' of object '#<Object>'"
    | _ =>
      match o.kind with
      | .array len lengthWritable =>
        if key == Key.str "length" then setArrayLength r o v
        else
          match key.arrayIndex? with
          | some i =>
            if len ≤ i && !lengthWritable then
              throwJsError .typeError
                "Cannot assign to read only property 'length' of object '#<Object>'"
            else if (o.ownProperty key).isNone && !o.extensible then
              throwJsError .typeError s!"Cannot add property {key}, object is not extensible"
            else
              writeObj r { o.setOwn key v with kind := .array (max len (i + 1)) lengthWritable }
          | none =>
            if (o.ownProperty key).isNone && !o.extensible then
              throwJsError .typeError s!"Cannot add property {key}, object is not extensible"
            else writeObj r (o.setOwn key v)
      -- A wrapper object takes an ordinary write like any other object: its
      -- `[[NumberData]]` is a field, not a property, so nothing can reach it.
      | _ =>
        if (o.ownProperty key).isNone && !o.extensible then
          throwJsError .typeError s!"Cannot add property {key}, object is not extensible"
        else writeObj r (o.setOwn key v)
  | .prim _ =>
    throwJsError .typeError
      s!"Cannot set properties of {formatValue receiver} (setting '{key}')"
  | .sym _ =>
    throwJsError .typeError
      s!"Cannot set properties of {formatValue receiver} (setting '{key}')"
  partial_fixpoint

/-- ArraySetLength (10.4.2.4) as a *write* to `xs.length`. The value is
coerced first — ToUint32 of ToNumber, and anything else is a
`RangeError` — because a poisoned `valueOf` must run before any other
check; then `length`'s own `[[Writable]]` is consulted; then the
elements are dropped from the top down, stopping at the first
non-configurable one, whose index fixes the length that is actually
written and whose refusal is then reported. -/
def setArrayLength (r : Ref) (o : Obj) (v : Value) : EvalM Unit := do
  match uint32Of? (← toNumberValue v) with
  | none => throwJsError .rangeError "Invalid array length"
  | some n =>
    match o.arrayLength? with
    | some (_, false) =>
      throwJsError .typeError
        "Cannot assign to read only property 'length' of object '#<Object>'"
    | _ =>
      let (o', reached) := o.truncate n
      writeObj r o'
      if reached == n then pure ()
      else
        throwJsError .typeError
          "Cannot assign to read only property 'length' of object '#<Object>'"
  partial_fixpoint

/-- `Array.prototype.push`'s writes, left to right, each through
`setProp` so that the array's `length` grows with them. -/
def pushElements (arr : Value) (i : Nat) : List Value → EvalM Unit
  | [] => pure ()
  | v :: rest => do
    setProp arr (Nat.repr i) v
    pushElements arr (i + 1) rest
  partial_fixpoint

/-- `Array.prototype.join`'s fold: each element ToString'd, `undefined`
and `null` contributing the empty string, joined by the separator. It
recurses on the length rather than on syntax, so its equation is `rw`'s
and never a simp set's. -/
def joinElements (arr : Value) (i len : Nat) (sep : JsString) : EvalM JsString := do
  if i < len then
    let s ← match ← getProp arr (Nat.repr i) with
      | .prim .undef => pure (JsString.ofString "")
      | .prim .null => pure (JsString.ofString "")
      | v => toStringValue v
    let rest ← joinElements arr (i + 1) len sep
    pure (if i + 1 < len then s ++ sep ++ rest else s ++ rest)
  else pure (JsString.ofString "")
  partial_fixpoint

/-- ToPrimitive (7.1.1). A primitive — a `JsVal` or a symbol — is
itself; an object is asked for its `@@toPrimitive` handler first, and
falls back to OrdinaryToPrimitive only when that handler is `undefined`
or `null`: `valueOf` then `toString` under the number and default hints,
`toString` then `valueOf` under the string one. The first callable
method whose result is a primitive wins, and a `TypeError` if neither
gives one. A handler that is present, not nullish, and not callable is
GetMethod's `TypeError`, and neither method is asked.

The answer is a `Value` rather than a `JsVal` because a symbol is a
primitive ToPrimitive returns unchanged — `toPropertyKey(Object(sym))`
must yield the symbol — and the consumers that have no symbol to give
(`toStringValue`, `toNumberValue`, the operators) each raise the refusal
of their own. It is never `.obj`. -/
def toPrimitive (hint : PrimHint) (v : Value) : EvalM Value :=
  match v with
  | .prim _ => pure v
  | .sym _ => pure v
  | .obj _ => do
    -- GetMethod(v, @@toPrimitive) (7.1.1 step 2.a–c): a nullish handler
    -- is no handler, a callable one is called with the hint's name and
    -- must answer a primitive, and anything else is GetMethod's refusal.
    match ← getProp v WellKnownSymbol.toPrimitive.key with
    | .prim .undef | .prim .null =>
      match ← primitiveFrom v (hintOrder hint).1 with
      | some p => pure p
      | none =>
        match ← primitiveFrom v (hintOrder hint).2 with
        | some p => pure p
        | none => throwJsError .typeError "Cannot convert object to primitive value"
    | handler =>
      if ← isCallable handler then
        match ← callFunction handler v [.prim (.str hint.name)] with
        | .obj _ => throwJsError .typeError "Cannot convert object to primitive value"
        | p => pure p
      else throwJsError .typeError "not a function"
  partial_fixpoint

/-- ToString on values: ToPrimitive with hint string, then ToString on
the primitive. `String(v)`, `join`, and the `Error` constructor's
`message` all spell it this way. A symbol has no ToString: 7.1.17 step 2
is a `TypeError`, which is why `String(sym)` is the `String`
constructor's own arm rather than this. -/
def toStringValue (v : Value) : EvalM JsString := do
  match ← toPrimitive .string v with
  | .prim p => pure (toStringPrim p)
  | .sym _ => throwJsError .typeError "Cannot convert a Symbol value to a string"
  | .obj _ => throwJsError .typeError "Cannot convert object to primitive value"
  partial_fixpoint

/-- One step of OrdinaryToPrimitive: call the named method on the object
if it has a callable one, and answer its result when that is a
primitive — a symbol among them. -/
def primitiveFrom (o : Value) (name : Key) : EvalM (Option Value) := do
  let m ← getProp o name
  if ← isCallable m then
    match ← callFunction m o [] with
    | .obj _ => pure none
    | p => pure (some p)
  else
    pure none
  partial_fixpoint

/-- ToPropertyKey (7.1.19): a symbol is a key as it stands, and
everything else is ToString of its ToPrimitive with the string hint. -/
def toPropertyKey (v : Value) : EvalM Key :=
  match v with
  | .sym s => pure (.sym s)
  | .prim p => pure (.str (toStringPrim p).toKey)
  | .obj _ => do
    match ← toPrimitive .string v with
    | .sym s => pure (.sym s)
    | .prim p => pure (.str (toStringPrim p).toKey)
    | .obj _ => throwJsError .typeError "Cannot convert object to primitive value"
  partial_fixpoint

/-- IteratorBindingInitialization for a list of single-name bindings
(8.6.2, through FunctionDeclarationInstantiation step 24): the
positional argument, `undefined` past the end of the list, and the
parameter's initializer in place of an argument that *is* `undefined` —
which is why `f(1, undefined)` runs the default and `f(1, null)` does
not. Each initializer is evaluated in the whole parameter scope, so it
sees every parameter to its left initialized and every one to its right
in its dead zone. -/
def initParams (env : Env) : List Param → List Value → EvalM Unit
  | [], _ => pure ()
  | p :: ps, args =>
    if p.rest then do
      -- A rest parameter takes everything left as a fresh array and ends
      -- the walk; the grammar puts it last and never defaults it.
      let arr ← newArray args
      bindPattern env .init p.target arr
    else do
      let (a, rest) := match args with
        | [] => (undefValue, ([] : List Value))
        | a :: as => (a, as)
      -- NamedEvaluation: `function f(g = function () {}) {}` names the
      -- default `g`, as a declarator's initializer is named. A pattern
      -- parameter's default names nothing.
      let v ← match p.default, a with
        | some d, .prim .undef =>
          match p.target with
          | .target (.ident n) => evalNamed env n d
          | _ => evalExpr env d
        | _, _ => pure a
      bindPattern env .init p.target v
      initParams env ps rest
  partial_fixpoint

/-- FunctionDeclarationInstantiation (10.2.11) over what this AST has,
and the one place a call's scope is built: the `arguments` object when
the function's own code spells the name, then the parameters' cells,
then their initializers, then the `var`s, then the body's own
declarations.

The `var`s take one of two branches. With no parameter initializer the
parameters' cells *are* the `var`s' (step 27), so `function f(a) { var
a; }` keeps the argument — that is `hoistVars`, skipping the parameter
names. With one present the `var`s get a scope of their own whose cells
start from the parameters' values (step 28) — that is `hoistVarsFrom`.

`arguments` is an immutable binding, as 10.2.11 step 19 makes it in
strict mode, so `arguments = 1` inside a function is the same refusal an
assignment to a `const` is. -/
def instantiateFunction (env : Env) (c : Closure) (args : List Value) : EvalM Env := do
  let withArgs ←
    if c.needsArguments then do
      let a ← makeArguments args
      let r ← allocCell { mutable := false, value := some a }
      pure ((argumentsName, r) :: env)
    else pure env
  let paramEnv ← allocParams withArgs c.params
  initParams paramEnv c.params args
  let names := Param.names c.params
  let hoisted ←
    if hasDefaults c.params then hoistVarsFrom paramEnv names [] (varNames c.body)
    else hoistVars paramEnv names (varNames c.body)
  instantiateBlock hoisted c.body
  partial_fixpoint

/-- Call a function. The callee's environment is its closure's, plus a
`this` binding for an ordinary function or a method (an arrow pushes
none, so `this` stays lexical), plus its home object when it has one,
plus the parameters, and then the body's own declarations. A class
constructor refuses to be called at all: `new` is its only entry. A `return` is an abrupt completion `catchReturn` turns back
into a value; a body that falls off the end answers `undefined`. -/
def callFunction (f : Value) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .prim _ => throwJsError .typeError "not a function"
  | .sym _ => throwJsError .typeError "not a function"
  | .obj r => do
    let o ← readObj r
    match o.callable with
    | none => throwJsError .typeError "not a function"
    | some (.native (.errorCtor k)) => do
      -- `Error("x")` is `new Error("x")`: an Error constructor called as
      -- a function constructs (20.5.1.1), because with no `new.target` it
      -- falls back to itself. Written out rather than delegated to
      -- `construct` — this is exactly what `construct`'s own errorCtor
      -- arm does after re-reading the same object — so that
      -- `callFunction` does not mention `construct`, or the two unfold
      -- through each other under `simp` and neither guard can stop it.
      -- `[[ErrorData]]` is what `Object.prototype.toString` reads.
      let fresh ← allocFromConstructor f k.protoRef
      modifyObj fresh (fun o => { o with kind := .error })
      callNative (.errorCtor k) (.obj fresh) args
    | some (.native .aggregateErrorCtor) => do
      -- `AggregateError(errors)` is `new AggregateError(errors)`, for the
      -- reason the seven above are, and written out for the same one.
      let fresh ← allocFromConstructor f aggregateErrorProtoRef
      modifyObj fresh (fun o => { o with kind := .error })
      callNative .aggregateErrorCtor (.obj fresh) args
    | some (.native n) => callNative n thisArg args
    | some (.bound b) => callBound b args
    | some (.closure c) => do
      let withThis ←
        match c.kind with
        | .arrow => pure c.env
        | .ordinary | .method => do
          let tr ← allocCell { mutable := false, value := some thisArg }
          pure ((thisName, tr) :: c.env)
        | .classCtor _ _ =>
          throwJsError .typeError "Class constructor cannot be invoked without 'new'"
      -- A class element carries its home object, which is what `super.x`
      -- reads through; nothing else has one.
      let withHome ←
        match c.homeObject with
        | none => pure withThis
        | some h => do
          let hr ← allocCell { mutable := false, value := some (.obj h) }
          pure ((homeName, hr) :: withThis)
      -- `[[Call]]` has no NewTarget, and the closure's scope may hold an
      -- enclosing constructor's, so a function with its own `this`
      -- shadows it with `undefined`. An arrow keeps what it closed over.
      let withHome ←
        match c.kind with
        | .arrow => pure withHome
        | _ => do
          let ntr ← allocCell { mutable := false, value := some undefValue }
          pure ((newTargetName, ntr) :: withHome)
      -- FunctionDeclarationInstantiation: the `arguments` object, the
      -- parameters, the `var`s, and then the block's own declarations,
      -- whose cells are pushed last and so shadow a `var` of the same
      -- name, which is what makes `var f; function f() {}` end as the
      -- function.
      let inner ← instantiateFunction withHome c args
      catchReturn do
        let _ ← evalStmts inner c.body none
        pure undefValue
  partial_fixpoint

/-- `[[Call]]` of a bound function exotic object (10.4.1.1): the target,
with the bound `this` and the bound arguments in front of the call's own.

It is a definition of its own for the reason `getFromUp` is one. The
target is a *heap link*, so `simp` would unfold this under a `target` it
has not resolved and never stop; splitting the step out leaves
`callFunction`'s own equation free of that recursion, so it may still
join a simp set, and a bound call costs one `rw [callBound]` per link. -/
def callBound (b : BoundFunction) (args : List Value) : EvalM Value :=
  callFunction (.obj b.target) b.boundThis (b.boundArgs ++ args)
  partial_fixpoint

/-- ToNumber on values: ToPrimitive with the number hint, then ToNumber
on the primitive. The twin of `toStringValue`, and what every coercing
built-in argument goes through. A symbol is 7.1.4 step 1's
`TypeError`, and a BigInt step 2's: ToNumber never converts one, which is
what makes `Math.abs(1n)` and `+1n` throw. -/
def toNumberValue (v : Value) : EvalM Float := do
  match ← toPrimitive .number v with
  | .prim p =>
    if isBigIntPrim p then throwJsError .typeError "Cannot convert a BigInt value to a number"
    else pure (toNumberPrim p)
  | .sym _ => throwJsError .typeError "Cannot convert a Symbol value to a number"
  | .obj _ => throwJsError .typeError "Cannot convert object to primitive value"
  partial_fixpoint

/-- ToNumeric on values (7.1.3): ToPrimitive with the number hint, and
then a BigInt is itself and anything else its ToNumber. `++` and `--`
are what ask. -/
def toNumericValue (v : Value) : EvalM JsVal := do
  match ← toPrimitive .number v with
  | .prim p => pure (toNumericPrim p)
  | .sym _ => throwJsError .typeError "Cannot convert a Symbol value to a number"
  | .obj _ => throwJsError .typeError "Cannot convert object to primitive value"
  partial_fixpoint

/-- ToIntegerOrInfinity on values, 7.1.5: ToNumber first — so a user
`valueOf` runs, and runs *before* any range check the caller makes — then
the library's own truncation. `none` is either infinity, which every
caller here reports as its own `RangeError`. -/
def toIntegerOrInfinityValue (v : Value) : EvalM (Option Int) := do
  pure (Number.FloatOps.integerOrInfinity? (← toNumberValue v))
  partial_fixpoint

/-- A whole argument list coerced to Numbers, left to right. `Math.max`
and `Math.min` need this rather than a fold that coerces lazily: the
specification coerces *every* argument before comparing any, so a user
`valueOf` after one that answered NaN still runs. -/
def toNumberValues : List Value → EvalM (List Float)
  | [] => pure []
  | v :: rest => do
    let x ← toNumberValue v
    let xs ← toNumberValues rest
    pure (x :: xs)
  partial_fixpoint

/-- A whole argument list coerced to Strings, left to right:
`toNumberValues`'s twin, and what `console.log` joins with a space. The
recursion is explicit for the reason its twin's is — a `mapM` inside the
fixpoint block would need its own monotonicity lemma. -/
def toStringValues : List Value → EvalM (List JsString)
  | [] => pure []
  | v :: rest => do
    let x ← toStringValue v
    let xs ← toStringValues rest
    pure (x :: xs)
  partial_fixpoint

/-- The shared body of the eight unary `Math` members: ToNumber of the
first argument through one of the library's operations. A missing
argument is `undefined`, hence NaN, which is what makes `Math.abs()`
NaN. -/
def mathUnary (f : Float → Float) (args : List Value) : EvalM Value := do
  pure (.prim (.num (f (← toNumberValue (args.headD undefValue)))))
  partial_fixpoint

/-- `Number`'s argument. A *missing* `value` is `+0`, while a `value` that
is present and `undefined` is NaN, so the two cannot share one default.
The conversion is ToNumeric, not ToNumber (21.1.1.1 step 1): `Number(1n)`
is the one place a BigInt becomes the Number nearest it. -/
def numberArg : List Value → EvalM Float
  | [] => pure 0.0
  | v :: _ => do
    match ← toNumericValue v with
    | .bigint i => pure (floatOfInt i)
    | p => pure (toNumberPrim p)
  partial_fixpoint

/-- What `new` does to a native that differs from calling it. Only the two
wrappers do: `Number(v)` answers the Number and `new Number(v)` a wrapper
object around it, off one conversion. The `Error` constructors are
answered by `construct` itself, which allocates the receiver they fill
in; `Object` and `Array` allocate here.

**Each allocation honours NewTarget**, so `class A extends Array {}`
gives its instances `A.prototype` and `class N extends Number {}` gives
them `N.prototype`; the intrinsic prototype is only the fallback. -/
def constructNative (n : NativeFn) (newTarget : Value) (args : List Value) : EvalM Value :=
  match n with
  -- 20.4.1: `Symbol` has a `[[Construct]]`, and all it does is refuse.
  | .symbolCtor => throwJsError .typeError "Symbol is not a constructor"
  -- 21.2.1.1 step 1: a NewTarget is the refusal.
  | .bigint _ => throwJsError .typeError "BigInt is not a constructor"
  | .temporal g => constructTemporal g newTarget args
  -- 27.1.3.1.1: abstract. NewTarget being `Iterator` itself is the one
  -- `new` that refuses; a subclass's instance is an ordinary object.
  | .iteratorCtor =>
    if newTarget == .obj iteratorCtorRef then
      throwJsError .typeError "Abstract class Iterator not directly constructable"
    else do pure (.obj (← allocFromConstructor newTarget iteratorProtoRef))
  | .numberCtor => do
    let x ← numberArg args
    let proto ← allocFromConstructor newTarget numberProtoRef
    modifyObj proto (fun o => { o with kind := .number x })
    pure (.obj proto)
  | .booleanCtor => do
    let b := toBooleanPrim (args.headD undefValue)
    let proto ← allocFromConstructor newTarget booleanProtoRef
    modifyObj proto (fun o => { o with kind := .boolean b })
    pure (.obj proto)
  | .stringCtor => do
    -- StringCreate (10.4.3.4): `length` is a real own property, defined
    -- once, so it lands ahead of anything a subclass constructor adds.
    let s ← match args with
      | [] => pure (JsString.ofString "")
      | v :: _ => toStringValue v
    let r ← allocFromConstructor newTarget stringProtoRef
    modifyObj r (fun o =>
      { o with
        kind := .string s,
        properties := ("length", Property.constant (Value.ofNat s.length)) :: o.properties })
    pure (.obj r)
  | .objectCtor =>
    -- `new Object(v)` with a non-nullish `v` answers `v` itself, exactly
    -- as `Object(v)` does, and NewTarget does not enter.
    match args with
    | [] => do pure (.obj (← allocFromConstructor newTarget objectProtoRef))
    | .prim .undef :: _ => do pure (.obj (← allocFromConstructor newTarget objectProtoRef))
    | .prim .null :: _ => do pure (.obj (← allocFromConstructor newTarget objectProtoRef))
    | _ => callNative .objectCtor undefValue args
  | .arrayCtor => do
    -- ArrayCreate is the native's; only the prototype link is NewTarget's,
    -- so the array is re-pointed rather than copied into a second one.
    let arr ← callNative .arrayCtor undefValue args
    match arr with
    | .obj a => do
      match ← getProp newTarget "prototype" with
      | .obj p => do
        modifyObj a (fun o => { o with proto := some p })
        pure arr
      | _ => pure arr
    | v => pure v
  | _ => callNative n undefValue args
  partial_fixpoint

/-- ToLength (7.1.20) on a value, the length `apply` and every member of
`Array.prototype` read off an array-like: ToNumber — so a user `valueOf`
runs, once — then the library's `tsToLength`, ToIntegerOrInfinity
**clamped into `[0, 2^53 - 1]`**. That clamp is what makes
`push.call({ length: 2 ** 53 })` write `2 ** 53 - 1` back rather than
refuse, and it puts `+∞` at the limit and `-∞` at `+0`, as the
specification does.

A caller that would then *walk* that length has to refuse first, since a
walk of 2^53 - 1 reads never comes back: every member of `Array.prototype`
that grows past the limit throws before it writes, and `apply`'s
CreateListFromArrayLike refuses a `length` that is 2^32 or more. -/
def toLengthValue (v : Value) : EvalM Nat := do
  pure (Number.FloatOps.tsToLength (← toNumberValue v))
  partial_fixpoint

/-- LengthOfArrayLike (7.3.19): ToLength of `Get(O, "length")`. An Array
exotic object answers from its kind rather than through the read — which
is the *same* answer, `getFrom` special-casing exactly that key — so the
reduction tests' path through `push` does not acquire a `toLengthValue`
step it would have to discharge. Every other object, an array-like among
them, takes the read. -/
def lengthOfArrayLike (r : Ref) : EvalM Nat := do
  match (← readObj r).kind with
  | .array n _ => pure n
  | _ => toLengthValue (← getProp (.obj r) "length")
  partial_fixpoint

/-- CreateListFromArrayLike (7.3.18): the index properties `0 … len - 1`,
read through `getProp` so that a getter runs. `joinElements`'s twin, and
`rw`'s for the same reason — it recurses on a length the heap named. -/
def listFromArrayLike (arr : Value) (i len : Nat) : EvalM (List Value) := do
  if i < len then do
    let v ← getProp arr (Nat.repr i)
    let rest ← listFromArrayLike arr (i + 1) len
    pure (v :: rest)
  else pure []
  partial_fixpoint

/-- One field of a descriptor object: `HasProperty` then `Get`, which is
the pair 6.2.6.5 performs for each of the six. `none` is the field being
absent, which is not the same as its being `undefined`. -/
def descriptorField (r : Ref) (key : Key) : EvalM (Option Value) := do
  if ← hasProperty r key then pure (some (← getProp (.obj r) key)) else pure none
  partial_fixpoint

/-- ToPropertyDescriptor (6.2.6.5). The six fields are read in the
specification's order, and `get` is checked before `set` is read, so a
poisoned descriptor object's methods run in the order an engine runs
them. Both kinds of field at once is the last refusal. -/
def toDescriptor (v : Value) : EvalM Descriptor := do
  match v with
  | .obj r => do
    let enumerable ← descriptorField r "enumerable"
    let configurable ← descriptorField r "configurable"
    let value ← descriptorField r "value"
    let writable ← descriptorField r "writable"
    let getter ← descriptorField r "get"
    match getter with
    | some g =>
      if !(← isCallable g) && g != undefValue then
        throwJsError .typeError s!"Getter must be a function: {formatValue g}"
    | none => pure ()
    let setter ← descriptorField r "set"
    match setter with
    | some t =>
      if !(← isCallable t) && t != undefValue then
        throwJsError .typeError s!"Setter must be a function: {formatValue t}"
    | none => pure ()
    let d : Descriptor :=
      { value, getter, setter,
        writable := writable.map toBooleanPrim,
        enumerable := enumerable.map toBooleanPrim,
        configurable := configurable.map toBooleanPrim }
    if d.isAccessor && d.isData then
      throwJsError .typeError
        ("Invalid property descriptor. Cannot both specify accessors and a value or " ++
          "writable attribute")
    else pure d
  | _ =>
    throwJsError .typeError s!"Property description must be an object: {formatValue v}"
  partial_fixpoint

/-- The refusal a rejected `[[DefineOwnProperty]]` reports: the
not-extensible message when the key is new and the object is closed, and
the redefinition message otherwise. -/
def refuseDefine (o : Obj) (key : Key) : EvalM Unit :=
  if (o.ownProperty key).isNone && !o.extensible then
    throwJsError .typeError s!"Cannot define property {key}, object is not extensible"
  else throwJsError .typeError s!"Cannot redefine property: {key}"

/-- ArraySetLength (10.4.2.4) as a *definition* of `length`. A descriptor
with no `[[Value]]` only changes attributes, and the one attribute an
array's `length` has is its writability; a descriptor with one coerces
first (a `RangeError` for anything that is not a uint32), then consults
that writability, then truncates from the top down, and reports the first
non-configurable element as a refusal after writing the length the scan
reached. -/
def defineArrayLength (r : Ref) (o : Obj) (len : Nat) (lengthWritable : Bool)
    (d : Descriptor) : EvalM Unit := do
  match d.value with
  | none =>
    if d.isAccessor || d.enumerable == some true || d.configurable == some true then
      throwJsError .typeError "Cannot redefine property: length"
    else if d.writable == some true && !lengthWritable then
      throwJsError .typeError "Cannot redefine property: length"
    else
      match d.writable with
      | some w => writeObj r { o with kind := .array len (lengthWritable && w) }
      | none => pure ()
  | some v => do
      -- The coercion and its `RangeError` are 10.4.2.4 steps 3–5, and
      -- they come **before** the attribute table of step 12: a
      -- `{ value: -1, configurable: true }` is the `RangeError`, not the
      -- refusal the `configurable` alone would be. The two coercions the
      -- steps spell are one here (lakatos-ts/lakatos#520).
      let n ← match uint32Of? (← toNumberValue v) with
        | none => throwJsError .rangeError "Invalid array length"
        | some n => pure n
      if d.isAccessor || d.enumerable == some true || d.configurable == some true then
        throwJsError .typeError "Cannot redefine property: length"
      -- A non-writable `length` refuses a different value and refuses
      -- `writable: true` (10.1.6.3 step 5.e), whatever the value.
      else if !lengthWritable && d.writable == some true then
        throwJsError .typeError "Cannot redefine property: length"
      else if len ≤ n then
        if !lengthWritable && n != len then
          throwJsError .typeError "Cannot redefine property: length"
        else
          writeObj r { o with kind := .array n (lengthWritable && d.writable.getD true) }
      else if !lengthWritable then
        throwJsError .typeError "Cannot redefine property: length"
      else do
        let (o', reached) := o.truncate n
        writeObj r { o' with kind := .array reached (lengthWritable && d.writable.getD true) }
        if reached == n then pure ()
        else throwJsError .typeError "Cannot redefine property: length"
  partial_fixpoint

/-- DefinePropertyOrThrow (7.3.8) over `Obj.applyDescriptor`, with the
Array exotic object's `[[DefineOwnProperty]]` (10.4.2.1) in front of it:
`length` is ArraySetLength's, an index at or past a non-writable length
is refused, and an index that lands past the end grows the length. -/
def definePropertyOrThrow (r : Ref) (key : Key) (d : Descriptor) : EvalM Unit := do
  let o ← readObj r
  match o.arrayLength? with
  | some (len, lengthWritable) =>
    if key == Key.str "length" then defineArrayLength r o len lengthWritable d
    else
      match key.arrayIndex? with
      | some i =>
        if len ≤ i && !lengthWritable then
          throwJsError .typeError s!"Cannot redefine property: {key}"
        else
          match o.applyDescriptor key d with
          | none => refuseDefine o key
          | some o' =>
            writeObj r
              (if len ≤ i then { o' with kind := .array (i + 1) lengthWritable } else o')
      | none =>
        match o.applyDescriptor key d with
        | none => refuseDefine o key
        | some o' => writeObj r o'
  | none =>
    match o.applyDescriptor key d with
    | none => refuseDefine o key
    | some o' => writeObj r o'
  partial_fixpoint

/-- ObjectDefineProperties (20.1.2.3.1) step 5: **every** descriptor is
read before any is applied, so a descriptor object whose later getter
throws leaves nothing defined. -/
def readDescriptors (props : Ref) : List Key → EvalM (List (Key × Descriptor))
  | [] => pure []
  | k :: rest => do
    match (← readObj props).ownProperty k with
    | some p =>
      if p.enumerable then do
        let d ← toDescriptor (← getProp (.obj props) k)
        pure ((k, d) :: (← readDescriptors props rest))
      else readDescriptors props rest
    | none => readDescriptors props rest
  partial_fixpoint

/-- ObjectDefineProperties step 6: the definitions, in the order they
were read. -/
def applyDescriptors (r : Ref) : List (Key × Descriptor) → EvalM Unit
  | [] => pure ()
  | (k, d) :: rest => do
    definePropertyOrThrow r k d
    applyDescriptors r rest
  partial_fixpoint

/-- ObjectDefineProperties, what both `Object.defineProperties` and
`Object.create`'s second argument run. -/
def defineProperties (target : Value) (propsVal : Value) : EvalM Value := do
  match target with
  | .obj r => do
    let props ← toObjectValue propsVal
    let ds ← readDescriptors props (← readObj props).ownKeys
    applyDescriptors r ds
    pure target
  | _ => throwJsError .typeError "Object.defineProperties called on non-object"
  partial_fixpoint

/-- EnumerableOwnProperties (7.3.23) for `Object.values` and
`Object.entries`: every own key is re-read before its value is taken,
because a getter already run may have deleted a later key or made it
non-enumerable. -/
def enumerableOwn (r : Ref) (wantKey : Bool) : List String → EvalM (List Value)
  | [] => pure []
  | k :: rest => do
    match (← readObj r).ownProperty k with
    | some p =>
      if p.enumerable then do
        let v ← getProp (.obj r) k
        let entry ← if wantKey then newArray [.prim (.str k), v] else pure v
        pure (entry :: (← enumerableOwn r wantKey rest))
      else enumerableOwn r wantKey rest
    | none => enumerableOwn r wantKey rest
  partial_fixpoint

/-- `Object.assign`'s inner loop: each enumerable own key of one source
read with `Get` and written with `Set`, so a getter on the source and a
setter on the target both run. -/
def assignKeys (target : Value) (source : Ref) : List Key → EvalM Unit
  | [] => pure ()
  | k :: rest => do
    match (← readObj source).ownProperty k with
    | some p =>
      if p.enumerable then do
        let v ← getProp (.obj source) k
        setProp target k v
      else pure ()
    | none => pure ()
    assignKeys target source rest
  partial_fixpoint

/-- `Object.assign`'s outer loop; a nullish source is skipped. -/
def assignSources (target : Value) : List Value → EvalM Unit
  | [] => pure ()
  | v :: rest => do
    match v with
    | .prim .undef => pure ()
    | .prim .null => pure ()
    | _ => do
      let source ← toObjectValue v
      assignKeys target source (← readObj source).ownKeys
    assignSources target rest
  partial_fixpoint

/-- `Object.getOwnPropertyDescriptors`' loop: one descriptor object per
own key, each an ordinary data property of the answer. -/
def descriptorsInto (source target : Ref) : List Key → EvalM Unit
  | [] => pure ()
  | k :: rest => do
    match (← readObj source).ownProperty k with
    | some p => do
      let d ← fromProperty p
      modifyObj target (fun o => o.define k (Property.ordinary d))
    | none => pure ()
    descriptorsInto source target rest
  partial_fixpoint

/-- Run a built-in.

`.errorCtor` is the shared body of the seven `Error` constructors: it
sets `message` on the object it was handed, when an argument other than
`undefined` was given, and answers that object. It never allocates, so
`new E(m)` and `E(m)` differ only in who allocates — which is what lets
`construct` hand it a fresh object and `callFunction` route to
`construct`. The `options` argument, and so `cause`, is ignored; there is
no `stack`.

`.errorToString` is `Error.prototype.toString`: `name` and `message` off
the receiver, each defaulting when absent, joined by `": "` unless one of
them is empty. The uncaught-error report runs this same algorithm, which
is the reason it is exposed at all.

The rest are lakatos-ts/lakatos#380's floor. `String(v)` is ToString and nothing else;
`new String(v)` is `constructNative`'s, and the two differ only there, as
`Number`'s two spellings do. `Object(v)` is an ordinary object for a
nullish argument and ToObject otherwise — the argument itself for an
object, and the wrapper for a Number, a Boolean, or a String.
`Object.keys` is ToObject and then OrdinaryOwnPropertyKeys, so a string's
answer is its index keys and a Number's is empty. `push` and `join` are
generic over an array-like, as the whole of `Array.prototype` is;
`callArrayNative` holds the rest of it. A missing argument is `undefined`
throughout.

`Number` and `Boolean` called as functions are their conversions;
`constructNative` is what `new` does instead. The four `Number`
predicates do **not** coerce — `Number.isNaN("NaN")` is `false` — while
every `Math` member does, through `toNumberValue`. `Math.max` and
`Math.min` coerce every argument first and then fold the library's binary
`tsMax`/`tsMin` from the identities its header names, `-∞` and `+∞`, so
the empty call answers an infinity and a NaN anywhere propagates.
`Math.pow` is `tsPow`, the same definition `**` is, and carries the same
limit on a non-integral exponent (#13).

`Number.prototype.toString` is the library's `toRadixString`, and the
`toFixed` family is the library's three formatters. Each arm keeps the
**specification's step order** where test262 observes it: a poisoned
argument is coerced, and so throws, before any range check; a non-finite
`this` short-circuits `toExponential` and `toPrecision` before their range
check but not `toFixed`, so `Infinity.toExponential(200)` is `Infinity`
while `NaN.toFixed(Infinity)` throws. `toLocaleString` is `toString()`:
there is no locale here, ECMA-402 being outside the epic. -/
def callNative (f : NativeFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .errorCtor _ => do
    match args with
    | [] => pure thisArg
    | .prim .undef :: _ => do
      installErrorCause thisArg (args[1]?.getD undefValue)
      pure thisArg
    | m :: _ => do
      -- CreateNonEnumerableDataPropertyOrThrow (20.5.1.1 step 4): a
      -- *definition*, and a non-enumerable one, so `Object.keys(e)` is
      -- empty and no prototype setter can intercept it.
      let msg ← toStringValue m
      match thisArg with
      | .obj r => modifyObj r (fun o => o.define "message" (Property.method (.prim (.str msg))))
      | _ => pure ()
      installErrorCause thisArg (args[1]?.getD undefValue)
      pure thisArg
  | .errorToString =>
    match thisArg with
    | .obj _ => do
      let name ← match ← getProp thisArg "name" with
        | .prim .undef => pure (JsString.ofString "Error")
        | v => toStringValue v
      let msg ← match ← getProp thisArg "message" with
        | .prim .undef => pure (JsString.ofString "")
        | v => toStringValue v
      if name.isEmpty then pure (.prim (.str msg))
      else if msg.isEmpty then pure (.prim (.str name))
      else pure (.prim (.str (name ++ JsString.ofString ": " ++ msg)))
    | _ => throwJsError .typeError "Error.prototype.toString called on non-object"
  | .stringCtor =>
    -- 22.1.1.1 step 1.a: `String(sym)` is SymbolDescriptiveString, the
    -- one route from a symbol to a string that is not a `TypeError`.
    match args with
    | [] => pure (.prim (.str ""))
    | .sym sy :: _ => pure (.prim (.str sy.descriptiveString))
    | v :: _ => do pure (.prim (.str (← toStringValue v)))
  | .objectCtor =>
    match args with
    | [] => do pure (.obj (← newObject))
    | .prim .undef :: _ => do pure (.obj (← newObject))
    | .prim .null :: _ => do pure (.obj (← newObject))
    -- Everything else is ToObject: an object is itself, and a Number, a
    -- Boolean, or a String is its wrapper.
    | v :: _ => do pure (.obj (← toObjectValue v))
  | .objectIs =>
    pure (.prim (.bool (sameValueValue (args[0]?.getD undefValue) (args[1]?.getD undefValue))))
  | .objectKeys => do
    -- ToObject like every other arm: a string's wrapper has its indices
    -- as enumerable own properties, so `Object.keys("ab")` is `["0","1"]`.
    let r ← toObjectValue (args[0]?.getD undefValue)
    newArray ((← readObj r).enumerableKeys.map (fun k => .prim (.str (JsString.ofString k))))
  | .objectHasOwnProperty =>
    match thisArg with
    -- ToPropertyKey is step 1 and ToObject step 2 (20.1.3.2), so every
    -- arm converts the key before it looks at the receiver, and a
    -- `toString` on the key runs — and may throw — whatever `this` is.
    --
    -- ToObject of a Number or a Boolean has no own properties, so the
    -- answer is `false`.
    | .prim (.num _) | .prim (.bool _) => do
      let _ ← toPropertyKey (args[0]?.getD undefValue)
      pure (.prim (.bool false))
    -- A string's wrapper *does* have own properties, and they are a
    -- function of the string alone, so the answer costs no allocation
    -- either.
    | .prim (.str s) => do
      let key ← toPropertyKey (args[0]?.getD undefValue)
      pure (.prim (.bool ((Obj.stringWrapper none s).hasOwn key)))
    | .obj r => do
      let key ← toPropertyKey (args[0]?.getD undefValue)
      pure (.prim (.bool ((← readObj r).hasOwn key)))
    | .sym _ => do
      let _ ← toPropertyKey (args[0]?.getD undefValue)
      pure (.prim (.bool false))
    -- `null`, `undefined`, and a bigint: ToObject's refusal, but only
    -- after the key's conversion has had its say.
    | .prim _ => do
      let _ ← toPropertyKey (args[0]?.getD undefValue)
      let _ ← toObjectValue thisArg
      pure (.prim (.bool false))
  | .arrayCtor =>
    -- `Array(n)` with one Number argument is a length, not an element;
    -- every other argument list is the elements themselves.
    match args with
    | [.prim (.num x)] =>
      match uint32Of? x with
      | none => throwJsError .rangeError "Invalid array length"
      | some n => newArrayOfLength n
    | vs => newArray vs
  | .arrayIsArray =>
    match args[0]?.getD undefValue with
    | .obj r => do pure (.prim (.bool (← readObj r).isArray))
    | _ => pure (.prim (.bool false))
  -- `push` and `join` stay here rather than moving to `callArrayNative`
  -- with the other twenty-nine: `Test/Tarski/ArraySimpTest.lean` reduces
  -- a `push` through this match, and nothing else in the Array surface
  -- is in a proof today.
  | .arrayPush => do
    -- 23.1.3.23, generic over an array-like. The final `length` write is
    -- observable — a zero-argument `push` on an array whose `length` is
    -- non-writable throws — so it happens whatever `args` is.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if maxArrayLength < len + args.length then
      throwJsError .typeError "Array length exceeds 2**53 - 1"
    else do
      pushElements (.obj o) len args
      setProp (.obj o) "length" (Value.ofNat (len + args.length))
      pure (Value.ofNat (len + args.length))
  | .arrayJoin => do
    -- 23.1.3.18, generic over an array-like.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let sep ← match args with
      | [] => pure (JsString.ofString ",")
      | .prim .undef :: _ => pure (JsString.ofString ",")
      | v :: _ => toStringValue v
    pure (.prim (.str (← joinElements (.obj o) 0 len sep)))
  | .numberCtor => do pure (.prim (.num (← numberArg args)))
  | .numberIsFinite =>
    match args[0]?.getD undefValue with
    | .prim (.num x) => pure (.prim (.bool (Number.FloatOps.tsIsFinite x)))
    | _ => pure (.prim (.bool false))
  | .numberIsInteger =>
    match args[0]?.getD undefValue with
    | .prim (.num x) => pure (.prim (.bool (Number.FloatOps.tsIsInteger x)))
    | _ => pure (.prim (.bool false))
  | .numberIsNaN =>
    match args[0]?.getD undefValue with
    | .prim (.num x) => pure (.prim (.bool (Number.FloatOps.tsIsNaN x)))
    | _ => pure (.prim (.bool false))
  | .numberIsSafeInteger =>
    match args[0]?.getD undefValue with
    | .prim (.num x) => pure (.prim (.bool (Number.FloatOps.tsIsSafeInteger x)))
    | _ => pure (.prim (.bool false))
  | .numberToString => do
    let x ← thisNumberValue "toString" thisArg
    match args with
    | [] => pure (.prim (.str (Number.toDecimalString x)))
    | .prim .undef :: _ => pure (.prim (.str (Number.toDecimalString x)))
    | r :: _ =>
      match radix? (← toNumberValue r) with
      | none => throwJsError .rangeError "toString() radix must be between 2 and 36"
      | some n => pure (.prim (.str (Number.toRadixString x n)))
  | .numberValueOf => do pure (.prim (.num (← thisNumberValue "valueOf" thisArg)))
  | .numberToFixed => do
    let x ← thisNumberValue "toFixed" thisArg
    match ← toIntegerOrInfinityValue (args.headD undefValue) with
    | none => throwJsError .rangeError "toFixed() digits argument must be between 0 and 100"
    | some f =>
      if f < 0 || 100 < f then
        throwJsError .rangeError "toFixed() digits argument must be between 0 and 100"
      else if !Number.FloatOps.tsIsFinite x then
        pure (.prim (.str (Number.toDecimalString x)))
      else pure (.prim (.str (Number.toFixedString x f.toNat)))
  | .numberToExponential => do
    let x ← thisNumberValue "toExponential" thisArg
    let f? ←
      match args.headD undefValue with
      | .prim .undef => pure none
      | v => do pure (some (← toIntegerOrInfinityValue v))
    if !Number.FloatOps.tsIsFinite x then pure (.prim (.str (Number.toDecimalString x)))
    else
      match f? with
      | some none => throwJsError .rangeError "toExponential() argument must be between 0 and 100"
      | some (some f) =>
        if f < 0 || 100 < f then
          throwJsError .rangeError "toExponential() argument must be between 0 and 100"
        else pure (.prim (.str (Number.toExponentialString x (some f.toNat))))
      | none => pure (.prim (.str (Number.toExponentialString x none)))
  | .numberToPrecision => do
    let x ← thisNumberValue "toPrecision" thisArg
    match args.headD undefValue with
    | .prim .undef => pure (.prim (.str (Number.toDecimalString x)))
    | v => do
      let p? ← toIntegerOrInfinityValue v
      if !Number.FloatOps.tsIsFinite x then pure (.prim (.str (Number.toDecimalString x)))
      else
        match p? with
        | none => throwJsError .rangeError "toPrecision() argument must be between 1 and 100"
        | some p =>
          if p < 1 || 100 < p then
            throwJsError .rangeError "toPrecision() argument must be between 1 and 100"
          else pure (.prim (.str (Number.toPrecisionString x p.toNat)))
  | .numberToLocaleString => do
    let x ← thisNumberValue "toLocaleString" thisArg
    pure (.prim (.str (Number.toDecimalString x)))
  | .parseFloat => do
    let s ← toStringValue (args.headD undefValue)
    pure (.prim (.num (Number.parseFloat s.toStringLossy)))
  | .parseInt => do
    let s ← toStringValue (args.headD undefValue)
    let r ← toNumberValue (args[1]?.getD undefValue)
    pure (.prim (.num (Number.parseInt s.toStringLossy (Number.FloatOps.tsToInt32 r))))
  -- The global predicates coerce (19.2.3, 19.2.2 step 1: `? ToNumber`),
  -- so a user `valueOf` runs and a Symbol throws, where the `Number.`
  -- predicates above answer `false` for any non-Number.
  | .globalIsNaN => do
    let x ← toNumberValue (args.headD undefValue)
    pure (.prim (.bool (Number.FloatOps.tsIsNaN x)))
  | .globalIsFinite => do
    let x ← toNumberValue (args.headD undefValue)
    pure (.prim (.bool (Number.FloatOps.tsIsFinite x)))
  | .booleanCtor => pure (.prim (.bool (toBooleanPrim (args.headD undefValue))))
  | .booleanToString => do
    let b ← thisBooleanValue "toString" thisArg
    pure (.prim (.str (if b then "true" else "false")))
  | .booleanValueOf => do pure (.prim (.bool (← thisBooleanValue "valueOf" thisArg)))
  | .mathAbs => mathUnary Number.FloatOps.tsAbs args
  | .mathCeil => mathUnary Number.FloatOps.tsCeil args
  | .mathFloor => mathUnary Number.FloatOps.tsFloor args
  | .mathFround => mathUnary Number.FloatOps.tsFround args
  | .mathRound => mathUnary Number.FloatOps.tsRound args
  | .mathSign => mathUnary Number.FloatOps.tsSign args
  | .mathSqrt => mathUnary Number.FloatOps.tsSqrt args
  | .mathTrunc => mathUnary Number.FloatOps.tsTrunc args
  | .mathMax => do
    let xs ← toNumberValues args
    pure (.prim (.num (xs.foldl Number.FloatOps.tsMax Number.NEGATIVE_INFINITY)))
  | .mathMin => do
    let xs ← toNumberValues args
    pure (.prim (.num (xs.foldl Number.FloatOps.tsMin Number.POSITIVE_INFINITY)))
  | .mathPow => do
    let base ← toNumberValue (args.headD undefValue)
    let exponent ← toNumberValue (args[1]?.getD undefValue)
    pure (.prim (.num (Number.FloatOps.tsPow base exponent)))
  | .mathClz32 => mathUnary Number.FloatOps.tsClz32 args
  | .mathImul => do
    let x ← toNumberValue (args.headD undefValue)
    let y ← toNumberValue (args[1]?.getD undefValue)
    pure (.prim (.num (Number.FloatOps.tsImul x y)))
  -- The `Object` and `Function` surface is a definition of its own. It is
  -- not a matter of taste: `NativeFn` has sixty constructors now, and a
  -- `match` over all of them with a body this size is one whose equation
  -- lemmas the compiler cannot generate — `rw [callNative]` and
  -- `attribute [simp] callNative` both diverge on it. Splitting the group
  -- out leaves each match small enough to unfold, which is what
  -- `Test/Tarski/MathSimpTest.lean` and its neighbours need.
  | .objectProtoToString | .objectProtoValueOf | .objectProtoToLocaleString
  | .objectProtoIsPrototypeOf | .objectProtoPropertyIsEnumerable
  | .objectAssign | .objectCreate | .objectDefineProperties | .objectDefineProperty
  | .objectEntries | .objectFreeze | .objectGetOwnPropertyDescriptor
  | .objectGetOwnPropertyDescriptors | .objectGetOwnPropertyNames
  | .objectGetPrototypeOf | .objectHasOwn | .objectIsExtensible | .objectIsFrozen
  | .objectIsSealed | .objectPreventExtensions | .objectSeal | .objectSetPrototypeOf
  | .objectValues
  | .functionProto | .functionCtor | .functionCall | .functionApply | .functionBind
  | .functionToString => callReflectNative f thisArg args
  -- The `Symbol` surface and `JSON` are two more groups of their own,
  -- for the same reason and with `callReflectNative`'s standing: neither
  -- is in `tarski_eval`.
  | .symbolCtor | .symbolFor | .symbolKeyFor | .symbolProtoToString
  | .symbolProtoValueOf | .symbolDescription | .symbolToPrimitive
  | .aggregateErrorCtor | .functionHasInstance | .objectGetOwnPropertySymbols
  | .errorIsError => callSymbolNative f thisArg args
  | .jsonParse | .jsonStringify => callJsonNative f thisArg args
  | .string g => callStringNative g thisArg args
  | .temporal g => callTemporalNative g thisArg args
  | .bigint g => callBigIntNative g thisArg args
  -- The rest of the `Array` surface is a group of its own too, for the
  -- reason the paragraph above gives: thirty more arms of this size
  -- would put the whole match past the depth at which Lean generates a
  -- match's equation lemmas, and `rw [callNative]` would stop working.
  | .arrayAt | .arrayConcat | .arrayCopyWithin | .arrayFill | .arrayIncludes
  | .arrayIndexOf | .arrayLastIndexOf | .arrayPop | .arrayReverse | .arrayShift
  | .arraySlice | .arraySplice | .arrayToLocaleString | .arrayToString
  | .arrayUnshift | .arrayFrom | .arrayOf | .arrayEvery | .arrayFilter
  | .arrayFind | .arrayFindIndex | .arrayFlat | .arrayFlatMap | .arrayForEach
  | .arrayMap | .arrayReduce | .arrayReduceRight | .arraySome
  | .arraySort | .arraySpecies | .arrayFindLast | .arrayFindLastIndex
  | .arrayToReversed | .arrayToSorted | .arrayToSpliced | .arrayWith =>
    callArrayNative f thisArg args
  -- The iterator surface is a group split out for `callReflectNative`'s
  -- reason but — unlike the others — **registered** in `tarski_eval`:
  -- nine arms are nowhere near the ceiling, and a closed destructuring
  -- or one `for`-`of` step has to reduce without a local lemma list.
  | .iteratorProtoIterator | .iteratorProtoToStringTagGet
  | .iteratorProtoToStringTagSet | .arrayIteratorNext | .arrayKeys | .arrayValues
  | .arrayEntries | .objectFromEntries | .objectGroupBy
  | .stringProtoIterator | .stringIteratorNext =>
    callIteratorNative f thisArg args
  -- The `Iterator` global is a group of its own beside that one and,
  -- like `callReflectNative`, outside `tarski_eval`: its members walk
  -- iterators the heap holds, which is `rw`'s work and never a simp
  -- set's.
  | .iteratorCtor | .iteratorProtoConstructorGet | .iteratorProtoConstructorSet
  | .iteratorFrom | .iteratorWrapNext | .iteratorWrapReturn
  | .iteratorToArray | .iteratorForEach | .iteratorSome | .iteratorEvery
  | .iteratorFind | .iteratorReduce | .iteratorIncludes | .iteratorJoin
  | .iteratorProtoDispose =>
    callIteratorHelperNative f thisArg args
  -- The lazy helpers and the two methods of the object they answer are
  -- one more group, with the same standing.
  | .iteratorMap | .iteratorFilter | .iteratorTake | .iteratorDrop | .iteratorFlatMap
  | .iteratorHelperNext | .iteratorHelperReturn | .iteratorConcat
  | .iteratorChunks | .iteratorWindows | .iteratorZip | .iteratorZipKeyed =>
    callIteratorLazyNative f thisArg args
  | .print => do
    -- The host's output binding. There is no IO in `EvalM`, so the line
    -- is appended to `%PrintLog%` and the binary writes the log out once
    -- the run is over; a run that diverges has no log, which is right —
    -- the runner reads a timeout, not a partial transcript.
    let s ← toStringValue (args.headD undefValue)
    let _ ← callNative .arrayPush (.obj printLogRef) [.prim (.str s)]
    pure undefValue
  | .throwTypeError =>
    -- %ThrowTypeError% (10.2.4.1). Both halves of a strict `arguments`
    -- object's `callee` are this one object, so a read and a write of it
    -- raise the same error.
    throwJsError .typeError
      ("'caller', 'callee', and 'arguments' properties may not be accessed on " ++
        "strict mode functions or the arguments objects for calls to them")
  | .consoleLog => do
    -- `tarski <file.ts>`'s output binding, and `print`'s twin: it writes to
    -- the same log, so a program that mixes the two gets one sequence in
    -- program order. Every argument goes through ToString and the parts
    -- are joined by one space; no argument at all is one empty line,
    -- which is what `console.log()` prints under Node.
    let parts ← toStringValues args
    let _ ← callNative .arrayPush (.obj printLogRef)
      [.prim (.str (JsString.intercalate (JsString.ofString " ") parts))]
    pure undefValue
  partial_fixpoint

/-- The `Object` reflection surface and `Function.prototype`'s four
methods: the half of the property protocol a script reaches by name.

It is a definition of its own rather than twenty-nine more arms of
`callNative` because `NativeFn` has sixty constructors, and a `match`
over all of them whose body is this large is one whose equation lemmas
the compiler cannot generate at all — `rw [callNative]` diverges, and so
does putting it in a simp set, which the reduction tests do.

The `Object` arms are ToObject, ToPropertyDescriptor,
FromPropertyDescriptor, SetIntegrityLevel, and the enumeration helpers
over those, each in the specification's own step order: a key is
converted before the receiver, every descriptor is read before any is
applied, and an own property is re-read before its value is taken. The
`Function` arms are 20.2.3's: `call` and `apply` differ only in how the
argument list is built, `bind` builds a `Callable.bound` whose `length`
and `name` are computed once, and `toString` answers the NativeFunction
form for every function, the bridge keeping no source text.

The arm for anything else is unreachable: `callNative` routes exactly
the twenty-nine constructors below here. -/
def callReflectNative (f : NativeFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .objectProtoToString =>
    -- 20.1.3.6. The two nullish tags come first, then ToObject, the
    -- builtin tag — which reads `[[StringData]]` as `String` — and
    -- finally `Get(O, @@toStringTag)`: a string there replaces the tag,
    -- which is what makes `[object Math]`, `[object JSON]`,
    -- `[object Symbol]`, and a user's own tag.
    match thisArg with
    | .prim .undef => pure (.prim (.str "[object Undefined]"))
    | .prim .null => pure (.prim (.str "[object Null]"))
    | v => do
      let r ← toObjectValue v
      let builtin := builtinTag (← readObj r)
      match ← getProp (.obj r) WellKnownSymbol.toStringTag.key with
      | .prim (.str tag) => pure (.prim (.str ("[object " ++ tag ++ "]")))
      | _ => pure (.prim (.str ("[object " ++ builtin ++ "]")))
  | .objectProtoValueOf => do pure (.obj (← toObjectValue thisArg))
  | .objectProtoToLocaleString => do
    -- 20.1.3.5 is Invoke(this, "toString"), not a call of the intrinsic:
    -- a `toString` of one's own is what runs.
    let f ← getProp thisArg "toString"
    callFunction f thisArg []
  | .objectProtoIsPrototypeOf =>
    match args[0]?.getD undefValue with
    | .obj v => do
      let r ← toObjectValue thisArg
      pure (.prim (.bool (← protoChainHas v r)))
    | _ => pure (.prim (.bool false))
  | .objectProtoPropertyIsEnumerable => do
    -- ToPropertyKey first, then ToObject, as 20.1.3.4 orders them.
    let key ← toPropertyKey (args[0]?.getD undefValue)
    let r ← toObjectValue thisArg
    match (← readObj r).ownProperty key with
    | some p => pure (.prim (.bool p.enumerable))
    | none => pure (.prim (.bool false))
  | .objectAssign => do
    let target ← toObjectValue (args[0]?.getD undefValue)
    assignSources (.obj target) (args.drop 1)
    pure (.obj target)
  | .objectCreate => do
    let proto ← match args[0]?.getD undefValue with
      | .obj p => pure (some p)
      | .prim .null => pure none
      | v =>
        throwJsError .typeError
          s!"Object prototype may only be an Object or null: {formatValue v}"
    let r ← allocObj { proto }
    match args[1]?.getD undefValue with
    | .prim .undef => pure (.obj r)
    | props => defineProperties (.obj r) props
  | .objectDefineProperties => do
    match args[0]?.getD undefValue with
    | .obj r => defineProperties (.obj r) (args[1]?.getD undefValue)
    | _ => throwJsError .typeError "Object.defineProperties called on non-object"
  | .objectDefineProperty => do
    match args[0]?.getD undefValue with
    | .obj r => do
      let key ← toPropertyKey (args[1]?.getD undefValue)
      let d ← toDescriptor (args[2]?.getD undefValue)
      definePropertyOrThrow r key d
      pure (.obj r)
    | _ => throwJsError .typeError "Object.defineProperty called on non-object"
  | .objectEntries => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    newArray (← enumerableOwn r true (← readObj r).stringKeys)
  | .objectValues => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    newArray (← enumerableOwn r false (← readObj r).stringKeys)
  | .objectFreeze =>
    -- 20.1.2.6: a primitive answers itself, having no properties to
    -- close.
    match args[0]?.getD undefValue with
    | .obj r => do
      modifyObj r (fun o => o.setIntegrity true)
      pure (.obj r)
    | v => pure v
  | .objectSeal =>
    match args[0]?.getD undefValue with
    | .obj r => do
      modifyObj r (fun o => o.setIntegrity false)
      pure (.obj r)
    | v => pure v
  | .objectPreventExtensions =>
    match args[0]?.getD undefValue with
    | .obj r => do
      modifyObj r (fun o => { o with extensible := false })
      pure (.obj r)
    | v => pure v
  | .objectIsFrozen =>
    -- A primitive is frozen, sealed, and not extensible: it has no
    -- properties to be otherwise about.
    match args[0]?.getD undefValue with
    | .obj r => do pure (.prim (.bool ((← readObj r).testIntegrity true)))
    | _ => pure (.prim (.bool true))
  | .objectIsSealed =>
    match args[0]?.getD undefValue with
    | .obj r => do pure (.prim (.bool ((← readObj r).testIntegrity false)))
    | _ => pure (.prim (.bool true))
  | .objectIsExtensible =>
    match args[0]?.getD undefValue with
    | .obj r => do pure (.prim (.bool (← readObj r).extensible))
    | _ => pure (.prim (.bool false))
  | .objectGetOwnPropertyDescriptor => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    let key ← toPropertyKey (args[1]?.getD undefValue)
    match (← readObj r).ownProperty key with
    | some p => fromProperty p
    | none => pure undefValue
  | .objectGetOwnPropertyDescriptors => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    let target ← newObject
    descriptorsInto r target (← readObj r).ownKeys
    pure (.obj target)
  | .objectGetOwnPropertyNames => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    newArray ((← readObj r).stringKeys.map (fun k => .prim (.str (JsString.ofString k))))
  | .objectGetPrototypeOf =>
    -- A Number or a Boolean answers its wrapper prototype without
    -- allocating a wrapper, as `getProp` does for the same reason.
    match args[0]?.getD undefValue with
    | .prim (.num _) => pure (.obj numberProtoRef)
    | .prim (.bool _) => pure (.obj booleanProtoRef)
    | .prim (.str _) => pure (.obj stringProtoRef)
    | v => do
      let r ← toObjectValue v
      match (← readObj r).proto with
      | some p => pure (.obj p)
      | none => pure (.prim .null)
  | .objectHasOwn => do
    let r ← toObjectValue (args[0]?.getD undefValue)
    let key ← toPropertyKey (args[1]?.getD undefValue)
    pure (.prim (.bool ((← readObj r).hasOwn key)))
  | .objectSetPrototypeOf => do
    let target := args[0]?.getD undefValue
    match target with
    | .prim .undef => throwJsError .typeError "Object.setPrototypeOf called on null or undefined"
    | .prim .null => throwJsError .typeError "Object.setPrototypeOf called on null or undefined"
    | _ => pure ()
    let proto ← match args[1]?.getD undefValue with
      | .obj p => pure (some p)
      | .prim .null => pure none
      | v =>
        throwJsError .typeError
          s!"Object prototype may only be an Object or null: {formatValue v}"
    match target with
    | .obj r => do
      let o ← readObj r
      if o.proto == proto then pure target
      -- `Object.prototype` is an immutable prototype exotic object
      -- (10.4.7): SetImmutablePrototype answers `false` for anything but
      -- the prototype it already has, whatever `[[Extensible]]` says.
      else if r == objectProtoRef then
        throwJsError .typeError "Immutable prototype object '#<Object>' cannot have their prototype set"
      else if !o.extensible then throwJsError .typeError "#<Object> is not extensible"
      else
        match proto with
        | none => do
          writeObj r { o with proto := none }
          pure target
        | some p =>
          if p == r then throwJsError .typeError "Cyclic __proto__ value"
          else if ← protoChainHas p r then throwJsError .typeError "Cyclic __proto__ value"
          else do
            writeObj r { o with proto := some p }
            pure target
    -- A primitive `O` answers itself once the prototype has been
    -- checked: there is nothing to write.
    | _ => pure target
  | .functionProto =>
    -- 20.2.3: `%Function.prototype%` accepts anything and answers
    -- `undefined`.
    pure undefValue
  | .functionCtor =>
    throwJsError .typeError "Function constructor is out of scope"
  | .functionCall =>
    -- 20.2.3.3. The IsCallable check is `callFunction`'s own `not a
    -- function`, which is the same refusal by another spelling.
    callFunction thisArg (args.headD undefValue) (args.drop 1)
  | .functionApply => do
    if !(← isCallable thisArg) then
      throwJsError .typeError
        s!"Function.prototype.apply was called on {formatValue thisArg}, which is not a function"
    else
      let argList ← match args[1]?.getD undefValue with
        | .prim .undef => pure []
        | .prim .null => pure []
        | .obj r => do
          let len ← toLengthValue (← getProp (.obj r) "length")
          -- No argument list is longer than an array: a `length` that
          -- `arrayCreate` would refuse — an infinite one among them,
          -- ToLength answering 2^53 - 1 — is refused here too, before an
          -- element is read, rather than walked. An engine answers the
          -- same `RangeError`.
          if 4294967296 ≤ len then throwJsError .rangeError "Invalid array length"
          listFromArrayLike (.obj r) 0 len
        | _ => throwJsError .typeError "CreateListFromArrayLike called on non-object"
      callFunction thisArg (args.headD undefValue) argList
  | .functionBind => do
    match thisArg with
    | .obj t =>
      if !(← isCallable thisArg) then
        throwJsError .typeError "Bind must be called on a function"
      else do
        let target ← readObj t
        -- 20.2.3.2 steps 4–7: when the target has an own `length`, it is
        -- read with Get — so an accessor runs — and, when it is a Number,
        -- `+∞` stays `+∞`, `-∞` is 0, and anything else is
        -- ToIntegerOrInfinity less the bound arguments and never below
        -- zero. `Nat` subtraction is the clamp.
        let boundArgs := args.drop 1
        let length ←
          if target.hasOwn "length" then
            match ← getProp thisArg "length" with
            | .prim (.num x) =>
              match Number.FloatOps.integerOrInfinity? x with
              | some i => pure (Value.ofNat ((if i ≤ 0 then 0 else i.toNat) - boundArgs.length))
              | none =>
                -- `integerOrInfinity?` is `none` for either infinity.
                pure (if x < 0.0 then Value.ofNat 0 else .prim (.num Number.POSITIVE_INFINITY))
            | _ => pure (Value.ofNat 0)
          else pure (Value.ofNat 0)
        let constructs ← isConstructor thisArg
        -- Step 12 is `Get(Target, "name")`, not a read of the property
        -- list: a `name` getter runs, and its throw is `bind`'s. Step 14
        -- gives anything that is not a String the empty string.
        let name ← match ← getProp thisArg "name" with
          | .prim (.str n) => pure n.toStringLossy
          | _ => pure ""
        let f ← allocObj
          { proto := target.proto,
            callable :=
              some (.bound { target := t, boundThis := args.headD undefValue,
                             boundArgs, constructs }),
            properties :=
              [ (Key.str "length", Property.attribute length),
                (Key.str "name", Property.attribute (.prim (.str ("bound " ++ name)))) ] }
        pure (.obj f)
    | _ => throwJsError .typeError "Bind must be called on a function"
  | .functionToString => do
    -- 20.2.3.5 allows the NativeFunction form for any function whose
    -- `[[SourceText]]` is unavailable, and the bridge keeps none: the
    -- evaluator is handed an AST, not a script.
    if ← isCallable thisArg then
      pure (.prim (.str (functionSourceText (← nameOf thisArg))))
    else
      throwJsError .typeError
        "Function.prototype.toString requires that 'this' be a Function"
  | _ => pure undefValue
  partial_fixpoint

/-- InstallErrorCause (20.5.8.1): when `options` is an object with a
`cause`, the error gets a non-enumerable `cause` of its own, defined
after `message`. Every other `options` — a primitive, or an object with
no such key — leaves the error without one, which is what makes
`"cause" in new Error("m")` false. -/
def installErrorCause (target : Value) (options : Value) : EvalM Unit := do
  match options, target with
  | .obj o, .obj r =>
    if ← hasProperty o "cause" then do
      let cause ← getProp options "cause"
      modifyObj r (fun ob => ob.define "cause" (Property.method cause))
    else pure ()
  | _, _ => pure ()
  partial_fixpoint

/-- The `Symbol` surface, `AggregateError`, `Error.isError`,
`Object.getOwnPropertySymbols`, and `%Function.prototype[@@hasInstance]%`.

It is a definition of its own, and **not** in `tarski_eval`, for
`callReflectNative`'s reason: `callNative`'s arms are already past the
depth at which Lean generates a match's equation lemmas, and no proof
today reads a symbol. `callNative` routes exactly the constructors below
here, so the last arm is unreachable. -/
def callSymbolNative (f : NativeFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .symbolCtor =>
    -- 20.4.1.1. A *missing* description and an `undefined` one are the
    -- same absent description; everything else is ToString'd.
    match args with
    | [] => do pure (.sym (← allocSymbol none))
    | .prim .undef :: _ => do pure (.sym (← allocSymbol none))
    | d :: _ => do
      -- A description is a Lean `String`, as a property key is, so it is
      -- lossy at a lone surrogate (#60's boundary).
      let text ← toStringValue d
      pure (.sym (← allocSymbol (some text.toStringLossy)))
  | .symbolFor => do
    -- 20.4.2.2: the registry's own key, or a fresh symbol written there
    -- under it. The description of a registered symbol is its key.
    let key := (← toStringValue (args.headD undefValue)).toKey
    match (← readObj symbolRegistryRef).getOwn (.str key) with
    | some v => pure v
    | none => do
      let sy ← allocSymbol (some key)
      modifyObj symbolRegistryRef (fun o => o.define (.str key) (Property.ordinary (.sym sy)))
      pure (.sym sy)
  | .symbolKeyFor =>
    match args.headD undefValue with
    | .sym sy => do pure (registryKeyFor (← readObj symbolRegistryRef).properties sy)
    | v => throwJsError .typeError s!"{formatValue v} is not a symbol"
  | .symbolProtoToString => do
    let sy ← thisSymbolValue "toString" thisArg
    pure (.prim (.str sy.descriptiveString))
  | .symbolProtoValueOf => do pure (.sym (← thisSymbolValue "valueOf" thisArg))
  | .symbolDescription => do
    let sy ← thisSymbolValue "description" thisArg
    match sy.description with
    | some d => pure (.prim (.str d))
    | none => pure undefValue
  | .symbolToPrimitive => do
    -- 20.4.3.5 ignores the hint: a symbol is already a primitive.
    pure (.sym (← thisSymbolValue "[Symbol.toPrimitive]" thisArg))
  | .functionHasInstance => do
    pure (.prim (.bool (← ordinaryHasInstance thisArg (args.headD undefValue))))
  | .objectGetOwnPropertySymbols => do
    let r ← toObjectValue (args.headD undefValue)
    newArray ((← readObj r).symbolKeys.map Value.sym)
  | .errorIsError =>
    -- 20.5.2.1: the question is `[[ErrorData]]`, which is `ObjKind.error`,
    -- so `Error.prototype` — an ordinary object — answers `false`.
    match args.headD undefValue with
    | .obj r => do
      match (← readObj r).kind with
      | .error => pure (.prim (.bool true))
      | _ => pure (.prim (.bool false))
    | _ => pure (.prim (.bool false))
  | .aggregateErrorCtor => do
    -- 20.5.7.1.1, in its order: `message`, then the cause, then
    -- `errors`, which step 4 reads with IterableToList. A string
    -- argument is therefore `is not iterable` until `String.prototype`
    -- has an `@@iterator` (lakatos-ts/lakatos#391).
    match args[1]?.getD undefValue with
    | .prim .undef => pure ()
    | m => do
      let msg ← toStringValue m
      match thisArg with
      | .obj r => modifyObj r (fun o => o.define "message" (Property.method (.prim (.str msg))))
      | _ => pure ()
    installErrorCause thisArg (args[2]?.getD undefValue)
    let errorsArg := args.headD undefValue
    let items ← iteratorToList (← getIterator errorsArg)
    let arr ← newArray items
    match thisArg with
    | .obj r => modifyObj r (fun o => o.define "errors" (Property.method arr))
    | _ => pure ()
    pure thisArg
  | _ => pure undefValue
  partial_fixpoint

/-- `JSON.stringify`'s replacer (25.5.2 steps 4–5): a callable one is
carried as it stands, an array one is reduced to its PropertyList, and
anything else is neither. -/
def jsonReplacerOf (replacerArg : Value) : EvalM (Option Value × Option (List String)) := do
  match replacerArg with
  | .obj rr =>
    if ← isCallable replacerArg then pure (some replacerArg, none)
    else
      match (← readObj rr).arrayLength? with
      | some (len, _) => do
        let items ← listFromArrayLike replacerArg 0 len
        pure (none, some (← propertyListOf [] items))
      | none => pure (none, none)
  | _ => pure (none, none)
  partial_fixpoint

/-- `JSON.stringify`'s `space` (25.5.2 step 6) with its wrapper
unwrapped; the clamping is the caller's. -/
def jsonSpaceOf (spaceArg : Value) : EvalM Value := do
  match spaceArg with
  | .obj r =>
    match (← readObj r).kind with
    | .number _ => do pure (Value.prim (.num (← toNumberValue spaceArg)))
    | .string _ => do pure (Value.prim (.str (← toStringValue spaceArg)))
    | _ => pure spaceArg
  | _ => pure spaceArg
  partial_fixpoint

/-- SetterThatIgnoresPrototypeProperties (27.1.4.1's and 27.1.4.14's
setter, with `home` being `Iterator.prototype`): the two refusals are the
ones a write to a non-writable data property of `home` would be, a
receiver with its own `key` takes an ordinary write, and a receiver
without one has it *defined* — which is what lets `it.constructor = v`
and `it[Symbol.toStringTag] = v` work on an object that merely inherits
from `Iterator.prototype`, as they would were the two data properties. -/
def setterThatIgnoresPrototypeProperties (thisArg : Value) (home : Ref) (key : Key)
    (v : Value) : EvalM Value :=
  match thisArg with
  | .obj r =>
    if r == home then
      throwJsError .typeError
        s!"Cannot assign to read only property '{key}' of object '#<Object>'"
    else do
      match (← readObj r).getOwnProperty key with
      | none =>
        definePropertyOrThrow r key
          { value := some v, writable := some true, enumerable := some true,
            configurable := some true }
      | some _ => setProp thisArg key v
      pure undefValue
  | _ =>
    throwJsError .typeError
      s!"Cannot set properties of {formatValue thisArg} (setting '{key}')"
  partial_fixpoint

/-- The iteration surface: `%IteratorPrototype%[@@iterator]`, the Array
Iterator, and the two `Object` members that consume an iterable.

It is a definition of its own for `callReflectNative`'s reason —
`callNative`'s `match` is already past the depth at which Lean generates
equation lemmas — but it **is** in `tarski_eval`, because a closed
destructuring or a single `for`-`of` step must reduce without a local
lemma list, and nine arms are far below the ceiling.

The three constructors take ToObject of their receiver (23.1.3.19 step
1), so an array-like works and `Array.prototype.values.call({length: 1})`
iterates. `next` reads its length every step, which is what makes an
array that grows mid-iteration visit the new elements, and writes
`undefined` into `[[IteratedArrayLike]]` when it runs out, which is what
keeps an exhausted iterator done.

The String Iterator is here too, and it is the one walk that steps by
**code point** rather than by code unit: `JsString.codePointAt?` answers
the point starting at an index and how many units it took, which is
exactly the step 22.1.5.1.1 takes.

The arm for anything else is unreachable: `callNative` routes exactly
the eleven constructors below here. -/
def callIteratorNative (f : NativeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .iteratorProtoIterator => pure thisArg
  | .iteratorProtoToStringTagGet => pure (.prim (.str "Iterator"))
  | .iteratorProtoToStringTagSet =>
    setterThatIgnoresPrototypeProperties thisArg iteratorProtoRef
      WellKnownSymbol.toStringTag.key (args.headD undefValue)
  | .arrayKeys | .arrayValues | .arrayEntries => do
    let o ← toObjectValue thisArg
    let kind := match f with
      | .arrayKeys => IterKind.keys
      | .arrayEntries => IterKind.entries
      | _ => IterKind.values
    let r ← allocObj
      { proto := some arrayIteratorProtoRef,
        kind := .arrayIterator (some (.obj o)) kind 0 }
    pure (.obj r)
  | .arrayIteratorNext =>
    match thisArg with
    | .obj r => do
      match (← readObj r).kind with
      | .arrayIterator iterated kind index =>
        match iterated with
        | none => createIterResult undefValue true
        | some a => do
          let len ← toLengthValue (← getProp a "length")
          if index ≥ len then do
            modifyObj r (fun o => { o with kind := .arrayIterator none kind index })
            createIterResult undefValue true
          else do
            modifyObj r (fun o =>
              { o with kind := .arrayIterator (some a) kind (index + 1) })
            let v ← match kind with
              | .keys => pure (Value.ofNat index)
              | .values => getProp a (Nat.repr index)
              | .entries => do newArray [Value.ofNat index, ← getProp a (Nat.repr index)]
            createIterResult v false
      | _ =>
        throwJsError .typeError
          s!"next method called on incompatible receiver {formatValue thisArg}"
    | _ =>
      throwJsError .typeError
        s!"next method called on incompatible receiver {formatValue thisArg}"
  | .objectFromEntries => do
    match args.headD undefValue with
    | .prim .undef | .prim .null =>
      throwJsError .typeError "Cannot convert undefined or null to object"
    | items => do
      let obj ← newObject
      let ir ← getIterator items
      fromEntriesInto ir obj
      pure (.obj obj)
  | .stringProtoIterator => do
    -- 22.1.3.36: RequireObjectCoercible, then ToString, then a fresh
    -- iterator over the *string* — a receiver that is a wrapper object
    -- is read through its own `toString`.
    match thisArg with
    | .prim .undef | .prim .null =>
      throwJsError .typeError "Cannot convert undefined or null to object"
    | _ => pure ()
    let str ← toStringValue thisArg
    let r ← allocObj
      { proto := some stringIteratorProtoRef, kind := .stringIterator (some str) 0 }
    pure (.obj r)
  | .stringIteratorNext =>
    match thisArg with
    | .obj r => do
      match (← readObj r).kind with
      | .stringIterator iterated index =>
        match iterated with
        | none => createIterResult undefValue true
        | some str =>
          match str.codePointAt? index with
          | none => do
            modifyObj r (fun o => { o with kind := .stringIterator none index })
            createIterResult undefValue true
          | some (_, taken) => do
            modifyObj r (fun o =>
              { o with kind := .stringIterator (some str) (index + taken) })
            createIterResult (.prim (.str (str.extract index (index + taken)))) false
      | _ =>
        throwJsError .typeError
          s!"next method called on incompatible receiver {formatValue thisArg}"
    | _ =>
      throwJsError .typeError
        s!"next method called on incompatible receiver {formatValue thisArg}"
  | .objectGroupBy => do
    match args.headD undefValue with
    | .prim .undef | .prim .null =>
      throwJsError .typeError "Cannot convert undefined or null to object"
    | items => do
      let cb := args[1]?.getD undefValue
      if ← isCallable cb then do
        -- 7.3.35 step 2: a null-prototyped object, so a group named
        -- `toString` is a group and not an inherited method.
        let groups ← allocObj { proto := none }
        let ir ← getIterator items
        groupByInto ir cb groups 0
        pure (.obj groups)
      else throwJsError .typeError "not a function"
  | _ => pure undefValue
  partial_fixpoint

/-- GetMethod (7.3.11): `none` for a member that is absent, `undefined`,
or `null`; one that is there and not callable is the refusal. -/
def getMethod (v : Value) (key : Key) : EvalM (Option Value) := do
  match ← getProp v key with
  | .prim .undef | .prim .null => pure none
  | f => if ← isCallable f then pure (some f) else throwJsError .typeError "not a function"
  partial_fixpoint

/-- GetIteratorDirect (7.4.2): the object *is* the iterator, and its
`next` is read here, once. -/
def getIteratorDirect (obj : Value) : EvalM IteratorRecord := do
  let next ← getProp obj "next"
  pure { iterator := obj, next }
  partial_fixpoint

/-- GetIteratorFlattenable (7.4.4). `iterateStrings` is the
specification's *iterate-string-primitives*: a String primitive is then
asked for its iterator like an object, and every other primitive is
refused either way, with `refusal` as the message. An operand with no
`@@iterator` is taken to be an iterator already. -/
def getIteratorFlattenable (v : Value) (iterateStrings : Bool) (refusal : String) :
    EvalM IteratorRecord := do
  let admitted := isObjectValue v ||
    (iterateStrings && match v with | .prim (.str _) => true | _ => false)
  if !admitted then throwJsError .typeError refusal
  else do
    let iterator ← match ← getMethod v WellKnownSymbol.iterator.key with
      | none => pure v
      | some m => callFunction m v []
    if isObjectValue iterator then getIteratorDirect iterator
    else throwJsError .typeError "Result of the Symbol.iterator method is not an object"
  partial_fixpoint

/-- The `[[Iterated]]` record of an `Iterator.from` wrapper, or the
refusal a `%WrapForValidIteratorPrototype%` method named `method` gives
any other receiver (RequireInternalSlot). -/
def iteratorWrapRecord (method : String) (thisArg : Value) : EvalM IteratorRecord := do
  let refuse : EvalM IteratorRecord :=
    throwJsError .typeError
      s!"{method} method called on incompatible receiver {formatValue thisArg}"
  match thisArg with
  | .obj r => do
    match (← readObj r).kind with
    | .iteratorWrap ir => pure ir
    | _ => refuse
  | _ => refuse

/-- The receiver check every `Iterator.prototype` method opens with: it
must be an object, and `who` names the method in the refusal. -/
def requireIteratorReceiver (who : String) (thisArg : Value) : EvalM Unit :=
  if isObjectValue thisArg then pure ()
  else throwJsError .typeError s!"{who} called on non-object"

/-- An argument that failed validation, after the receiver is known to be
an object: the receiver is **closed** — its `return` asked for and
called, whatever that does discarded — and then the error is thrown
(IteratorClose with the throw completion, 7.4.11). `next` has not been
read, and is not. It answers a record only in its type: every path
throws, and one result type keeps it in the interpreter's block. -/
def closeReceiverAndThrow (thisArg : Value) (kind : ErrorKind) (message : String) :
    EvalM IteratorRecord := do
  match ← attempt (throwJsError kind message : EvalM Unit) with
  | .error c => do
    iteratorClose { iterator := thisArg, next := undefValue } (some c)
    throwCompletion c
  | .ok _ => throwJsError kind message
  partial_fixpoint

/-- The entry of an `Iterator.prototype` method that takes a callback, in
the specification's order: the receiver is an object, the callback is
callable — the receiver is closed when it is not — and only then is
`next` read (GetIteratorDirect). -/
def iteratorCallbackEntry (who : String) (thisArg fn : Value) : EvalM IteratorRecord := do
  requireIteratorReceiver who thisArg
  if ← isCallable fn then getIteratorDirect thisArg
  else closeReceiverAndThrow thisArg .typeError "not a function"
  partial_fixpoint

/-- `forEach`, `some`, `every`, and `find`: one step, one call with the
value and its index, and what `kind` makes of the answer. A callback
that throws closes the iterator and its throw escapes
(IfAbruptCloseIterator); an early answer closes it with a normal
completion, so a throwing `return` is then what escapes. Recurses until
a heap value says stop, so it is `rw`'s and never a simp set's. -/
def iteratorVisit (kind : IterVisitKind) (ir : IteratorRecord) (fn : Value) (k : Nat) :
    EvalM Value := do
  match ← iteratorStep ir with
  | none =>
    pure (match kind with
      | .forEach | .find => undefValue
      | .some => .prim (.bool false)
      | .every => .prim (.bool true))
  | some v =>
    match ← attempt (callFunction fn undefValue [v, Value.ofNat k]) with
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
    | .ok r =>
      let settled := match kind with
        | .forEach => false
        | .some | .find => toBooleanPrim r
        | .every => !toBooleanPrim r
      if settled then do
        iteratorClose ir none
        pure (match kind with
          | .find => v
          | .some => .prim (.bool true)
          | _ => .prim (.bool false))
      else iteratorVisit kind ir fn (k + 1)
  partial_fixpoint

/-- `reduce`'s loop (27.1.4.10 step 8): the reducer is handed the
accumulator, the value, and the index, and its answer is the next
accumulator. A reducer that throws closes the iterator. -/
def iteratorReduceFrom (ir : IteratorRecord) (fn acc : Value) (k : Nat) : EvalM Value := do
  match ← iteratorStep ir with
  | none => pure acc
  | some v =>
    match ← attempt (callFunction fn undefValue [acc, v, Value.ofNat k]) with
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
    | .ok r => iteratorReduceFrom ir fn r (k + 1)
  partial_fixpoint

/-- `includes`'s count of values to pass over, which is **not coerced**:
`undefined` is 0, and anything else must be an integral Number or an
infinity — a `TypeError` otherwise — that is neither negative nor finite
and past 2^53 - 1, each a `RangeError`. `none` in the answer is `+∞`. -/
def includesSkipCount : Value → Except ErrorKind (Option Nat)
  | .prim .undef => .ok (some 0)
  | .prim (.num x) =>
    if x != x then .error .typeError
    else
      match Number.FloatOps.integerOrInfinity? x with
      | none => if x < 0.0 then .error .rangeError else .ok none
      | some n =>
        if !Number.FloatOps.tsIsInteger x then .error .typeError
        else if n < 0 || n > 9007199254740991 then .error .rangeError
        else .ok (some n.toNat)
  | _ => .error .typeError

/-- `includes`'s loop: pass over `toSkip` values, then answer `true`, and
close, at the first that is SameValueZero to `search`. An iterator that
runs out answers `false` and is not closed. -/
def iteratorIncludesFrom (ir : IteratorRecord) (search : Value) (toSkip : Option Nat) :
    EvalM Value := do
  match ← iteratorStep ir with
  | none => pure (.prim (.bool false))
  | some v =>
    match toSkip with
    | some 0 =>
      if sameValueZeroValue v search then do
        iteratorClose ir none
        pure (.prim (.bool true))
      else iteratorIncludesFrom ir search (some 0)
    | some (n + 1) => iteratorIncludesFrom ir search (some n)
    | none => iteratorIncludesFrom ir search none
  partial_fixpoint

/-- `join`'s loop: the separator before every value but the first,
`undefined` and `null` contributing nothing, and a value whose
conversion throws closing the iterator. -/
def iteratorJoinFrom (ir : IteratorRecord) (sep acc : JsString) (first : Bool) :
    EvalM Value := do
  match ← iteratorStep ir with
  | none => pure (.prim (.str acc))
  | some v =>
    let acc := if first then acc else acc ++ sep
    match v with
    | .prim .undef | .prim .null => iteratorJoinFrom ir sep acc false
    | _ =>
      match ← attempt (toStringValue v) with
      | .error c => do
        iteratorClose ir (some c)
        throwCompletion c
      | .ok s => iteratorJoinFrom ir sep (acc ++ s) false
  partial_fixpoint

/-- The `Iterator` global (27.1.3): the constructor's call, the
`constructor` accessor on `Iterator.prototype`, `Iterator.from`, the two
methods of the wrapper `from` builds, and the eager methods of
`Iterator.prototype` (27.1.4) — `toArray`, `forEach`, `some`, `every`,
`find`, and `reduce`, each of which runs its receiver in one call.

`Iterator` **called** always refuses; what `new` does is
`constructNative`'s. `Iterator.from` answers the iterator it was led to
when that iterator already inherits from `Iterator.prototype` —
OrdinaryHasInstance against the intrinsic, so rebinding the global
changes nothing — and otherwise wraps it. The wrapper's `next` calls the
`next` read when the wrapper was made; its `return` reads the
underlying `return` anew each time and, finding none, answers a finished
result without touching the iterator.

`reduce` tells an initial value that is `undefined` from one that is
absent by the argument count, as the specification does; with none, the
first value is the accumulator, the index starts at 1, and an iterator
with no first value is the `TypeError`.

The arm for anything else is unreachable: `callNative` routes exactly
the constructors below here. -/
def callIteratorHelperNative (f : NativeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .iteratorCtor => throwJsError .typeError "Constructor Iterator requires 'new'"
  | .iteratorProtoConstructorGet => pure (.obj iteratorCtorRef)
  | .iteratorProtoConstructorSet =>
    setterThatIgnoresPrototypeProperties thisArg iteratorProtoRef "constructor"
      (args.headD undefValue)
  | .iteratorFrom => do
    let ir ← getIteratorFlattenable (args.headD undefValue) true
      "Iterator.from called on non-object"
    let inherits ← match ir.iterator with
      | .obj o => protoChainHas o iteratorProtoRef
      | _ => pure false
    if inherits then pure ir.iterator
    else do
      let r ← allocObj { proto := some iteratorWrapProtoRef, kind := .iteratorWrap ir }
      pure (.obj r)
  | .iteratorWrapNext => do
    let ir ← iteratorWrapRecord "next" thisArg
    callFunction ir.next ir.iterator []
  | .iteratorWrapReturn => do
    let ir ← iteratorWrapRecord "return" thisArg
    match ← getMethod ir.iterator "return" with
    | none => createIterResult undefValue true
    | some ret => callFunction ret ir.iterator []
  | .iteratorToArray => do
    requireIteratorReceiver "Iterator.prototype.toArray" thisArg
    let ir ← getIteratorDirect thisArg
    newArray (← iteratorToList ir)
  | .iteratorForEach => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.forEach" thisArg fn
    iteratorVisit .forEach ir fn 0
  | .iteratorSome => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.some" thisArg fn
    iteratorVisit .some ir fn 0
  | .iteratorEvery => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.every" thisArg fn
    iteratorVisit .every ir fn 0
  | .iteratorFind => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.find" thisArg fn
    iteratorVisit .find ir fn 0
  | .iteratorReduce => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.reduce" thisArg fn
    match args with
    | _ :: initial :: _ => iteratorReduceFrom ir fn initial 0
    | _ => do
      match ← iteratorStep ir with
      | none => throwJsError .typeError "Reduce of empty iterator with no initial value"
      | some first => iteratorReduceFrom ir fn first 1
  | .iteratorProtoDispose => do
    -- 27.1.4.14: `return`, if the receiver has one, and `undefined`.
    match ← getMethod thisArg "return" with
    | none => pure undefValue
    | some ret => do
      let _ ← callFunction ret thisArg []
      pure undefValue
  | .iteratorIncludes => do
    requireIteratorReceiver "Iterator.prototype.includes" thisArg
    let refusal := "skippedElements must be a non-negative integer or Infinity"
    match includesSkipCount (args[1]?.getD undefValue) with
    | .error kind => do
      let _ ← closeReceiverAndThrow thisArg kind refusal
      pure undefValue
    | .ok toSkip => do
      let ir ← getIteratorDirect thisArg
      iteratorIncludesFrom ir (args.headD undefValue) toSkip
  | .iteratorJoin => do
    requireIteratorReceiver "Iterator.prototype.join" thisArg
    let sep ← match args.headD undefValue with
      | .prim .undef => pure (JsString.ofString ",")
      | v => do
        match ← attempt (toStringValue v) with
        | .ok s => pure s
        | .error c => do
          let _ ← closeReceiverWith thisArg c
          pure (JsString.ofString ",")
    let ir ← getIteratorDirect thisArg
    iteratorJoinFrom ir sep (JsString.ofString "") true
  | _ => pure undefValue
  partial_fixpoint

/-- A receiver closed because an argument's own conversion threw: the
completion `c` is what escapes, whatever `return` did
(IfAbruptCloseIterator on the receiver, before `next` is read). -/
def closeReceiverWith (thisArg : Value) (c : Completion) : EvalM IteratorRecord := do
  iteratorClose { iterator := thisArg, next := undefValue } (some c)
  throwCompletion c
  partial_fixpoint

/-- `take`'s and `drop`'s entry (27.1.4.12, 27.1.4.2 steps 2–7): the
receiver is an object; the limit goes through ToNumber; NaN, a finite
limit past 2^53 - 1, and a limit whose integer part is negative are a
`RangeError`; and each of those failures closes the receiver. Only then
is `next` read. `none` is a limit of `+∞`. The sign is read off the
*truncated* limit, so `-0.5` is a limit of 0. -/
def iteratorLimitEntry (who : String) (thisArg limit : Value) :
    EvalM (IteratorRecord × Option Nat) := do
  requireIteratorReceiver who thisArg
  let refusal := "Iterator limit must be a non-negative number"
  match ← attempt (toNumberValue limit) with
  | .error c => do
    let ir ← closeReceiverWith thisArg c
    pure (ir, none)
  | .ok x =>
    let integer := Number.FloatOps.integerOrInfinity? x
    let refused := x != x || match integer with
      | some n => n < 0 || n > 9007199254740991
      | none => x < 0.0
    if refused then do
      let ir ← closeReceiverAndThrow thisArg .rangeError refusal
      pure (ir, none)
    else do
      let ir ← getIteratorDirect thisArg
      pure (ir, integer.map Int.toNat)
  partial_fixpoint

/-- A helper's callback called on a value and its index, a throw closing
`ir` before it escapes (IfAbruptCloseIterator). -/
def callClosing (ir : IteratorRecord) (fn v : Value) (k : Nat) : EvalM Value := do
  match ← attempt (callFunction fn undefValue [v, Value.ofNat k]) with
  | .ok r => pure r
  | .error c => do
    iteratorClose ir (some c)
    throwCompletion c
  partial_fixpoint

/-- `filter`'s body from one yield to the next (27.1.4.4 step 6.b): step
until the predicate is truthy. `none` is the end. -/
def filterStep (ir : IteratorRecord) (fn : Value) (k : Nat) :
    EvalM (Option (Value × HelperState)) := do
  match ← iteratorStep ir with
  | none => pure none
  | some v =>
    let selected ← callClosing ir fn v k
    if toBooleanPrim selected then pure (some (v, .filter ir fn (k + 1)))
    else filterStep ir fn (k + 1)
  partial_fixpoint

/-- `drop`'s skipping (27.1.4.2 step 8.b): step `n` times, answering
whether the iterator outlasted them. An infinite limit steps until the
iterator ends, which is the specification's loop. -/
def dropSkip (ir : IteratorRecord) : Option Nat → EvalM Bool
  | some 0 => pure true
  | remaining => do
    match ← iteratorStep ir with
    | none => pure false
    | some _ => dropSkip ir (remaining.map (· - 1))
  partial_fixpoint

/-- `flatMap`'s body from one yield to the next (27.1.4.6 step 6.b). With
an inner iterator open, step it — a throw there closes the outer one —
and answer its value, or fall back to the outer loop when it ends.
Without one, step the outer iterator, map, and open what the mapper
answered, each failure closing the outer iterator. A primitive mapper
result is refused, a string included. -/
def flatMapStep (ir : IteratorRecord) (fn : Value) (k : Nat) :
    Option IteratorRecord → EvalM (Option (Value × HelperState))
  | some inner => do
    match ← attempt (iteratorStep inner) with
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
    | .ok (some v) => pure (some (v, .flatMap ir fn k (some inner)))
    | .ok none => flatMapStep ir fn (k + 1) none
  | none => do
    match ← iteratorStep ir with
    | none => pure none
    | some v =>
      match ← attempt (do
        let mapped ← callFunction fn undefValue [v, Value.ofNat k]
        getIteratorFlattenable mapped false
          "Iterator.prototype.flatMap mapper result is not an object") with
      | .error c => do
        iteratorClose ir (some c)
        throwCompletion c
      | .ok inner => flatMapStep ir fn k (some inner)
  partial_fixpoint

/-- `Iterator.concat`'s arguments, checked left to right when it is
called (27.1.3.1 step 2): each must be an object whose `@@iterator`,
read here and once, is callable. Nothing is opened. -/
def concatIterables : List Value → EvalM (List (Value × Value))
  | [] => pure []
  | item :: rest => do
    if !isObjectValue item then
      throwJsError .typeError s!"{formatValue item} is not iterable"
    else
      match ← getMethod item WellKnownSymbol.iterator.key with
      | none => throwJsError .typeError s!"{formatValue item} is not iterable"
      | some method => do pure ((method, item) :: (← concatIterables rest))
  partial_fixpoint

/-- `Iterator.concat`'s body from one yield to the next (27.1.3.1 step
3.a). With an inner iterator open, step it, falling through to the next
iterable when it ends; without one, open the next iterable by calling
the method read at the start, or end when none is left. A throw from an
inner iterator closes nothing: it threw for itself. -/
def concatStep : List (Value × Value) → Option IteratorRecord →
    EvalM (Option (Value × HelperState))
  | remaining, some inner => do
    match ← iteratorStep inner with
    | some v => pure (some (v, .concat remaining (some inner)))
    | none => concatStep remaining none
  | [], none => pure none
  | (method, iterable) :: rest, none => do
    let iterator ← callFunction method iterable []
    if isObjectValue iterator then do
      let inner ← getIteratorDirect iterator
      concatStep rest (some inner)
    else throwJsError .typeError "Result of the Symbol.iterator method is not an object"
  partial_fixpoint

/-- `chunks`'s and `windows`'s size, which is **not coerced**: a Number
— a `TypeError` otherwise, and for one that is not integral — in
`[1, 2^32 - 1]`, a `RangeError` otherwise. -/
def chunkSizeOf : Value → Except ErrorKind Nat
  | .prim (.num x) =>
    if !Number.FloatOps.tsIsInteger x then .error .typeError
    else
      match Number.FloatOps.integerOrInfinity? x with
      | some n => if n < 1 || n > 4294967295 then .error .rangeError else .ok n.toNat
      | none => .error .typeError
  | _ => .error .typeError

/-- `windows`'s `undersized` option, likewise not coerced: `undefined`
and `"only-full"` are `false`, `"allow-partial"` is `true`, and anything
else is `none`, the `TypeError`. -/
def undersizedOf (v : Value) : Option Bool :=
  if v == undefValue || v == .prim (.str (JsString.ofString "only-full")) then some false
  else if v == .prim (.str (JsString.ofString "allow-partial")) then some true
  else none

/-- `chunks`'s body from one yield to the next: fill a buffer (kept
newest first) to `size` and answer it as a fresh array. An iterator that
runs out answers what the buffer holds, if anything, as the short last
chunk, and the helper is then `finished`. -/
def chunksFill (ir : IteratorRecord) (size : Nat) (buffer : List Value) :
    EvalM (Option (Value × HelperState)) := do
  match ← iteratorStep ir with
  | none =>
    if buffer.isEmpty then pure none
    else do pure (some (← newArray buffer.reverse, .chunks ir size true))
  | some v =>
    if buffer.length + 1 == size then do
      pure (some (← newArray (v :: buffer).reverse, .chunks ir size false))
    else chunksFill ir size (v :: buffer)
  partial_fixpoint

/-- `windows`'s body from one yield to the next: a full buffer drops its
oldest value, the next value is appended, and a buffer that is then full
is answered as a fresh array. An iterator that runs out before the
buffer ever filled answers it as the one short window when
`allowPartial`, and nothing otherwise. -/
def windowsFill (ir : IteratorRecord) (size : Nat) (allowPartial : Bool)
    (buffer : List Value) : EvalM (Option (Value × HelperState)) := do
  match ← iteratorStep ir with
  | none =>
    if allowPartial && !buffer.isEmpty && buffer.length < size then do
      pure (some (← newArray buffer, .windows ir size allowPartial buffer true))
    else pure none
  | some v =>
    let slid := (if buffer.length == size then buffer.drop 1 else buffer) ++ [v]
    if slid.length == size then do
      pure (some (← newArray slid, .windows ir size allowPartial slid false))
    else windowsFill ir size allowPartial slid
  partial_fixpoint

/-- IteratorCloseAll's loop (7.4.12), over iterators already in closing
order. A close that throws while none is being carried becomes what is
carried; one already carried is never displaced. -/
def iteratorCloseEach : List IteratorRecord → Option Completion → EvalM Unit
  | [], none => pure ()
  | [], some c => throwCompletion c
  | ir :: rest, c => do
    match ← attempt (iteratorClose ir c) with
    | .error thrown => iteratorCloseEach rest (some thrown)
    | .ok () => iteratorCloseEach rest c
  partial_fixpoint

/-- IteratorCloseAll (7.4.12): close each, last opened first, and then
carry out `c` — so with a throw to carry, this throws. -/
def iteratorCloseAll (irs : List IteratorRecord) (c : Option Completion) : EvalM Unit :=
  iteratorCloseEach irs.reverse c
  partial_fixpoint

/-- IteratorCloseAll carrying a fresh error of the evaluator's own. -/
def iteratorCloseAllThrowing (irs : List IteratorRecord) (kind : ErrorKind)
    (message : String) : EvalM Unit := do
  match ← attempt (throwJsError kind message : EvalM Unit) with
  | .error c => iteratorCloseAll irs (some c)
  | .ok _ => pure ()
  partial_fixpoint

/-- IteratorStep (7.4.6) for its verdict alone: whether the iterator
said it was done. `value` is not read. -/
def iteratorStepDone (ir : IteratorRecord) : EvalM Bool := do
  match ← callFunction ir.next ir.iterator [] with
  | .obj r => do pure (toBooleanPrim (← getProp (.obj r) "done"))
  | v => throwJsError .typeError s!"Iterator result {formatValue v} is not an object"
  partial_fixpoint

/-- `Iterator.zip`'s `mode` option, not coerced: `undefined` is
`"shortest"`, and anything but the three strings is `none`. -/
def zipModeOf (v : Value) : Option ZipMode :=
  if v == undefValue || v == .prim (.str (JsString.ofString "shortest")) then some .shortest
  else if v == .prim (.str (JsString.ofString "longest")) then some .longest
  else if v == .prim (.str (JsString.ofString "strict")) then some .strict
  else none

/-- The options of `zip` and `zipKeyed` (27.1.3 steps 2–7): the mode, and
the `padding` option, which is read only under `"longest"` and must then
be `undefined` or an object. -/
def zipOptionsFor (options : Value) : Option ZipMode → EvalM (ZipMode × Value)
  | none => throwJsError .typeError "mode must be \"shortest\", \"longest\", or \"strict\""
  | some .shortest => pure (.shortest, undefValue)
  | some .strict => pure (.strict, undefValue)
  | some .longest => do
    let padding ← getProp options "padding"
    if padding == undefValue || isObjectValue padding then pure (.longest, padding)
    else throwJsError .typeError "padding is not an object"
  partial_fixpoint

/-- The options argument itself: `undefined` is no options, and anything
else must be an object, whose `mode` is read here. -/
def zipOptions (options : Value) : EvalM (ZipMode × Value) := do
  if options == undefValue then pure (.shortest, undefValue)
  else if !isObjectValue options then throwJsError .typeError "options is not an object"
  else do
    let mode ← getProp options "mode"
    zipOptionsFor options (zipModeOf mode)
  partial_fixpoint

/-- `Iterator.zip`'s iterables, opened as the input iterator hands them
over (27.1.3 step 12). A throw from the input closes the ones opened so
far; an element that will not open closes those and the input too. -/
def zipCollect (input : IteratorRecord) (iters : List IteratorRecord) :
    EvalM (List IteratorRecord) := do
  match ← attempt (iteratorStep input) with
  | .error c => do
    iteratorCloseAll iters (some c)
    pure iters
  | .ok none => pure iters
  | .ok (some v) =>
    match ← attempt (getIteratorFlattenable v false "Iterator.zip iterable is not an object") with
    | .error c => do
      iteratorCloseAll (input :: iters) (some c)
      pure iters
    | .ok ir => zipCollect input (iters ++ [ir])
  partial_fixpoint

/-- `Iterator.zip`'s padding, `n` values from the padding iterator, with
`undefined` once it runs out; one that has not run out by then is closed.
Each failure closes `iters`. -/
def zipPadding (iters : List IteratorRecord) (paddingIter : IteratorRecord) :
    Nat → EvalM (List Value)
  | 0 => do
    match ← attempt (iteratorClose paddingIter none) with
    | .error c => do
      iteratorCloseAll iters (some c)
      pure []
    | .ok () => pure []
  | n + 1 => do
    match ← attempt (iteratorStep paddingIter) with
    | .error c => do
      iteratorCloseAll iters (some c)
      pure []
    | .ok none => pure (List.replicate (n + 1) undefValue)
    | .ok (some v) => do pure (v :: (← zipPadding iters paddingIter n))
  partial_fixpoint

/-- `Iterator.zip`'s padding list from its option: all `undefined`
without one, and otherwise read off the option's iterator. -/
def zipPaddingFrom (iters : List IteratorRecord) (paddingOption : Value) :
    EvalM (List Value) := do
  if paddingOption == undefValue then pure (List.replicate iters.length undefValue)
  else
    match ← attempt (getIterator paddingOption) with
    | .error c => do
      iteratorCloseAll iters (some c)
      pure []
    | .ok paddingIter => zipPadding iters paddingIter iters.length
  partial_fixpoint

/-- `Iterator.zipKeyed`'s iterables (27.1.3 step 14): each own enumerable
key, in order, whose value — read with `Get`, and only if the key is
still there — is not `undefined`. Each failure closes the ones opened so
far. -/
def zipKeyedCollect (iterables : Ref) (keys : List Key) (iters : List IteratorRecord) :
    List Key → EvalM (List Key × List IteratorRecord)
  | [] => pure (keys, iters)
  | k :: rest => do
    match (← readObj iterables).ownProperty k with
    | none => zipKeyedCollect iterables keys iters rest
    | some p =>
      if !p.enumerable then zipKeyedCollect iterables keys iters rest
      else
        match ← attempt (getProp (.obj iterables) k) with
        | .error c => do
          iteratorCloseAll iters (some c)
          pure (keys, iters)
        | .ok v =>
          if v == undefValue then zipKeyedCollect iterables keys iters rest
          else
            match ← attempt
              (getIteratorFlattenable v false "Iterator.zipKeyed iterable is not an object") with
            | .error c => do
              iteratorCloseAll iters (some c)
              pure (keys, iters)
            | .ok ir => zipKeyedCollect iterables (keys ++ [k]) (iters ++ [ir]) rest
  partial_fixpoint

/-- `Iterator.zipKeyed`'s padding: the option's value under each key. -/
def zipKeyedPadding (iters : List IteratorRecord) (paddingOption : Value) :
    List Key → EvalM (List Value)
  | [] => pure []
  | k :: rest => do
    match ← attempt (getProp paddingOption k) with
    | .error c => do
      iteratorCloseAll iters (some c)
      pure []
    | .ok v => do pure (v :: (← zipKeyedPadding iters paddingOption rest))
  partial_fixpoint

/-- `strict`, once the first iterator has run out: every other must run
out on its very next step. One that throws closes the ones after it; one
that has more closes itself and the ones after it, with a `TypeError`. -/
def zipStrictRest : List IteratorRecord → EvalM Unit
  | [] => pure ()
  | ir :: rest => do
    match ← attempt (iteratorStepDone ir) with
    | .error c => iteratorCloseAll rest (some c)
    | .ok true => zipStrictRest rest
    | .ok false =>
      iteratorCloseAllThrowing (ir :: rest) .typeError
        "Iterator.zip: iterators have different lengths"
  partial_fixpoint

/-- One round of IteratorZip (27.1.3.3 step 3.b): step each iterator in
turn, `done` being the ones behind (newest first) and the list the ones
ahead, each with its padding. `none` is the helper finishing; otherwise
the round's values and the iterators as the round left them. -/
def zipRound (mode : ZipMode) (done : List (Option IteratorRecord)) (results : List Value) :
    List (Option IteratorRecord × Value) →
    EvalM (Option (List Value × List (Option IteratorRecord)))
  | [] => pure (some (results.reverse, done.reverse))
  | (none, pad) :: rest => zipRound mode (none :: done) (pad :: results) rest
  | (some ir, pad) :: rest => do
    let others := done.reverse.filterMap id ++ rest.filterMap (·.1)
    match ← attempt (iteratorStep ir) with
    | .error c => do
      iteratorCloseAll others (some c)
      pure none
    | .ok (some v) => zipRound mode (some ir :: done) (v :: results) rest
    | .ok none =>
      match mode with
      | .shortest => do
        iteratorCloseAll others none
        pure none
      | .strict =>
        if done.isEmpty then do
          zipStrictRest (rest.filterMap (·.1))
          pure none
        else do
          iteratorCloseAllThrowing others .typeError
            "Iterator.zip: iterators have different lengths"
          pure none
      | .longest =>
        if others.isEmpty then pure none
        else zipRound mode (none :: done) (pad :: results) rest
  partial_fixpoint

/-- A property key as the value `HelperState.zip` holds it as. -/
def zipKeyValue : Key → Value
  | .str s => .prim (.str (JsString.ofString s))
  | .sym s => .sym s

/-- `zipKeyValue`'s inverse on what it answers. -/
def zipKeyOf : Value → Key
  | .sym s => .sym s
  | .prim (.str s) => .str s.toKey
  | _ => .str ""

/-- `zipKeyed`'s result: its keys defined, in order, on `r`. -/
def zipDefine (r : Ref) : List (Value × Value) → EvalM Unit
  | [] => pure ()
  | (k, v) :: rest => do
    createDataProperty r (zipKeyOf k) v
    zipDefine r rest
  partial_fixpoint

/-- A round's values as its result: a fresh array for `zip`, a fresh
null-prototype object under the keys for `zipKeyed`. -/
def zipResult (keys : Option (List Value)) (results : List Value) : EvalM Value := do
  match keys with
  | none => newArray results
  | some ks => do
    let r ← allocObj { proto := none }
    zipDefine r (ks.zip results)
    pure (.obj r)
  partial_fixpoint

/-- One helper body run from where it is suspended to its next yield:
the value yielded and the state to suspend in, or `none` at the end. A
throw is the body's own; `iteratorHelperNext` completes the helper on
one.

`take` asked past its limit **closes** its iterator with a normal
completion before it ends (27.1.4.12 step 8.b.i), so a `return` that
throws there is what escapes. -/
def helperStep : HelperState → EvalM (Option (Value × HelperState))
  | .map ir fn k => do
    match ← iteratorStep ir with
    | none => pure none
    | some v =>
      let mapped ← callClosing ir fn v k
      pure (some (mapped, .map ir fn (k + 1)))
  | .filter ir fn k => filterStep ir fn k
  | .take ir (some 0) => do
    iteratorClose ir none
    pure none
  | .take ir remaining => do
    match ← iteratorStep ir with
    | none => pure none
    | some v => pure (some (v, .take ir (remaining.map (· - 1))))
  | .drop ir remaining => do
    if ← dropSkip ir remaining then
      match ← iteratorStep ir with
      | none => pure none
      | some v => pure (some (v, .drop ir (some 0)))
    else pure none
  | .flatMap ir fn k inner => flatMapStep ir fn k inner
  | .concat remaining inner => concatStep remaining inner
  | .chunks _ _ true | .windows _ _ _ _ true => pure none
  | .chunks ir size false => chunksFill ir size []
  | .windows ir size allowPartial buffer false => windowsFill ir size allowPartial buffer
  | .zip iters mode padding keys => do
    -- No iterators at all is finished, not an endless run of empty results.
    if iters.isEmpty then pure none
    else
      match ← zipRound mode [] [] (iters.zip padding) with
      | none => pure none
      | some round => do
        let v ← zipResult keys round.1
        pure (some (v, .zip round.2 mode padding keys))
  partial_fixpoint

/-- What `return` at a yield does to a helper's iterators: the yield
completes abruptly with a return completion, and each body's
IfAbruptCloseIterator closes what it holds. `flatMap` closes the inner
iterator first; if that throws, the outer one is closed with the throw
and the throw escapes, and otherwise the outer one is closed normally. -/
def helperClose : HelperState → EvalM Unit
  | .map ir _ _ | .filter ir _ _ | .take ir _ | .drop ir _ | .flatMap ir _ _ none
  | .chunks ir _ false | .windows ir _ _ _ false =>
    iteratorClose ir none
  -- The short last array was answered after the iterator ran out, and an
  -- iterator that ran out is never closed.
  | .chunks _ _ true | .windows _ _ _ _ true => pure ()
  | .flatMap ir _ _ (some inner) => do
    match ← attempt (iteratorClose inner none) with
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
    | .ok () => iteratorClose ir none
  | .concat _ (some inner) => iteratorClose inner none
  | .concat _ none => pure ()
  | .zip iters _ _ _ => iteratorCloseAll (iters.filterMap id) none
  partial_fixpoint

/-- `[[UnderlyingIterators]]` of a helper that has not started: what
`return` closes then, last first. `Iterator.concat` has none — it opens
its iterables as it goes — so its `return` before the first `next`
closes nothing; `Iterator.zip` has all of its iterators. -/
def HelperState.underlying : HelperState → List IteratorRecord
  | .map ir _ _ | .filter ir _ _ | .take ir _ | .drop ir _ | .flatMap ir _ _ _
  | .chunks ir _ _ | .windows ir _ _ _ _ => [ir]
  | .concat _ _ => []
  | .zip iters _ _ _ => iters.filterMap id

/-- A fresh Iterator Helper suspended at its start. -/
def newIteratorHelper (state : HelperState) : EvalM Value := do
  let r ← allocObj
    { proto := some iteratorHelperProtoRef, kind := .iteratorHelper .suspendedStart state }
  pure (.obj r)

/-- The lazy helpers of `Iterator.prototype` (27.1.4) — `map`, `filter`,
`take`, `drop`, `flatMap` — `Iterator.concat`, `Iterator.zip`, and
`Iterator.zipKeyed` (27.1.3), the proposals `chunks` and `windows`, and `%IteratorHelperPrototype%`'s `next` and
`return` (27.1.2.1).

A helper method validates, reads `next`, and allocates: nothing is
stepped until the helper's own `next`. That `next` is GeneratorResume
without a generator: `running` and a receiver with no slot are refused,
`completed` answers a finished result, and otherwise the phase is set to
`running`, one `helperStep` is taken, and the phase becomes
`suspendedYield` with the new state, or `completed` at the end and on a
throw.

`return` on a helper that has not started completes it and closes the
underlying iterator, when it has one (27.1.2.1.2 step 4); at a yield it runs
`helperClose`; completed, it answers a finished result.

The arm for anything else is unreachable: `callNative` routes exactly
the twelve constructors below here. -/
def callIteratorLazyNative (f : NativeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .iteratorMap => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.map" thisArg fn
    newIteratorHelper (.map ir fn 0)
  | .iteratorFilter => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.filter" thisArg fn
    newIteratorHelper (.filter ir fn 0)
  | .iteratorFlatMap => do
    let fn := args.headD undefValue
    let ir ← iteratorCallbackEntry "Iterator.prototype.flatMap" thisArg fn
    newIteratorHelper (.flatMap ir fn 0 none)
  | .iteratorTake => do
    let (ir, limit) ← iteratorLimitEntry "Iterator.prototype.take" thisArg
      (args.headD undefValue)
    newIteratorHelper (.take ir limit)
  | .iteratorDrop => do
    let (ir, limit) ← iteratorLimitEntry "Iterator.prototype.drop" thisArg
      (args.headD undefValue)
    newIteratorHelper (.drop ir limit)
  | .iteratorConcat => do
    newIteratorHelper (.concat (← concatIterables args) none)
  | .iteratorChunks => do
    requireIteratorReceiver "Iterator.prototype.chunks" thisArg
    match chunkSizeOf (args.headD undefValue) with
    | .error kind => do
      let _ ← closeReceiverAndThrow thisArg kind
        "chunkSize must be an integer between 1 and 2**32 - 1"
      pure undefValue
    | .ok size => do
      let ir ← getIteratorDirect thisArg
      newIteratorHelper (.chunks ir size false)
  | .iteratorWindows => do
    requireIteratorReceiver "Iterator.prototype.windows" thisArg
    match chunkSizeOf (args.headD undefValue) with
    | .error kind => do
      let _ ← closeReceiverAndThrow thisArg kind
        "windowSize must be an integer between 1 and 2**32 - 1"
      pure undefValue
    | .ok size => do
      match undersizedOf (args[1]?.getD undefValue) with
      | none => do
        let _ ← closeReceiverAndThrow thisArg .typeError
          "undersized must be \"only-full\" or \"allow-partial\""
        pure undefValue
      | some allowPartial => do
        let ir ← getIteratorDirect thisArg
        newIteratorHelper (.windows ir size allowPartial [] false)
  | .iteratorZip => do
    let iterables := args.headD undefValue
    if !isObjectValue iterables then
      throwJsError .typeError "Iterator.zip iterables is not an object"
    else do
      let options ← zipOptions (args[1]?.getD undefValue)
      let input ← getIterator iterables
      let iters ← zipCollect input []
      let padding ← zipPaddingFrom iters options.2
      newIteratorHelper (.zip (iters.map some) options.1 padding none)
  | .iteratorZipKeyed => do
    match args.headD undefValue with
    | .obj iterables => do
      let options ← zipOptions (args[1]?.getD undefValue)
      let opened ← zipKeyedCollect iterables [] [] (← readObj iterables).ownKeys
      let padding ←
        if options.2 == undefValue then pure (List.replicate opened.2.length undefValue)
        else zipKeyedPadding opened.2 options.2 opened.1
      newIteratorHelper (.zip (opened.2.map some) options.1 padding
        (some (opened.1.map zipKeyValue)))
    | _ => throwJsError .typeError "Iterator.zipKeyed iterables is not an object"
  | .iteratorHelperNext | .iteratorHelperReturn => do
    let method := match f with
      | .iteratorHelperNext => "next"
      | _ => "return"
    let refuse : EvalM Value :=
      throwJsError .typeError
        s!"{method} method called on incompatible receiver {formatValue thisArg}"
    match thisArg with
    | .obj r => do
      match (← readObj r).kind with
      | .iteratorHelper phase state =>
        let enter (p : HelperPhase) (s : HelperState) : EvalM Unit :=
          modifyObj r (fun o => { o with kind := .iteratorHelper p s })
        match phase, f with
        | .running, _ => throwJsError .typeError "Generator is already running"
        | .completed, _ => createIterResult undefValue true
        | _, .iteratorHelperNext => do
          enter .running state
          match ← attempt (helperStep state) with
          | .error c => do
            enter .completed state
            throwCompletion c
          | .ok none => do
            enter .completed state
            createIterResult undefValue true
          | .ok (some (v, next)) => do
            enter .suspendedYield next
            createIterResult v false
        | .suspendedStart, _ => do
          enter .completed state
          iteratorCloseAll state.underlying none
          createIterResult undefValue true
        | .suspendedYield, _ => do
          enter .running state
          match ← attempt (helperClose state) with
          | .error c => do
            enter .completed state
            throwCompletion c
          | .ok () => do
            enter .completed state
            createIterResult undefValue true
      | _ => refuse
    | _ => refuse
  | _ => pure undefValue
  partial_fixpoint

/-- `JSON.parse`'s tree-to-heap step: allocation and nothing else. An
object's members are *definitions*, so a repeated key is the last one and
`__proto__` becomes an own property rather than a prototype change. -/
def jsonToValue : JsonTree → EvalM Value
  | .null => pure (.prim .null)
  | .bool b => pure (.prim (.bool b))
  | .num x => pure (.prim (.num x))
  | .str text => pure (.prim (.str text))
  | .arr items => do newArray (← jsonToValues items)
  | .obj members => do
    let r ← newObject
    jsonMembersInto r members
    pure (.obj r)
  partial_fixpoint

/-- `jsonToValue`'s list walk. -/
def jsonToValues : List JsonTree → EvalM (List Value)
  | [] => pure []
  | t :: rest => do
    let v ← jsonToValue t
    let vs ← jsonToValues rest
    pure (v :: vs)
  partial_fixpoint

/-- `jsonToValue`'s member walk. -/
def jsonMembersInto (r : Ref) : List (String × JsonTree) → EvalM Unit
  | [] => pure ()
  | (k, t) :: rest => do
    let v ← jsonToValue t
    modifyObj r (fun o => o.define (.str k) (Property.ordinary v))
    jsonMembersInto r rest
  partial_fixpoint

/-- InternalizeJSONProperty (25.5.1.1): the reviver's walk, depth first,
each member replaced or deleted before the holder itself is offered. An
array is walked by its length and an object by its enumerable own string
keys, both re-read from the heap as the walk goes, which is what lets a
reviver see what an earlier call did. -/
def internalizeJsonProperty (holder : Ref) (key : String) (reviver : Value) : EvalM Value := do
  let val ← getProp (.obj holder) key
  match val with
  | .obj r => do
    match (← readObj r).arrayLength? with
    | some (len, _) => reviveElements r reviver 0 len
    | none => reviveKeys r reviver (← readObj r).enumerableKeys
  | _ => pure ()
  callFunction reviver (.obj holder) [.prim (.str key), val]
  partial_fixpoint

/-- The reviver's walk over an array's indices. -/
def reviveElements (r : Ref) (reviver : Value) (i len : Nat) : EvalM Unit := do
  if i < len then do
    let newElement ← internalizeJsonProperty r (Nat.repr i) reviver
    match newElement with
    | .prim .undef => removeIfConfigurable r (.str (Nat.repr i))
    | v => createDataProperty r (.str (Nat.repr i)) v
    reviveElements r reviver (i + 1) len
  else pure ()
  partial_fixpoint

/-- The reviver's walk over an object's keys. -/
def reviveKeys (r : Ref) (reviver : Value) : List String → EvalM Unit
  | [] => pure ()
  | k :: rest => do
    let newElement ← internalizeJsonProperty r k reviver
    match newElement with
    | .prim .undef => removeIfConfigurable r (.str k)
    | v => createDataProperty r (.str k) v
    reviveKeys r reviver rest
  partial_fixpoint

/-- `JSON.stringify`'s PropertyList (25.5.2 step 4.b): the array
replacer's members, strings and Numbers only, ToString'd and
deduplicated, keeping the first occurrence's place. -/
def propertyListOf (acc : List String) : List Value → EvalM (List String)
  | [] => pure acc
  | v :: rest => do
    match ← propertyListItem? v with
    | some k => propertyListOf (if acc.contains k then acc else acc ++ [k]) rest
    | none => propertyListOf acc rest
  partial_fixpoint

/-- One member of an array replacer: a string, a Number, or a wrapper
around one of those, and `none` for everything else. The key it becomes
is a Lean `String`, so it is `toKey`'s lossy conversion at a lone
surrogate, as every property key is. -/
def propertyListItem? (v : Value) : EvalM (Option String) := do
  match v with
  | .prim (.str text) => pure (some text.toKey)
  | .prim (.num x) => pure (some (Number.toDecimalString x))
  | .obj r =>
    match (← readObj r).kind with
    | .number _ | .string _ => do pure (some (← toStringValue v).toKey)
    | _ => pure none
  | _ => pure none
  partial_fixpoint

/-- SerializeJSONProperty (25.5.2.2): one member of a holder, or `none`
for a value JSON has no text for — `undefined`, a symbol, and a callable
— which an object omits and an array writes as `null`. -/
def serializeJsonProperty (st : JsonState) (stack : List Ref) (indent : String)
    (key : String) (holder : Ref) : EvalM (Option String) := do
  let read ← getProp (.obj holder) key
  let converted ← jsonToJson read key
  -- A replacer function is called on the *holder*, with the key.
  let replaced ←
    match st.replacer with
    | some rep => callFunction rep (.obj holder) [.prim (.str key), converted]
    | none => pure converted
  serializeJsonValue st stack indent (← jsonUnwrap replaced)
  partial_fixpoint

/-- SerializeJSONProperty's steps 4–11, once the value is the one to be
written. -/
def serializeJsonValue (st : JsonState) (stack : List Ref) (indent : String) (value : Value) :
    EvalM (Option String) := do
  match value with
  | .prim .null => pure (some "null")
  | .prim (.bool b) => pure (some (if b then "true" else "false"))
  -- The JSON text is a Lean `String`, so a lone surrogate in the value is
  -- U+FFFD here rather than 25.5.2.3's `\ud800` escape (#61).
  | .prim (.str text) => pure (some (quoteJsonString text.toStringLossy))
  | .prim (.num x) =>
    -- A finite Number is `Number::toString`, which is what makes `-0`
    -- serialize as `0`; NaN and the infinities are `null`.
    if Number.FloatOps.tsIsFinite x then pure (some (Number.toDecimalString x))
    else pure (some "null")
  | .prim (.bigint _) => throwJsError .typeError "Do not know how to serialize a BigInt"
  | .prim .undef => pure none
  | .sym _ => pure none
  | .obj r => do
    if ← isCallable value then pure none
    else if stack.contains r then
      throwJsError .typeError "Converting circular structure to JSON"
    else if (← readObj r).isArray then serializeJsonArray st (r :: stack) indent r
    else serializeJsonObject st (r :: stack) indent r
  partial_fixpoint

/-- SerializeJSONProperty step 2: `toJSON` looked up on the value with
`GetV` and called with the key. An object has one to look up, and so
does a BigInt, on `BigInt.prototype`: the one primitive the step names,
so that a program can give BigInts a JSON form. -/
def jsonToJson (value : Value) (key : String) : EvalM Value := do
  match value with
  | .obj _ | .prim (.bigint _) => do
    let toJson ← getProp value "toJSON"
    if ← isCallable toJson then callFunction toJson value [.prim (.str key)]
    else pure value
  | _ => pure value
  partial_fixpoint

/-- SerializeJSONProperty step 4: a Number, a String, a Boolean, or a
BigInt wrapper is unwrapped. -/
def jsonUnwrap (value : Value) : EvalM Value := do
  match value with
  | .obj r =>
    match (← readObj r).kind with
    | .number _ => do pure (Value.prim (.num (← toNumberValue value)))
    | .string _ => do pure (Value.prim (.str (← toStringValue value)))
    | .boolean b => pure (.prim (.bool b))
    | .bigint i => pure (.prim (.bigint i))
    | _ => pure value
  | _ => pure value
  partial_fixpoint

/-- SerializeJSONObject (25.5.2.4). -/
def serializeJsonObject (st : JsonState) (stack : List Ref) (indent : String) (r : Ref) :
    EvalM (Option String) := do
  let stepback := indent
  let inner := indent ++ st.gap
  let keys ←
    match st.propertyList with
    | some ks => pure ks
    | none => pure (← readObj r).enumerableKeys
  let parts ← serializeJsonMembers st stack inner r keys
  if parts.isEmpty then pure (some "{}")
  else if st.gap.isEmpty then pure (some ("{" ++ String.intercalate "," parts ++ "}"))
  else
    pure (some ("{\n" ++ inner ++ String.intercalate (",\n" ++ inner) parts ++
      "\n" ++ stepback ++ "}"))
  partial_fixpoint

/-- An object's members, in order, the omitted ones dropped. -/
def serializeJsonMembers (st : JsonState) (stack : List Ref) (indent : String) (r : Ref) :
    List String → EvalM (List String)
  | [] => pure []
  | k :: rest => do
    let member ← serializeJsonProperty st stack indent k r
    let tail ← serializeJsonMembers st stack indent r rest
    match member with
    | some text =>
      pure ((quoteJsonString k ++ (if st.gap.isEmpty then ":" else ": ") ++ text) :: tail)
    | none => pure tail
  partial_fixpoint

/-- SerializeJSONArray (25.5.2.5). -/
def serializeJsonArray (st : JsonState) (stack : List Ref) (indent : String) (r : Ref) :
    EvalM (Option String) := do
  let stepback := indent
  let inner := indent ++ st.gap
  let len ← toLengthValue (← getProp (.obj r) "length")
  let parts ← serializeJsonElements st stack inner r 0 len
  if parts.isEmpty then pure (some "[]")
  else if st.gap.isEmpty then pure (some ("[" ++ String.intercalate "," parts ++ "]"))
  else
    pure (some ("[\n" ++ inner ++ String.intercalate (",\n" ++ inner) parts ++
      "\n" ++ stepback ++ "]"))
  partial_fixpoint

/-- An array's elements, an omitted one written as `null`. -/
def serializeJsonElements (st : JsonState) (stack : List Ref) (indent : String) (r : Ref)
    (i len : Nat) : EvalM (List String) := do
  if i < len then do
    let element ← serializeJsonProperty st stack indent (Nat.repr i) r
    let rest ← serializeJsonElements st stack indent r (i + 1) len
    pure ((element.getD "null") :: rest)
  else pure []
  partial_fixpoint

/-- `JSON.parse` and `JSON.stringify`. Out of `tarski_eval` for
`callSymbolNative`'s reason. -/
def callJsonNative (f : NativeFn) (_thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .jsonParse => do
    -- The grammar reads a Lean `String`, so a lone surrogate in the text
    -- is U+FFFD before it is parsed (#61).
    let text ← toStringValue (args.headD undefValue)
    match parseJson text.toStringLossy with
    | .error e => throwJsError .syntaxError e.message
    | .ok tree => do
      let unfiltered ← jsonToValue tree
      let reviver := args[1]?.getD undefValue
      if ← isCallable reviver then do
        let root ← newObject
        modifyObj root (fun o => o.define (.str "") (Property.ordinary unfiltered))
        internalizeJsonProperty root "" reviver
      else pure unfiltered
  | .jsonStringify => do
    let value := args.headD undefValue
    let (replacer, propertyList) ← jsonReplacerOf (args[1]?.getD undefValue)
    let space ← jsonSpaceOf (args[2]?.getD undefValue)
    -- A number is clamped to ten spaces, a string is cut to its first
    -- ten characters, and anything else gives no gap at all.
    let gap :=
      match space with
      | .prim (.num x) =>
        match Number.FloatOps.integerOrInfinity? x with
        | some i => spaces (if i ≤ 0 then 0 else if 10 ≤ i then 10 else i.toNat)
        | none => spaces (if x < 0.0 then 0 else 10)
      | .prim (.str text) => (JsString.mk (text.units.take 10)).toStringLossy
      | _ => ""
    let st : JsonState := { replacer, propertyList, gap }
    let wrapper ← newObject
    modifyObj wrapper (fun o => o.define (.str "") (Property.ordinary value))
    match ← serializeJsonProperty st [] "" "" wrapper with
    | some text => pure (.prim (.str text))
    | none => pure undefValue
  | _ => pure undefValue
  partial_fixpoint

/-- RequireObjectCoercible (7.2.1) and then ToString, which is how every
`String.prototype` method but `toString` and `valueOf` reads its
receiver: they are **generic**, so `String.prototype.indexOf.call(123,
"2")` is `1`. `who` names the method, so the refusal says which one was
called on `null`. -/
def requireStringThis (who : String) (v : Value) : EvalM JsString := do
  match v with
  | .prim .undef | .prim .null =>
    throwJsError .typeError s!"String.prototype.{who} called on null or undefined"
  | _ => toStringValue v
  partial_fixpoint

/-- RequireObjectCoercible alone, with `requireStringThis`'s refusal: for
the methods that look a symbol up on an argument before the receiver is
ToString'd. -/
def requireCoercibleThis (who : String) (v : Value) : EvalM Unit :=
  match v with
  | .prim .undef | .prim .null =>
    throwJsError .typeError s!"String.prototype.{who} called on null or undefined"
  | _ => pure ()

/-- GetMethod (7.3.11) of a well-known symbol, as `split`, `replace`, and
`replaceAll` ask it of their search value: only an object is asked, so a
`Symbol.split` planted on `Number.prototype` is never read for `"a1b".split(1)`.
`none` is no method (an absent, `undefined`, or `null` one); one that is
there and not callable is GetMethod's refusal. -/
def symbolMethod (v : Value) (sym : WellKnownSymbol) : EvalM (Option Value) := do
  if !isObjectValue v then pure none
  else
    match ← getProp v sym.key with
    | .prim .undef | .prim .null => pure none
    | f => if ← isCallable f then pure (some f) else throwJsError .typeError "not a function"
  partial_fixpoint

/-- IsRegExp (7.2.8): an object whose `@@match` is truthy. An `undefined`
`@@match` falls to `[[RegExpMatcher]]`, which no object here has. -/
def isRegExp (v : Value) : EvalM Bool := do
  if !isObjectValue v then pure false
  else pure (toBooleanPrim (← getProp v WellKnownSymbol.match.key))
  partial_fixpoint

/-- The search string of `includes`, `startsWith`, and `endsWith`: a
regular expression is refused (22.1.3.8 steps 3–4), and anything else is
ToString'd. -/
def searchStringArg (who : String) (v : Value) : EvalM JsString := do
  if ← isRegExp v then
    throwJsError .typeError
      s!"First argument to String.prototype.{who} must not be a regular expression"
  else toStringValue v
  partial_fixpoint

/-- ToUint32 (7.1.6) on a value: ToNumber and then the library's. -/
def toUint32Value (v : Value) : EvalM Nat := do
  pure (Number.FloatOps.tsToUint32 (← toNumberValue v))
  partial_fixpoint

/-- ToUint16 (7.1.7) on a value, which is what each argument of
`String.fromCharCode` goes through. -/
def toUint16Value (v : Value) : EvalM UInt16 := do
  pure (Number.FloatOps.tsToUint16 (← toNumberValue v))
  partial_fixpoint

/-- A whole argument list through ToUint16, left to right. -/
def toUint16Values : List Value → EvalM (List UInt16)
  | [] => pure []
  | v :: rest => do
    let u ← toUint16Value v
    let us ← toUint16Values rest
    pure (u :: us)
  partial_fixpoint

/-- A relative index argument — `slice`'s and `at`'s — as an absolute
one. The sign of an infinity is read off the Number itself, the library's
`integerOrInfinity?` reporting both the same way. -/
def relativeArg (v : Value) (len : Nat) : EvalM Nat := do
  let x ← toNumberValue v
  pure (JsString.relativeIndex len (Number.FloatOps.integerOrInfinity? x) (x < 0.0))
  partial_fixpoint

/-- A position argument clamped to `[0, len]`, where a negative is 0
rather than an offset from the end: `indexOf`'s, `substring`'s,
`startsWith`'s, and `endsWith`'s. -/
def clampArg (v : Value) (len : Nat) : EvalM Nat := do
  let x ← toNumberValue v
  pure (JsString.clampIndex len (Number.FloatOps.integerOrInfinity? x) (x < 0.0))
  partial_fixpoint

/-- `String.raw`'s walk (22.1.2.4 step 8): each raw segment read through
`Get`, so a getter runs, with the substitution after it — the
substitutions being the arguments after the template. It recurses on a
length the heap named, so it is `rw`'s like `joinElements`. -/
def rawSegments (raw : Ref) (len i : Nat) (subs : List Value) : EvalM JsString := do
  if i < len then
    let seg ← toStringValue (← getProp (.obj raw) (Nat.repr i))
    if i + 1 == len then pure seg
    else do
      let sub ← match subs[i]? with
        | some v => toStringValue v
        | none => pure (JsString.ofString "")
      let rest ← rawSegments raw len (i + 1) subs
      pure (seg ++ sub ++ rest)
  else pure (JsString.ofString "")
  partial_fixpoint

/-- `replaceAll`'s splice over the positions `JsString.matchPositions`
found: the text between two matches, then the replacement, which is a
user function's answer when the replacer is callable and
GetSubstitution's when it is a string. `replace` is this over the one
position `indexOf` found. -/
def spliceMatches (s search : JsString) (repl : Value) (functional : Bool)
    (replStr : JsString) (start : Nat) : List Nat → EvalM JsString
  | [] => pure ⟨s.units.drop start⟩
  | p :: rest => do
    let replacement ←
      if functional then
        toStringValue (← callFunction repl undefValue
          [.prim (.str search), Value.ofNat p, .prim (.str s)])
      else pure (JsString.getSubstitution search s p replStr)
    let tail ← spliceMatches s search repl functional replStr (p + search.length) rest
    pure (⟨(s.units.drop start).take (p - start)⟩ ++ replacement ++ tail)
  partial_fixpoint

/-- The `String` surface: 22.1.2's three statics and 22.1.3's thirty-one
prototype methods.

It is a definition of its own, next to `callReflectNative` and for its
reason: `NativeFn` is already at the ceiling `Tarski/Simp.lean` records,
and these arms are behind one constructor over `StringFn` so that
`callNative`'s own `match` does not grow by thirty-four. Like
`callReflectNative`, it is **not** in `tarski_eval`.

Every arm keeps the specification's step order — the receiver coerced
first, then the arguments left to right — because the suite's
`return-abrupt-from-*` tests pin exactly that; what each one then
computes is one of `Js/String/Ops.lean`'s total functions.

`split`, `replace`, and `replaceAll` ask an object search value for its
`@@split` or `@@replace` method first (`symbolMethod`) and, when it has
one, call it with the receiver *uncoerced*: that lookup sits between
RequireObjectCoercible and the receiver's ToString, which is why those
three arms spell the two halves of `requireStringThis` apart. `includes`,
`startsWith`, `endsWith`, and `replaceAll` ask IsRegExp (`isRegExp`),
which is the `@@match` property alone: there is no `RegExp` (#6), so no
object has a `[[RegExpMatcher]]`. -/
def callStringNative (f : StringFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .fromCharCode => do
    pure (.prim (.str (JsString.fromCharCode (← toUint16Values args))))
  | .fromCodePoint => do
    match JsString.fromCodePoints (← toNumberValues args) with
    | .ok s => pure (.prim (.str s))
    | .error x =>
      throwJsError .rangeError s!"Invalid code point {Number.toDecimalString x}"
  | .raw => do
    let cooked ← toObjectValue (argAt args 0)
    let raw ← toObjectValue (← getProp (.obj cooked) "raw")
    let len ← toLengthValue (← getProp (.obj raw) "length")
    pure (.prim (.str (← rawSegments raw len 0 (args.drop 1))))
  | .at => do
    let s ← requireStringThis "at" thisArg
    let x ← toNumberValue (argAt args 0)
    match Number.FloatOps.integerOrInfinity? x with
    | none => pure undefValue
    | some n =>
      let k := if n < 0 then (s.length : Int) + n else n
      if k < 0 || (s.length : Int) ≤ k then pure undefValue
      else pure (.prim (.str ((s.unitAt? k.toNat).getD (JsString.ofString ""))))
  | .charAt => do
    let s ← requireStringThis "charAt" thisArg
    let i ← toIntegerOrInfinityValue (argAt args 0)
    match i.bind (fun n => if 0 ≤ n then s.unitAt? n.toNat else none) with
    | some u => pure (.prim (.str u))
    | none => pure (.prim (.str ""))
  | .charCodeAt => do
    let s ← requireStringThis "charCodeAt" thisArg
    let i ← toIntegerOrInfinityValue (argAt args 0)
    match i.bind (fun n => if 0 ≤ n then s.codeUnitAt? n.toNat else none) with
    | some u => pure (Value.ofNat u.toNat)
    | none => pure (.prim (.num Js.floatNaN))
  | .codePointAt => do
    let s ← requireStringThis "codePointAt" thisArg
    let i ← toIntegerOrInfinityValue (argAt args 0)
    match i.bind (fun n => if 0 ≤ n then s.codePointAt? n.toNat else none) with
    | some (cp, _) => pure (Value.ofNat cp)
    | none => pure undefValue
  | .concat => do
    let s ← requireStringThis "concat" thisArg
    let parts ← toStringValues args
    pure (.prim (.str (parts.foldl (fun acc t => acc ++ t) s)))
  | .endsWith => do
    let s ← requireStringThis "endsWith" thisArg
    let pat ← searchStringArg "endsWith" (argAt args 0)
    let stop ← match argAt args 1 with
      | .prim .undef => pure s.length
      | v => clampArg v s.length
    pure (.prim (.bool (JsString.endsWith s pat stop)))
  | .includes => do
    let s ← requireStringThis "includes" thisArg
    let pat ← searchStringArg "includes" (argAt args 0)
    let start ← clampArg (argAt args 1) s.length
    pure (.prim (.bool (JsString.includes s pat start)))
  | .indexOf => do
    let s ← requireStringThis "indexOf" thisArg
    let pat ← toStringValue (argAt args 0)
    let start ← clampArg (argAt args 1) s.length
    match JsString.indexOf s pat start with
    | some i => pure (Value.ofNat i)
    | none => pure (.prim (.num (-1.0)))
  | .isWellFormed => do
    let s ← requireStringThis "isWellFormed" thisArg
    pure (.prim (.bool s.isWellFormed))
  | .lastIndexOf => do
    let s ← requireStringThis "lastIndexOf" thisArg
    let pat ← toStringValue (argAt args 0)
    let x ← toNumberValue (argAt args 1)
    -- A NaN position is `+∞`, which is what makes the search start at
    -- the end rather than at 0.
    let start :=
      if !(x == x) then s.length
      else JsString.clampIndex s.length (Number.FloatOps.integerOrInfinity? x) (x < 0.0)
    match JsString.lastIndexOf s pat start with
    | some i => pure (Value.ofNat i)
    | none => pure (.prim (.num (-1.0)))
  | .localeCompare => do
    let s ← requireStringThis "localeCompare" thisArg
    let that ← toStringValue (argAt args 0)
    pure (.prim (.num (JsString.localeCompareUnits s that)))
  | .normalize => do
    let s ← requireStringThis "normalize" thisArg
    let form ← match argAt args 0 with
      | .prim .undef => pure (JsString.ofString "NFC")
      | v => toStringValue v
    match JsString.normalizeForm? s form with
    | some t => pure (.prim (.str t))
    | none =>
      throwJsError .rangeError
        "The normalization form should be one of NFC, NFD, NFKC, NFKD."
  | .padEnd => do pure (.prim (.str (← padWith "padEnd" thisArg args false)))
  | .padStart => do pure (.prim (.str (← padWith "padStart" thisArg args true)))
  | .«repeat» => do
    let s ← requireStringThis "repeat" thisArg
    let x ← toNumberValue (argAt args 0)
    match Number.FloatOps.integerOrInfinity? x with
    | none => throwJsError .rangeError s!"Invalid count value: {Number.toDecimalString x}"
    | some n =>
      if n < 0 then
        throwJsError .rangeError s!"Invalid count value: {Number.toDecimalString x}"
      -- `n = 0` and an empty receiver both answer `""` before the
      -- length check, so `"".repeat(2 ** 31 - 1)` is a string rather
      -- than a `RangeError` and rather than two billion appends.
      else if n == 0 || s.isEmpty then pure (.prim (.str ""))
      else if JsString.maxStringLength < n.toNat * s.length then
        throwJsError .rangeError "Invalid string length"
      else pure (.prim (.str (s.repeatUnits n.toNat)))
  | .replace => do
    requireCoercibleThis "replace" thisArg
    let searchValue := argAt args 0
    let repl := argAt args 1
    match ← symbolMethod searchValue .replace with
    | some replacer => callFunction replacer searchValue [thisArg, repl]
    | none =>
      let s ← toStringValue thisArg
      let search ← toStringValue searchValue
      let functional ← isCallable repl
      let replStr ← if functional then pure (JsString.ofString "") else toStringValue repl
      match JsString.indexOf s search 0 with
      | none => pure (.prim (.str s))
      | some p => do
        pure (.prim (.str (← spliceMatches s search repl functional replStr 0 [p])))
  | .replaceAll => do
    requireCoercibleThis "replaceAll" thisArg
    let searchValue := argAt args 0
    let repl := argAt args 1
    -- 22.1.3.20 step 2.a–b: a regular expression must be global, which
    -- its `flags` say, read before the `@@replace` lookup.
    if ← isRegExp searchValue then
      let flags ← getProp searchValue "flags"
      match flags with
      | .prim .undef | .prim .null =>
        throwJsError .typeError "Cannot convert undefined or null to object"
      | _ => pure ()
      if (JsString.indexOf (← toStringValue flags) (JsString.ofString "g") 0).isNone then
        throwJsError .typeError
          "String.prototype.replaceAll called with a non-global RegExp argument"
    match ← symbolMethod searchValue .replace with
    | some replacer => callFunction replacer searchValue [thisArg, repl]
    | none =>
      let s ← toStringValue thisArg
      let search ← toStringValue searchValue
      let functional ← isCallable repl
      let replStr ← if functional then pure (JsString.ofString "") else toStringValue repl
      pure (.prim (.str
        (← spliceMatches s search repl functional replStr 0 (JsString.matchPositions s search))))
  | .slice => do
    let s ← requireStringThis "slice" thisArg
    let a ← relativeArg (argAt args 0) s.length
    let b ← match argAt args 1 with
      | .prim .undef => pure s.length
      | v => relativeArg v s.length
    pure (.prim (.str (JsString.slice s a b)))
  | .split => do
    requireCoercibleThis "split" thisArg
    match ← symbolMethod (argAt args 0) .split with
    | some splitter => callFunction splitter (argAt args 0) [thisArg, argAt args 1]
    | none =>
      let s ← toStringValue thisArg
      let limit ← match argAt args 1 with
        | .prim .undef => pure 4294967295
        | v => toUint32Value v
      let sep ← toStringValue (argAt args 0)
      if limit == 0 then newArray []
      else
        match argAt args 0 with
        | .prim .undef => newArray [.prim (.str s)]
        | _ => newArray ((JsString.splitOn s sep limit).map (fun t => Value.prim (.str t)))
  | .startsWith => do
    let s ← requireStringThis "startsWith" thisArg
    let pat ← searchStringArg "startsWith" (argAt args 0)
    let start ← clampArg (argAt args 1) s.length
    pure (.prim (.bool (JsString.startsWith s pat start)))
  | .substring => do
    let s ← requireStringThis "substring" thisArg
    let a ← clampArg (argAt args 0) s.length
    let b ← match argAt args 1 with
      | .prim .undef => pure s.length
      | v => clampArg v s.length
    pure (.prim (.str (JsString.substring s a b)))
  | .toLocaleLowerCase => do
    pure (.prim (.str (← requireStringThis "toLocaleLowerCase" thisArg).lowerAscii))
  | .toLocaleUpperCase => do
    pure (.prim (.str (← requireStringThis "toLocaleUpperCase" thisArg).upperAscii))
  | .toLowerCase => do
    pure (.prim (.str (← requireStringThis "toLowerCase" thisArg).lowerAscii))
  | .«toString» => do pure (.prim (.str (← thisStringValue "toString" thisArg)))
  | .«toUpperCase» => do
    pure (.prim (.str (← requireStringThis "toUpperCase" thisArg).upperAscii))
  | .toWellFormed => do
    pure (.prim (.str (← requireStringThis "toWellFormed" thisArg).toWellFormed))
  | .trim => do pure (.prim (.str (← requireStringThis "trim" thisArg).trim))
  | .trimEnd => do pure (.prim (.str (← requireStringThis "trimEnd" thisArg).trimEnd))
  | .trimStart => do pure (.prim (.str (← requireStringThis "trimStart" thisArg).trimStart))
  | .valueOf => do pure (.prim (.str (← thisStringValue "valueOf" thisArg)))
  partial_fixpoint

/-- StringPad (22.1.3.17.1), which `padStart` and `padEnd` differ in one
Bool by. The early return at step 4 comes **before** the filler is
coerced, so `"abc".padStart(0, { toString() { throw } })` does not
throw. -/
def padWith (who : String) (thisArg : Value) (args : List Value) (atStart : Bool) :
    EvalM JsString := do
  let s ← requireStringThis who thisArg
  let maxLength ← toLengthValue (argAt args 0)
  if maxLength ≤ s.length then pure s
  else if JsString.maxStringLength < maxLength then
    throwJsError .rangeError "Invalid string length"
  else do
    let fill ← match argAt args 1 with
      | .prim .undef => pure (JsString.ofString " ")
      | v => toStringValue v
    pure (JsString.pad s maxLength fill atStart)
  partial_fixpoint

/-- GetPrototypeFromConstructor (10.1.13) and OrdinaryObjectCreate on
its answer: the instance is linked to **NewTarget's** `prototype`
property when that is an object, and to the intrinsic `fallback`
otherwise. Reading NewTarget rather than the function being run is what
makes `class B extends A {}` produce a `B` — `A`'s body allocates, but
`B` is the NewTarget the allocation sees.

The fallback is the specification's: the intrinsic prototype of the
constructor doing the work, so `Error.prototype` for an `Error` and
`Object.prototype` for an ordinary function. That is a change from the
null this used to link to, and it is observable exactly once, as
`Test/Tarski/ObjectsTest.lean` pins it: after `F.prototype = 1`, a
`new F()` is still an `Object`. -/
def allocFromConstructor (newTarget : Value) (fallback : Ref) : EvalM Ref := do
  let protoVal ← getProp newTarget "prototype"
  let proto := match protoVal with
    | .obj p => some p
    | _ => some fallback
  allocObj { proto }
  partial_fixpoint

/-- CreateDataPropertyOrThrow (7.3.7): a definition, not a write, so a
setter on the prototype chain cannot intercept a result element and a
non-writable one does not refuse. Every member that fills an array it
allocated uses it, which is why it takes a `Ref` rather than an
array — a species constructor may hand back something that is not one. -/
def createDataPropertyOrThrow (r : Ref) (key : String) (v : Value) : EvalM Unit :=
  definePropertyOrThrow r key
    { value := some v, writable := some true, enumerable := some true,
      configurable := some true }
  partial_fixpoint

/-- ArraySpeciesCreate (10.4.2.3). A non-array allocates an ordinary
array; otherwise `constructor` is read, and **an object constructor is
asked for its `@@species`** (step 4), `null` reading as `undefined`.
`undefined` falls through to ArrayCreate, anything else must meet
IsConstructor, and the result is Construct(C, « len »). `get
Array[@@species]` answers its receiver, so `class A extends Array`
inherits it and `A.prototype.map` builds an `A`. Both reads can reach
user code: `constructor` and `@@species` may each be an accessor. -/
def arraySpeciesCreate (original : Ref) (len : Nat) : EvalM Value := do
  if !(← readObj original).isArray then arrayCreate len
  else
    let ctor ← getProp (.obj original) "constructor"
    let isObj := isObjectValue ctor
    let read ← if isObj then getProp ctor WellKnownSymbol.species.key else pure ctor
    let c := if isObj then speciesOfRead read else read
    if isUndefValue c then arrayCreate len
    else if ← isConstructor c then construct c c [Value.ofNat len]
    else throwJsError .typeError "not a constructor"
  partial_fixpoint

/-- `concat`'s per-argument step (23.1.3.2 steps 5.a–5.c), with
IsConcatSpreadable (23.1.3.2.1) in front of it: a non-object is never
spread; otherwise `@@isConcatSpreadable` is read, and it decides by
ToBoolean unless it is `undefined`, in which case IsArray answers. The
read can reach user code, so it happens once per argument, ahead of the
branch. -/
def spreadInto (out : Ref) (n : Nat) : List Value → EvalM Nat
  | [] => pure n
  | e :: rest => do
    let flag ← if isObjectValue e then getProp e WellKnownSymbol.isConcatSpreadable.key
      else pure undefValue
    let isArray ← match e with
      | .obj r => pure (← readObj r).isArray
      | _ => pure false
    -- A non-object reads `undefined` for the flag and `false` for
    -- IsArray, so the two arms need no test of their own.
    let spreadable := concatSpreadable flag isArray
    match e with
    | .obj r =>
      if spreadable then do
        let len ← lengthOfArrayLike r
        if maxArrayLength < n + len then
          throwJsError .typeError "Array length exceeds 2**53 - 1"
        else do
          copyElements r out 0 n len
          spreadInto out (n + len) rest
      else do
        if maxArrayLength ≤ n then
          throwJsError .typeError "Array length exceeds 2**53 - 1"
        else do
          createDataPropertyOrThrow out (Nat.repr n) e
          spreadInto out (n + 1) rest
    | _ => do
      if maxArrayLength ≤ n then
        throwJsError .typeError "Array length exceeds 2**53 - 1"
      else do
        createDataPropertyOrThrow out (Nat.repr n) e
        spreadInto out (n + 1) rest
  partial_fixpoint

/-- A run of elements copied from one array-like into another, a hole
staying a hole: HasProperty, then Get, then CreateDataPropertyOrThrow.
`slice`'s whole body, `splice`'s list of deleted elements, and `concat`'s
spreading step. It recurses on a count the heap named, so its equation is
`rw`'s and never a simp set's. -/
def copyElements (src out : Ref) (i j count : Nat) : EvalM Unit := do
  if count == 0 then pure ()
  else do
    if ← hasProperty src (Nat.repr i) then
      createDataPropertyOrThrow out (Nat.repr j) (← getProp (.obj src) (Nat.repr i))
    copyElements src out (i + 1) (j + 1) (count - 1)
  partial_fixpoint

/-- A run of elements moved within one array-like, presence and all: a
present source is a Set, a missing one a DeletePropertyOrThrow of the
target. `up` picks the direction, which is what keeps an overlapping move
from overwriting what it has not read yet — `splice`'s shift of the tail,
`shift` and `unshift`'s, and `copyWithin`'s (23.1.3.4 steps 14–18, whose
direction is chosen by the same overlap test). -/
def moveElements (o : Ref) (i j count : Nat) (up : Bool) : EvalM Unit := do
  if count == 0 then pure ()
  else do
    let src := if up then i + count - 1 else i
    let dst := if up then j + count - 1 else j
    if ← hasProperty o (Nat.repr src) then
      setProp (.obj o) (Nat.repr dst) (← getProp (.obj o) (Nat.repr src))
    else do
      let _ ← deleteProp (.obj o) (Nat.repr dst)
      pure ()
    if up then moveElements o i j (count - 1) up
    else moveElements o (i + 1) (j + 1) (count - 1) up
  partial_fixpoint

/-- DeletePropertyOrThrow over a key range, ascending: `splice`'s shrink
and `sort`'s tail of holes. -/
def deleteFrom (o : Ref) (i n : Nat) : EvalM Unit := do
  if i < n then do
    let _ ← deleteProp (.obj o) (Nat.repr i)
    deleteFrom o (i + 1) n
  else pure ()
  partial_fixpoint

/-- `Array.prototype.fill`'s writes (23.1.3.7 step 8). -/
def fillFrom (o : Ref) (v : Value) (i n : Nat) : EvalM Unit := do
  if i < n then do
    setProp (.obj o) (Nat.repr i) v
    fillFrom o v (i + 1) n
  else pure ()
  partial_fixpoint

/-- `Array.prototype.reverse`'s swap (23.1.3.26 step 5), all four
presence cases: two present elements exchange, one present and one
missing moves and deletes, and two missing do nothing at all. -/
def reverseFrom (o : Ref) (lower upper : Nat) : EvalM Unit := do
  if lower < upper then do
    let lk := Nat.repr lower
    let uk := Nat.repr upper
    let lowerExists ← hasProperty o lk
    let lowerValue ← if lowerExists then getProp (.obj o) lk else pure undefValue
    let upperExists ← hasProperty o uk
    let upperValue ← if upperExists then getProp (.obj o) uk else pure undefValue
    if lowerExists && upperExists then do
      setProp (.obj o) lk upperValue
      setProp (.obj o) uk lowerValue
    else if upperExists then do
      setProp (.obj o) lk upperValue
      let _ ← deleteProp (.obj o) uk
      pure ()
    else if lowerExists then do
      let _ ← deleteProp (.obj o) lk
      setProp (.obj o) uk lowerValue
    else pure ()
    reverseFrom o (lower + 1) (upper - 1)
  else pure ()
  partial_fixpoint

/-- `indexOf`'s scan (23.1.3.17 step 8): a hole is skipped, and the test
is IsStrictlyEqual. -/
def indexOfFrom (o : Ref) (v : Value) (i len : Nat) : EvalM (Option Nat) := do
  if i < len then do
    if ← hasProperty o (Nat.repr i) then
      if strictEqValue (← getProp (.obj o) (Nat.repr i)) v then pure (some i)
      else indexOfFrom o v (i + 1) len
    else indexOfFrom o v (i + 1) len
  else pure none
  partial_fixpoint

/-- `lastIndexOf`'s scan (23.1.3.20 step 7), downward. `i` is **one past**
the index to look at, so that the walk can count down through 0 in a
`Nat`. -/
def lastIndexOfFrom (o : Ref) (v : Value) (i : Nat) : EvalM (Option Nat) := do
  if i == 0 then pure none
  else do
    if ← hasProperty o (Nat.repr (i - 1)) then
      if strictEqValue (← getProp (.obj o) (Nat.repr (i - 1))) v then pure (some (i - 1))
      else lastIndexOfFrom o v (i - 1)
    else lastIndexOfFrom o v (i - 1)
  partial_fixpoint

/-- `includes`'s scan (23.1.3.16 step 8): a hole is **not** skipped — it
reads `undefined`, which is what makes `[, 1].includes(undefined)` true
where `[, 1].indexOf(undefined)` is -1 — and the test is SameValueZero. -/
def includesFrom (o : Ref) (v : Value) (i len : Nat) : EvalM Bool := do
  if i < len then do
    if sameValueZeroValue (← getProp (.obj o) (Nat.repr i)) v then pure true
    else includesFrom o v (i + 1) len
  else pure false
  partial_fixpoint

/-- `toLocaleString`'s fold (23.1.3.32), `joinElements`'s twin: each
non-nullish element has its *own* `toLocaleString` Invoked, and the parts
are joined by `,`. There is no locale — ECMA-402 is outside this epic —
so nothing here reads one. -/
def toLocaleStringFrom (o : Ref) (i len : Nat) : EvalM JsString := do
  if i < len then do
    let s ← match ← getProp (.obj o) (Nat.repr i) with
      | .prim .undef => pure (JsString.ofString "")
      | .prim .null => pure (JsString.ofString "")
      | e => do toStringValue (← callFunction (← getProp e "toLocaleString") e [])
    let rest ← toLocaleStringFrom o (i + 1) len
    pure (if i + 1 < len then s ++ JsString.ofString "," ++ rest else s ++ rest)
  else pure (JsString.ofString "")
  partial_fixpoint

/-- CompareArrayElements (23.1.3.30.2): `undefined` sorts last whatever
the comparator says, a comparator's answer is ToNumber'd with a NaN read
as `+0`, and with no comparator the two elements are compared as
strings. -/
def sortCompare (cmp : Option Value) (x y : Value) : EvalM Float := do
  match x, y with
  | .prim .undef, .prim .undef => pure 0.0
  | .prim .undef, _ => pure 1.0
  | _, .prim .undef => pure (-1.0)
  | _, _ =>
    match cmp with
    | some f => do
      let r ← callFunction f undefValue [x, y]
      let v ← toNumberValue r
      -- A comparator answering NaN is +0, which is what makes it stable
      -- rather than arbitrary.
      pure (if v == v then v else 0.0)
    | none => do
      let xs ← toStringValue x
      let ys ← toStringValue y
      let lt := applyBinary .lt (.str xs) (.str ys)
      let gt := applyBinary .lt (.str ys) (.str xs)
      pure (if toBooleanPrim lt then -1.0 else if toBooleanPrim gt then 1.0 else 0.0)
  partial_fixpoint

/-- `Array.of`'s writes (23.1.2.3 step 5), `pushElements`'s twin over
CreateDataPropertyOrThrow rather than Set. -/
def defineElements (out : Ref) (i : Nat) : List Value → EvalM Unit
  | [] => pure ()
  | v :: rest => do
    createDataPropertyOrThrow out (Nat.repr i) v
    defineElements out (i + 1) rest
  partial_fixpoint

/-- The seven callback members in one walk. `HasProperty`, then `Get`,
then `Call(cb, thisArg, « v, k, O »)`: `every`, `some`, `forEach`, `map`,
and `filter` skip a hole, `find` and `findIndex` visit one as
`undefined`; `every` and `some` stop early; `map` defines its result at
`k` and `filter` defines the *element* at a running index of its own, so
a hole stays a hole in one and is dropped in the other.

It recurses on a length the heap named, so its equation is `rw`'s and
never a simp set's. -/
def visitElements (kind : VisitKind) (o : Ref) (cb thisArg : Value) (out : Ref)
    (i len to : Nat) : EvalM Value := do
  if len ≤ i then
    match kind with
    | .every => pure (.prim (.bool true))
    | .some => pure (.prim (.bool false))
    | .find => pure undefValue
    | .findIndex => pure (.prim (.num (-1.0)))
    | .forEach => pure undefValue
    | .map => pure (.obj out)
    | .filter => pure (.obj out)
  else do
    let k := Nat.repr i
    let present ← hasProperty o k
    let visits := match kind with
      | .find => true
      | .findIndex => true
      | _ => present
    if !visits then visitElements kind o cb thisArg out (i + 1) len to
    else do
      let v ← if present then getProp (.obj o) k else pure undefValue
      let r ← callFunction cb thisArg [v, Value.ofNat i, .obj o]
      let truthy := toBooleanPrim r
      match kind with
      | .every =>
        if truthy then visitElements kind o cb thisArg out (i + 1) len to
        else pure (.prim (.bool false))
      | .some =>
        if truthy then pure (.prim (.bool true))
        else visitElements kind o cb thisArg out (i + 1) len to
      | .find =>
        if truthy then pure v
        else visitElements kind o cb thisArg out (i + 1) len to
      | .findIndex =>
        if truthy then pure (Value.ofNat i)
        else visitElements kind o cb thisArg out (i + 1) len to
      | .forEach => visitElements kind o cb thisArg out (i + 1) len to
      | .map => do
        createDataPropertyOrThrow out k r
        visitElements kind o cb thisArg out (i + 1) len to
      | .filter =>
        if truthy then do
          createDataPropertyOrThrow out (Nat.repr to) v
          visitElements kind o cb thisArg out (i + 1) len (to + 1)
        else visitElements kind o cb thisArg out (i + 1) len to
  partial_fixpoint

/-- The first present element at or after `i`, with its index:
`reduce`'s initial accumulator when it was given none (23.1.3.24 step
6.b). -/
def firstPresent (o : Ref) (i len : Nat) : EvalM (Option (Nat × Value)) := do
  if len ≤ i then pure none
  else do
    if ← hasProperty o (Nat.repr i) then do
      let v ← getProp (.obj o) (Nat.repr i)
      pure (some (i, v))
    else firstPresent o (i + 1) len
  partial_fixpoint

/-- `firstPresent` from the other end, `i` being **one past** the index
to look at: `reduceRight`'s initial accumulator. -/
def lastPresent (o : Ref) (i : Nat) : EvalM (Option (Nat × Value)) := do
  if i == 0 then pure none
  else do
    if ← hasProperty o (Nat.repr (i - 1)) then do
      let v ← getProp (.obj o) (Nat.repr (i - 1))
      pure (some (i - 1, v))
    else lastPresent o (i - 1)
  partial_fixpoint

/-- `reduce`'s fold (23.1.3.24 step 8), a hole skipped without a call. -/
def reduceFrom (o : Ref) (cb acc : Value) (i len : Nat) : EvalM Value := do
  if len ≤ i then pure acc
  else do
    if ← hasProperty o (Nat.repr i) then do
      let v ← getProp (.obj o) (Nat.repr i)
      let acc' ← callFunction cb undefValue [acc, v, Value.ofNat i, .obj o]
      reduceFrom o cb acc' (i + 1) len
    else reduceFrom o cb acc (i + 1) len
  partial_fixpoint

/-- `reduceRight`'s fold (23.1.3.25 step 8), counting down; `i` is one
past the index, as `lastPresent`'s is. -/
def reduceRightFrom (o : Ref) (cb acc : Value) (i : Nat) : EvalM Value := do
  if i == 0 then pure acc
  else do
    if ← hasProperty o (Nat.repr (i - 1)) then do
      let v ← getProp (.obj o) (Nat.repr (i - 1))
      let acc' ← callFunction cb undefValue [acc, v, Value.ofNat (i - 1), .obj o]
      reduceRightFrom o cb acc' (i - 1)
    else reduceRightFrom o cb acc (i - 1)
  partial_fixpoint

/-- FlattenIntoArray (23.1.3.13.1), `flat`'s body and `flatMap`'s. A
`depth` of `none` is `+∞`; `some 0` copies. An element is spread when it
is an array and the depth is not spent, which is IsArray and nothing more
— `@@isConcatSpreadable` has no part in this one even in the
specification. The answer is the next free index in the target, which is
what makes the recursive call compose. -/
def flattenInto (target source : Ref) (sourceLen start : Nat) (depth : Option Nat)
    (mapper : Option (Value × Value)) (i : Nat) : EvalM Nat := do
  if sourceLen ≤ i then pure start
  else do
    let k := Nat.repr i
    if ← hasProperty source k then do
      let raw ← getProp (.obj source) k
      let e ← match mapper with
        | none => pure raw
        | some ft => callFunction ft.1 ft.2 [raw, Value.ofNat i, .obj source]
      let deeper := match depth with
        | none => true
        | some d => 0 < d
      let inner ← match e with
        | .obj r => do
          let arr := (← readObj r).isArray
          pure (if deeper && arr then some r else none)
        | _ => pure none
      match inner with
      | some r => do
        let elementLen ← lengthOfArrayLike r
        let next ← flattenInto target r elementLen start (depth.map (· - 1)) none 0
        flattenInto target source sourceLen next depth mapper (i + 1)
      | none =>
        if maxArrayLength ≤ start then
          throwJsError .typeError "Array length exceeds 2**53 - 1"
        else do
          createDataPropertyOrThrow target (Nat.repr start) e
          flattenInto target source sourceLen (start + 1) depth mapper (i + 1)
    else flattenInto target source sourceLen start depth mapper (i + 1)
  partial_fixpoint

/-- SortIndexedProperties (23.1.3.30.1) with holes skipped: the elements
`sort` actually orders, in index order. -/
def collectPresent (o : Ref) (i len : Nat) : EvalM (List Value) := do
  if len ≤ i then pure []
  else do
    if ← hasProperty o (Nat.repr i) then do
      let v ← getProp (.obj o) (Nat.repr i)
      let rest ← collectPresent o (i + 1) len
      pure (v :: rest)
    else collectPresent o (i + 1) len
  partial_fixpoint

/-- The merge of a stable merge sort: the left element stays first unless
the comparator puts it strictly after, which is what makes the sort
stable. -/
def mergeValues (cmp : Option Value) : List Value → List Value → EvalM (List Value)
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    let c ← sortCompare cmp x y
    if 0.0 < c then do
      let rest ← mergeValues cmp (x :: xs) ys
      pure (y :: rest)
    else do
      let rest ← mergeValues cmp xs (y :: ys)
      pure (x :: rest)
  partial_fixpoint

/-- `sort`'s ordering: a **stable merge sort**, which the specification
requires the sort to be. Merge rather than insertion because a user
comparator is an evaluator call per comparison and
`sort/stability-2048-elements.js` would make two million of them. -/
def mergeSortValues (cmp : Option Value) : List Value → EvalM (List Value)
  | [] => pure []
  | [x] => pure [x]
  | xs => do
    let l ← mergeSortValues cmp (xs.take (xs.length / 2))
    let r ← mergeSortValues cmp (xs.drop (xs.length / 2))
    mergeValues cmp l r
  partial_fixpoint

/-- `Array.from`'s loop over an array-like (23.1.2.1 step 7.e). There is
no HasProperty here — the specification has none — so a hole arrives as
`undefined` rather than staying a hole. -/
def fromArrayLike (src out : Ref) (i len : Nat) (mapper : Option (Value × Value)) :
    EvalM Unit := do
  if len ≤ i then pure ()
  else do
    let raw ← getProp (.obj src) (Nat.repr i)
    let v ← match mapper with
      | none => pure raw
      | some ft => callFunction ft.1 ft.2 [raw, Value.ofNat i]
    createDataPropertyOrThrow out (Nat.repr i) v
    fromArrayLike src out (i + 1) len mapper
  partial_fixpoint

/-- `Array.from`'s loop over an iterable (23.1.2.1 step 4.d), answering
the count of elements written, which is the `length` the caller sets.
A throw from the mapper or from the definition closes the iterator (steps
4.d.iv and 4.d.vi's IfAbruptCloseIterator); a throw from the step itself
propagates with no close, the iterator having thrown for itself. Recurses
until a heap value says stop, so it is `rw`'s and never a simp set's. -/
def fromIterable (ir : IteratorRecord) (out : Ref) (k : Nat) (mapper : Option (Value × Value)) :
    EvalM Nat := do
  match ← iteratorStep ir with
  | none => pure k
  | some raw =>
    match ← attempt (do
      let v ← match mapper with
        | none => pure raw
        | some ft => callFunction ft.1 ft.2 [raw, Value.ofNat k]
      createDataPropertyOrThrow out (Nat.repr k) v) with
    | .ok () => fromIterable ir out (k + 1) mapper
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
  partial_fixpoint

/-- `findLast` and `findLastIndex` (23.1.3.11, .12): `find`'s walk
counting down, every index visited and a hole read as `undefined` as
there. `i` is **one past** the index to look at, as `lastIndexOfFrom`'s
is, so that the walk can count down through 0 in a `Nat`. They are not
two more `VisitKind`s because the direction is the whole difference, and
a kind only a downward walk can run would be a dead arm of
`visitElements`. -/
def findLastFrom (index : Bool) (o : Ref) (cb thisArg : Value) (i : Nat) : EvalM Value := do
  if i == 0 then pure (if index then .prim (.num (-1.0)) else undefValue)
  else do
    let k := i - 1
    let v ← getProp (.obj o) (Nat.repr k)
    let r ← callFunction cb thisArg [v, Value.ofNat k, .obj o]
    if toBooleanPrim r then pure (if index then Value.ofNat k else v)
    else findLastFrom index o cb thisArg k
  partial_fixpoint

/-- A run of elements copied *through* holes: Get, then
CreateDataPropertyOrThrow, with no HasProperty between them, so a hole
arrives as `undefined` and is an own property of the result. The
change-by-copy members' copying step (23.1.3.36 steps 15–19, 23.1.3.39
step 9), where `copyElements` is `slice`'s and keeps a hole. -/
def copyThrough (src out : Ref) (i j count : Nat) : EvalM Unit := do
  if count == 0 then pure ()
  else do
    createDataPropertyOrThrow out (Nat.repr j) (← getProp (.obj src) (Nat.repr i))
    copyThrough src out (i + 1) (j + 1) (count - 1)
  partial_fixpoint

/-- `toReversed`'s copy (23.1.3.34 step 5): the element at `len - k - 1`
read through, then defined at `k`, so the reads happen in descending
order. -/
def reverseInto (src out : Ref) (k len : Nat) : EvalM Unit := do
  if k < len then do
    createDataPropertyOrThrow out (Nat.repr k) (← getProp (.obj src) (Nat.repr (len - k - 1)))
    reverseInto src out (k + 1) len
  else pure ()
  partial_fixpoint

/-- The rest of the `Array` surface: the whole of 23.1.3 but the four
iterator members (lakatos-ts/lakatos#394), plus `Array.from` and `Array.of`.

It is a definition of its own rather than twenty-nine more arms of
`callNative` for the reason `callReflectNative` is one — `NativeFn` has
eighty-nine constructors now, and a `match` over all of them with a body
this size is one whose equation lemmas the compiler cannot generate.

Each arm is in its section's own step order — ToObject first, then
LengthOfArrayLike, then the argument coercions — so a poisoned `valueOf`
runs where the specification runs it. Every one of them is **generic over
an array-like**: the four internal methods are `getProp`, `hasProperty`,
`setProp`, and `deleteProp`, and a result is filled in with
CreateDataPropertyOrThrow, which works on a species-constructed
non-array too.

The arm for anything else is unreachable: `callNative` routes exactly the
twenty-nine constructors below here. -/
def callArrayNative (f : NativeFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .arrayToString => do
    -- 23.1.3.36: the receiver's *own* `join` if it has a callable one,
    -- and `Object.prototype.toString` otherwise.
    let o ← toObjectValue thisArg
    let f ← getProp (.obj o) "join"
    let callable ← isCallable f
    if callable then callFunction f (.obj o) []
    else callNative .objectProtoToString (.obj o) []
  | .arrayToLocaleString => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let s ← toLocaleStringFrom o 0 len
    pure (.prim (.str s))
  | .arrayAt => do
    -- 23.1.3.1. The one member that does not clamp: an index past either
    -- end is `undefined`, and so is either infinity.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let idx ← toNumberValue (args.headD undefValue)
    match Number.FloatOps.integerOrInfinity? idx with
    | none => pure undefValue
    | some i =>
      let k : Int := if 0 ≤ i then i else (len : Int) + i
      if k < 0 || (len : Int) ≤ k then pure undefValue
      else getProp (.obj o) (Nat.repr k.toNat)
  | .arrayConcat => do
    -- 23.1.3.2. The receiver is the first item, so `[].concat(1)` and
    -- `Array.prototype.concat.call(1)` differ only in where the 1 lands.
    let o ← toObjectValue thisArg
    let a ← arraySpeciesCreate o 0
    let out ← toObjectValue a
    let n ← spreadInto out 0 (Value.obj o :: args)
    setProp a "length" (Value.ofNat n)
    pure a
  | .arrayCopyWithin => do
    -- 23.1.3.4. The direction is the overlap test of step 13.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let toArg ← toNumberValue (args.headD undefValue)
    let to := relativeIndex toArg len
    let srcArg ← toNumberValue (args[1]?.getD undefValue)
    let src := relativeIndex srcArg len
    let fin ← match args[2]?.getD undefValue with
      | .prim .undef => pure len
      | v => do
        let x ← toNumberValue v
        pure (relativeIndex x len)
    let count := min (fin - src) (len - to)
    moveElements o src to count (src < to && to < src + count)
    pure (.obj o)
  | .arrayFill => do
    -- 23.1.3.7. The value is not coerced; the two bounds are.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let startArg ← toNumberValue (args[1]?.getD undefValue)
    let k := relativeIndex startArg len
    let fin ← match args[2]?.getD undefValue with
      | .prim .undef => pure len
      | v => do
        let x ← toNumberValue v
        pure (relativeIndex x len)
    fillFrom o (args.headD undefValue) k fin
    pure (.obj o)
  | .arrayIncludes => do
    -- 23.1.3.16. An empty receiver answers `false` **before** `fromIndex`
    -- is coerced, so a poisoned `valueOf` there never runs.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then pure (.prim (.bool false))
    else do
      let fromArg ← toNumberValue (args[1]?.getD undefValue)
      let k := relativeIndex fromArg len
      let found ← includesFrom o (args.headD undefValue) k len
      pure (.prim (.bool found))
  | .arrayIndexOf => do
    -- 23.1.3.17, ordered as `includes` is.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then pure (.prim (.num (-1.0)))
    else do
      let fromArg ← toNumberValue (args[1]?.getD undefValue)
      let k := relativeIndex fromArg len
      let found ← indexOfFrom o (args.headD undefValue) k len
      match found with
      | some i => pure (Value.ofNat i)
      | none => pure (.prim (.num (-1.0)))
  | .arrayLastIndexOf => do
    -- 23.1.3.20. An absent `fromIndex` starts at the last element; a
    -- `-∞` one answers -1 without looking at anything.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then pure (.prim (.num (-1.0)))
    else do
      -- An absent `fromIndex` is the last index; one that is present and
      -- `undefined` is ToIntegerOrInfinity's 0, so the default is a value
      -- rather than a branch past the coercion.
      let fromArg ← match args[1]? with
        | none => pure (Value.ofNat (len - 1))
        | some v => pure v
      let x ← toNumberValue fromArg
      match lastIndexStart x len with
      | none => pure (.prim (.num (-1.0)))
      | some k => do
        let found ← lastIndexOfFrom o (args.headD undefValue) (k + 1)
        match found with
        | some i => pure (Value.ofNat i)
        | none => pure (.prim (.num (-1.0)))
  | .arrayPop => do
    -- 23.1.3.22. An empty receiver still has its `length` written, which
    -- is what makes `Object.freeze([]).pop()` throw.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then do
      setProp (.obj o) "length" (Value.ofNat 0)
      pure undefValue
    else do
      let v ← getProp (.obj o) (Nat.repr (len - 1))
      let _ ← deleteProp (.obj o) (Nat.repr (len - 1))
      setProp (.obj o) "length" (Value.ofNat (len - 1))
      pure v
  | .arrayShift => do
    -- 23.1.3.27, `pop`'s twin at the other end: the tail moves down one.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then do
      setProp (.obj o) "length" (Value.ofNat 0)
      pure undefValue
    else do
      let v ← getProp (.obj o) "0"
      moveElements o 1 0 (len - 1) false
      let _ ← deleteProp (.obj o) (Nat.repr (len - 1))
      setProp (.obj o) "length" (Value.ofNat (len - 1))
      pure v
  | .arrayUnshift => do
    -- 23.1.3.37. The tail moves up first, from the top down, so an
    -- overlapping move does not overwrite what it has not read.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if maxArrayLength < len + args.length then
      throwJsError .typeError "Array length exceeds 2**53 - 1"
    else do
      if args.isEmpty then pure () else moveElements o 0 args.length len true
      pushElements (.obj o) 0 args
      setProp (.obj o) "length" (Value.ofNat (len + args.length))
      pure (Value.ofNat (len + args.length))
  | .arrayReverse => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    if len == 0 then pure (.obj o)
    else do
      reverseFrom o 0 (len - 1)
      pure (.obj o)
  | .arraySlice => do
    -- 23.1.3.28. The result's `length` is the count, holes and all.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let startArg ← toNumberValue (args.headD undefValue)
    let k := relativeIndex startArg len
    let fin ← match args[1]?.getD undefValue with
      | .prim .undef => pure len
      | v => do
        let x ← toNumberValue v
        pure (relativeIndex x len)
    let count := fin - k
    let a ← arraySpeciesCreate o count
    let out ← toObjectValue a
    copyElements o out k 0 count
    setProp a "length" (Value.ofNat count)
    pure a
  | .arraySplice => do
    -- 23.1.3.31. An absent `deleteCount` takes the whole tail; one that
    -- is present and `undefined` is ToIntegerOrInfinity's 0, which is why
    -- the two are separate arms of the match rather than a `getD`.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let startArg ← toNumberValue (args.headD undefValue)
    let start := relativeIndex startArg len
    let items := args.drop 2
    let delCount ← match args with
      | [] => pure 0
      | [_] => pure (len - start)
      | _ :: d :: _ => do
        let x ← toNumberValue d
        pure (spliceDeleteCount x (len - start))
    if maxArrayLength < len + items.length - delCount then
      throwJsError .typeError "Array length exceeds 2**53 - 1"
    else do
      let a ← arraySpeciesCreate o delCount
      let out ← toObjectValue a
      copyElements o out start 0 delCount
      setProp a "length" (Value.ofNat delCount)
      let newLen := len + items.length - delCount
      if items.length < delCount then do
        moveElements o (start + delCount) (start + items.length) (len - start - delCount) false
        deleteFrom o newLen len
      else if delCount < items.length then
        moveElements o (start + delCount) (start + items.length) (len - start - delCount) true
      else pure ()
      pushElements (.obj o) start items
      setProp (.obj o) "length" (Value.ofNat newLen)
      pure a
  | .arrayEvery => do
    -- 23.1.3.6. The callback is checked after ToObject and the length
    -- and before any element, so `[].every(1)` still throws.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    visitElements .every o (args.headD undefValue) (args[1]?.getD undefValue) o 0 len 0
  | .arraySome => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    visitElements .some o (args.headD undefValue) (args[1]?.getD undefValue) o 0 len 0
  | .arrayFind => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    visitElements .find o (args.headD undefValue) (args[1]?.getD undefValue) o 0 len 0
  | .arrayFindIndex => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    visitElements .findIndex o (args.headD undefValue) (args[1]?.getD undefValue) o 0 len 0
  | .arrayForEach => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    visitElements .forEach o (args.headD undefValue) (args[1]?.getD undefValue) o 0 len 0
  | .arrayMap => do
    -- 23.1.3.21. The result's length is fixed at the start, so an
    -- element the callback appends is not visited and not mapped.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    let a ← arraySpeciesCreate o len
    let out ← toObjectValue a
    visitElements .map o (args.headD undefValue) (args[1]?.getD undefValue) out 0 len 0
  | .arrayFilter => do
    -- 23.1.3.8, whose result starts empty and grows at its own index.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    let a ← arraySpeciesCreate o 0
    let out ← toObjectValue a
    visitElements .filter o (args.headD undefValue) (args[1]?.getD undefValue) out 0 len 0
  | .arrayReduce => do
    -- 23.1.3.24. With no initial value the accumulator is the first
    -- *present* element, and an array with none at all is the refusal.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    match args[1]? with
    | some init => reduceFrom o (args.headD undefValue) init 0 len
    | none => do
      let first ← firstPresent o 0 len
      match first with
      | none => throwJsError .typeError "Reduce of empty array with no initial value"
      | some iv => reduceFrom o (args.headD undefValue) iv.2 (iv.1 + 1) len
  | .arrayReduceRight => do
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    match args[1]? with
    | some init => reduceRightFrom o (args.headD undefValue) init len
    | none => do
      let last ← lastPresent o len
      match last with
      | none => throwJsError .typeError "Reduce of empty array with no initial value"
      | some iv => reduceRightFrom o (args.headD undefValue) iv.2 iv.1
  | .arrayFlat => do
    -- 23.1.3.13. An absent depth and an `undefined` one are both 1.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let depth : Option Nat ← match args.headD undefValue with
      | .prim .undef => pure (some 1)
      | v => do
        let x ← toNumberValue v
        pure (flatDepth x)
    let a ← arraySpeciesCreate o 0
    let out ← toObjectValue a
    let _ ← flattenInto out o len 0 depth none 0
    pure a
  | .arrayFlatMap => do
    -- 23.1.3.14: `flat` at depth one with a mapper in front of it.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    let a ← arraySpeciesCreate o 0
    let out ← toObjectValue a
    let _ ← flattenInto out o len 0 (some 1)
      (some (args.headD undefValue, args[1]?.getD undefValue)) 0
    pure a
  | .arraySort => do
    -- 23.1.3.30. The comparator is checked **first**, ahead of ToObject
    -- (`sortComparator` says why).
    let cmp ← sortComparator (args.headD undefValue)
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let items ← collectPresent o 0 len
    let sorted ← mergeSortValues cmp items
    pushElements (.obj o) 0 sorted
    deleteFrom o sorted.length len
    pure (.obj o)
  | .arrayFindLast => do
    -- 23.1.3.11, `find` counting down: the callback is checked after
    -- ToObject and the length and before any element, as `find`'s is.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    findLastFrom false o (args.headD undefValue) (args[1]?.getD undefValue) len
  | .arrayFindLastIndex => do
    -- 23.1.3.12, `findIndex` counting down.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    requireCallable (args.headD undefValue)
    findLastFrom true o (args.headD undefValue) (args[1]?.getD undefValue) len
  | .arrayToReversed => do
    -- 23.1.3.34. ArrayCreate rather than ArraySpeciesCreate, as all
    -- four change-by-copy members have it: a subclass's `toReversed`
    -- answers a plain `Array`, and a length past 2^32 - 1 is ArrayCreate's
    -- `RangeError` before any element is read.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let a ← arrayCreate len
    let out ← toObjectValue a
    reverseInto o out 0 len
    pure a
  | .arrayToSorted => do
    -- 23.1.3.35. The comparator check is first, as `sort`'s is; the
    -- result is allocated before the elements are read, and every
    -- element — a hole as `undefined` — is read before any comparison
    -- (SortIndexedProperties with holes read through).
    let cmp ← sortComparator (args.headD undefValue)
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let a ← arrayCreate len
    let out ← toObjectValue a
    let items ← listFromArrayLike (.obj o) 0 len
    let sorted ← mergeSortValues cmp items
    defineElements out 0 sorted
    pure a
  | .arrayToSpliced => do
    -- 23.1.3.36. `splice`'s arguments, the three absences told apart as
    -- there: no `start` is no deletion, no `skipCount` is the whole
    -- tail, and an `undefined` one is ToIntegerOrInfinity's 0. The
    -- result is the receiver's elements around the gap read through,
    -- with the items between them; nothing in the gap is read.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let startArg ← toNumberValue (args.headD undefValue)
    let start := relativeIndex startArg len
    let items := args.drop 2
    let skip ← match args with
      | [] => pure 0
      | [_] => pure (len - start)
      | _ :: d :: _ => do
        let x ← toNumberValue d
        pure (spliceDeleteCount x (len - start))
    let newLen := len + items.length - skip
    if maxArrayLength < newLen then
      throwJsError .typeError "Array length exceeds 2**53 - 1"
    else do
      let a ← arrayCreate newLen
      let out ← toObjectValue a
      copyThrough o out 0 0 start
      defineElements out start items
      copyThrough o out (start + skip) (start + items.length) (len - start - skip)
      pure a
  | .arrayWith => do
    -- 23.1.3.39. A relative index, but one outside the array is a
    -- `RangeError` rather than a clamp — checked before the result is
    -- allocated — and the element it replaces is never read.
    let o ← toObjectValue thisArg
    let len ← lengthOfArrayLike o
    let rel ← toIntegerOrInfinityValue (args.headD undefValue)
    match withIndex rel len with
    | none => throwJsError .rangeError "Invalid index"
    | some k => do
      let a ← arrayCreate len
      let out ← toObjectValue a
      copyThrough o out 0 0 k
      createDataPropertyOrThrow out (Nat.repr k) (args[1]?.getD undefValue)
      copyThrough o out (k + 1) (k + 1) (len - k - 1)
      pure a
  | .arrayFrom => do
    -- 23.1.2.1. A constructor `this` builds the result, which is what
    -- `Array.from.call(A, …)` observes: with no arguments on the
    -- iterable path (step 4.a) and with the length on the array-like one
    -- (step 5.e).
    let mapper : Option (Value × Value) ← match args[1]?.getD undefValue with
      | .prim .undef => pure none
      | v => do
        requireCallable v
        pure (some (v, args[2]?.getD undefValue))
    let items := args.headD undefValue
    -- Step 3, GetMethod(items, @@iterator): a nullish member is the
    -- array-like path, a callable one the iterable path, and anything
    -- else the refusal GetIterator makes. A nullish `items` reads no
    -- member — step 5's ToObject is what refuses it, and with its own
    -- message.
    let usingIterator : Option Value ← match args.headD undefValue with
      | .prim .undef | .prim .null => pure none
      | v => do
        match ← getProp v WellKnownSymbol.iterator.key with
        | .prim .undef | .prim .null => pure none
        | m => do
          if ← isCallable m then pure (some m)
          else throwJsError .typeError s!"{formatValue v} is not iterable"
    match usingIterator with
    | some m => do
      let ctor ← isConstructor thisArg
      let a ← if ctor then construct thisArg thisArg [] else arrayCreate 0
      let out ← toObjectValue a
      -- GetIteratorFromMethod (7.4.2), `next` read once as `getIterator`
      -- reads it.
      let ir : IteratorRecord ← match ← callFunction m items [] with
        | .obj r => do pure { iterator := .obj r, next := ← getProp (.obj r) "next" }
        | _ => throwJsError .typeError "Result of the Symbol.iterator method is not an object"
      let len ← fromIterable ir out 0 mapper
      setProp a "length" (Value.ofNat len)
      pure a
    | none => do
      let src ← toObjectValue items
      let len ← lengthOfArrayLike src
      let ctor ← isConstructor thisArg
      let a ← if ctor then construct thisArg thisArg [Value.ofNat len] else arrayCreate len
      let out ← toObjectValue a
      fromArrayLike src out 0 len mapper
      setProp a "length" (Value.ofNat len)
      pure a
  | .arrayOf => do
    -- 23.1.2.3, the same allocation over the argument list: `Array.of(7)`
    -- is one element where `Array(7)` is seven holes.
    let ctor ← isConstructor thisArg
    let a ← if ctor then construct thisArg thisArg [Value.ofNat args.length]
      else arrayCreate args.length
    let out ← toObjectValue a
    defineElements out 0 args
    setProp a "length" (Value.ofNat args.length)
    pure a
  | .arraySpecies =>
    -- `get Array[@@species]` (23.1.2.5): an accessor whose body is its
    -- own receiver, which is the whole of what makes a subclass its own
    -- species.
    pure thisArg
  | _ => pure undefValue
  partial_fixpoint




/-- Whether `p` is on `o`'s prototype chain, `o` itself not counted —
`[[HasInstance]]`'s walk. No fuel, as `getProp` has none: a cycle is a
program that does not terminate, and `Object.setPrototypeOf` refuses to
build one (10.4.7.2 step 8) for exactly that reason. -/
def protoChainHas (o p : Ref) : EvalM Bool := do
  match (← readObj o).proto with
  | none => pure false
  | some q => if q == p then pure true else protoChainHas q p
  partial_fixpoint

/-- `[[Construct]]`. `newTarget` is the spec's NewTarget: the same
function for a plain `new f()`, and the *derived* class for a `super()`
call, which is what gives a subclass's instances the subclass's
prototype. A constructor that returns an object returns that object, and
one that returns anything else returns the instance. An arrow has no
`[[Construct]]`. -/
def construct (f : Value) (newTarget : Value) (args : List Value) : EvalM Value :=
  match f with
  | .prim _ => throwJsError .typeError "not a constructor"
  | .sym _ => throwJsError .typeError "not a constructor"
  | .obj r => do
    let o ← readObj r
    match o.callable with
    | none => throwJsError .typeError "not a constructor"
    | some (.native (.errorCtor k)) => do
      -- The native answers the object it was handed, so the
      -- return-object rule below holds trivially and is not written out.
      -- `[[ErrorData]]` is what `Object.prototype.toString` reads.
      let fresh ← allocFromConstructor newTarget k.protoRef
      modifyObj fresh (fun o => { o with kind := .error })
      callNative (.errorCtor k) (.obj fresh) args
    | some (.native .aggregateErrorCtor) => do
      let fresh ← allocFromConstructor newTarget aggregateErrorProtoRef
      modifyObj fresh (fun o => { o with kind := .error })
      callNative .aggregateErrorCtor (.obj fresh) args
    | some (.native n) =>
      if n.constructs then constructNative n newTarget args
      else throwJsError .typeError "not a constructor"
    | some (.bound b) =>
      if b.constructs then constructBound b newTarget f args
      else throwJsError .typeError "not a constructor"
    | some (.closure c) =>
      match c.kind with
      | .arrow | .method => throwJsError .typeError "not a constructor"
      | .classCtor derived implicit => constructClass r c derived implicit newTarget args
      | .ordinary => do
        -- `runConstructor` rather than `callFunction`: the body is the
        -- same, but its `new.target` is NewTarget and not `undefined`.
        let fresh ← allocFromConstructor newTarget objectProtoRef
        match ← runConstructor r c (some (.obj fresh)) newTarget args with
        | (.obj result, _) => pure (.obj result)
        | _ => pure (.obj fresh)
  partial_fixpoint

/-- `[[Construct]]` of a bound function (10.4.1.2): the target
constructs, and NewTarget is repointed at it when the bound function
itself was the NewTarget. Split out for the reason `callBound` is. -/
def constructBound (b : BoundFunction) (newTarget f : Value) (args : List Value) :
    EvalM Value :=
  construct (.obj b.target)
    (if strictEqValue newTarget f then .obj b.target else newTarget)
    (b.boundArgs ++ args)
  partial_fixpoint

/-- A class constructor's `[[Construct]]` (15.7.15). The three shapes
are the specification's three: a **base** class allocates the instance
against NewTarget, initializes its fields, and runs the body with `this`
already bound; a **derived** class with a constructor of its own runs the
body with `this` *unbound* and lets `super()` bind it, which is what
makes reading `this` before `super()` the dead zone rather than a special
check; a **derived implicit** constructor — the one a class without a
constructor gets — forwards its arguments to the parent and initializes
the fields on whatever came back.

A base constructor may return anything: an object replaces the instance
and a primitive is ignored. A derived one may not — `undefined` answers
the bound `this` and any other primitive is a `TypeError` — because the
instance it would be discarding is the parent's. -/
def constructClass (r : Ref) (c : Closure) (derived implicit : Bool)
    (newTarget : Value) (args : List Value) : EvalM Value := do
  if derived then
    if implicit then
      match ← superConstructor r with
      | none =>
        throwJsError .typeError
          "Super constructor null of anonymous class is not a constructor"
      | some parent => do
        let result ← construct (.obj parent) newTarget args
        initializeInstance r result
        pure result
    else do
      let (returned, bound) ← runConstructor r c none newTarget args
      match returned with
      | .obj _ => pure returned
      | .prim .undef =>
        match bound with
        | some t => pure t
        | none =>
          throwJsError .referenceError
            ("Must call super constructor in derived class before accessing 'this' " ++
              "or returning from derived constructor")
      | _ =>
        throwJsError .typeError "Derived constructors may only return object or undefined"
  else do
    let fresh ← allocFromConstructor newTarget objectProtoRef
    initializeInstance r (.obj fresh)
    if implicit then pure (.obj fresh)
    else
      match ← runConstructor r c (some (.obj fresh)) newTarget args with
      | (.obj result, _) => pure (.obj result)
      | _ => pure (.obj fresh)
  partial_fixpoint

/-- A class constructor's body, run in a scope carrying the four
reserved bindings. The `this` cell is **immutable and possibly
uninitialized**: a base constructor gets it filled in, a derived one
gets it empty and `super()` initializes it, so the dead zone the
evaluator already has is the mechanism.

Both the body's answer and the `this` cell's final contents come out,
because a derived constructor's answer depends on the second: the cell
is read once, after the body, since `super()` may have run anywhere
inside it. -/
def runConstructor (r : Ref) (c : Closure) (thisValue : Option Value)
    (newTarget : Value) (args : List Value) : EvalM (Value × Option Value) := do
  let tr ← allocCell { mutable := false, value := thisValue }
  let withThis := (thisName, tr) :: c.env
  let withHome ←
    match c.homeObject with
    | none => pure withThis
    | some h => do
      let hr ← allocCell { mutable := false, value := some (.obj h) }
      pure ((homeName, hr) :: withThis)
  let ntr ← allocCell { mutable := false, value := some newTarget }
  let afr ← allocCell { mutable := false, value := some (.obj r) }
  let env := (activeFunctionName, afr) :: (newTargetName, ntr) :: withHome
  let inner ← instantiateFunction env c args
  let returned ←
    match ← attempt (evalStmts inner c.body none) with
    | .ok _ => pure undefValue
    | .error (.«return» v) => pure v
    | .error e => throwCompletion e
  pure (returned, (← getCell tr).value)
  partial_fixpoint

/-- InitializeInstanceElements (7.3.34): the private methods and accessors
first, then the fields, so a field initializer may call a private method.
The class's own scope and home object come off the closure, so a field
initializer sees the class's private names and may say `super.x`. -/
def initializeInstance (r : Ref) (target : Value) : EvalM Unit := do
  match (← readObj r).callable with
  | some (.closure c) => do
    initPrivateMethods target c.privateMethods
    initFields c.env c.homeObject target c.fields
  | _ => pure ()
  partial_fixpoint

/-- PrivateMethodOrAccessorAdd over `[[PrivateMethods]]`. A `PrivateName`
is a cell and cannot be spelled back, so the message names no `#name`. -/
def initPrivateMethods (target : Value) : List (PrivateName × PrivateElement) → EvalM Unit
  | [] => pure ()
  | (k, e) :: rest => do
    match target with
    | .obj t =>
      match (← readObj t).getPrivate k with
      | some _ => throwJsError .typeError "Cannot initialize private methods twice on the same object"
      | none => modifyObj t (fun o => o.addPrivate k e)
    | _ => pure ()
    initPrivateMethods target rest
  partial_fixpoint

/-- DefineField over a list, in source order, with `this` and the home
object bound once for the whole run. A field is a **definition**: a
public one goes through `Obj.define`, so an inherited setter of the
same name is not called, and a private one is added to the object's
private elements, where a second initialization of one name is a
`TypeError`. -/
def initFields (env : Env) (home : Option Ref) (target : Value)
    (fields : List ClassField) : EvalM Unit := do
  match fields with
  | [] => pure ()
  | _ => do
    let tr ← allocCell { mutable := false, value := some target }
    let withThis := (thisName, tr) :: env
    let inner ←
      match home with
      | none => pure withThis
      | some h => do
        let hr ← allocCell { mutable := false, value := some (.obj h) }
        pure ((homeName, hr) :: withThis)
    -- An initializer is a method body, so its `new.target` is
    -- `undefined` whatever the class was defined inside.
    let ntr ← allocCell { mutable := false, value := some undefValue }
    initFieldList ((newTargetName, ntr) :: inner) target fields
  partial_fixpoint

/-- `initFields`'s loop, once its scope is built. -/
def initFieldList (env : Env) (target : Value) : List ClassField → EvalM Unit
  | [] => pure ()
  | f :: rest => do
    -- NamedEvaluation: a field's initializer takes the field's spelling,
    -- `#x` and all.
    let fieldName := match f.key with
      | .«public» n => n
      | .«private» n => "#" ++ n
    let v ←
      match f.value with
      | some e => evalNamed env fieldName e
      | none => pure undefValue
    match target, f.key with
    | .obj t, .«public» name => modifyObj t (fun o => o.define name (Property.ordinary v))
    | .obj t, .«private» name => do
      let k ← privateName env name
      addPrivateElement t name k (.field v)
    -- The target is always the object being built, so this arm is
    -- unreachable; `Value` is not a subtype.
    | _, _ => pure ()
    initFieldList env target rest
  partial_fixpoint

/-- 15.7.14 step 31: the static fields and blocks in source order. A
block is ClassStaticBlockDefinitionEvaluation — a parameterless method
over the class scope with the constructor as home object — called with
the constructor as `this`, which is what gives it a function body's
`var` scope, a dead zone of its own, and `super.x`. -/
def initStaticElements (env : Env) (F : Ref) : List StaticElement → EvalM Unit
  | [] => pure ()
  | .field f :: rest => do
    initFields env (some F) (.obj F) [f]
    initStaticElements env F rest
  | .block body :: rest => do
    let f ← makeFunction { params := [], body, env, kind := .method, homeObject := some F } ""
    let _ ← callFunction f (.obj F) []
    initStaticElements env F rest
  partial_fixpoint

/-- ClassDefinitionEvaluation (15.7.14), in the specification's order.

The class's own name is an immutable binding in a scope of its own, so
the body can name the class and no outer binding is shadowed for anyone
else; the private names are cells in that same scope. The heritage is
evaluated there, which is why `class A extends A {}` sees its own dead
zone.

`extends` gives two different parents: the *prototype* parent, read off
the superclass's `prototype` property, and the *constructor* parent, the
superclass itself — which is what makes a static method inherited. A
class with no heritage gets `Object.prototype` and no constructor
parent; `extends null` gets neither, so `new` on it can only succeed
through the return-override trick. -/
def evalClass (env : Env) (d : ClassDef) (name : String) : EvalM Value := do
  let classEnv ←
    match d.name with
    | none => pure env
    | some n => do
      let r ← allocCell { mutable := false }
      pure ((n, r) :: env)
  let inner ← bindPrivateNames classEnv d.privateNames
  let heritage : Option Ref × Option Ref × Bool ←
    match d.superClass with
    | none => pure (some objectProtoRef, none, false)
    | some e => do
      let v ← evalExpr inner e
      match v with
      | .prim .null => pure (none, none, true)
      | _ =>
        if ← isConstructor v then
          let ctorParent := match v with
            | .obj r => some r
            | _ => none
          match ← getProp v "prototype" with
          | .obj p => pure (some p, ctorParent, true)
          | .prim .null => pure (none, ctorParent, true)
          | pv =>
            throwJsError .typeError
              s!"Class extends value does not have valid prototype property {formatValue pv}"
        else
          throwJsError .typeError
            s!"Class extends value {formatValue v} is not a constructor or null"
  let (protoParent, ctorParent, derived) := heritage
  let proto ← allocObj { proto := protoParent }
  let (params, body, implicit) :=
    match d.constructor? with
    | some (ps, b) => (ps, b, false)
    | none => (([] : List Param), ([] : List Stmt), true)
  let ctor : Closure :=
    { params, body, env := inner, kind := .classCtor derived implicit,
      homeObject := some proto, fields := d.instanceFields,
      needsArguments := mentionsArguments params body }
  -- The constructor is a function object like any other: `length` —
  -- its parameter list's ExpectedArgumentCount, which an implicit
  -- constructor has none of, the 0 the spec's `constructor(...args)`
  -- also has — and `name`, each with no attribute but configurability,
  -- then `prototype` with none at all (15.7.14 step 15 makes it
  -- non-writable). A class with no heritage gets `Function.prototype` as
  -- its `[[Prototype]]`; one with a heritage gets the superclass, which
  -- is what makes a static method inherited. An anonymous class takes
  -- NamedEvaluation's name.
  let F ← allocObj
    { proto := some (ctorParent.getD functionProtoRef),
      callable := some (.closure ctor),
      properties :=
        [ ("length", Property.attribute (Value.ofNat (expectedArgumentCount params))),
          ("name", Property.attribute (.prim (.str (d.name.getD name)))),
          ("prototype", Property.constant (.obj proto)) ] }
  modifyObj proto (fun o => o.define "constructor" (Property.method (.obj F)))
  -- The instance list exists only once the methods are made, after `F`;
  -- an empty one skips the write, which keeps a closed reduction short.
  match ← defineMethods inner F proto d.elements with
  | [] => pure ()
  | privateMethods =>
    modifyObj F (fun o => { o with callable := some (.closure { ctor with privateMethods }) })
  match d.name with
  | none => pure ()
  | some n =>
    match Env.lookup inner n with
    | some r => initCell r (.obj F)
    | none => pure ()
  initStaticElements inner F d.staticElements
  pure (.obj F)
  partial_fixpoint

/-- GetSuperConstructor (13.3.7.3) with its one refusal folded in: the
active function object's `[[Prototype]]`, and `none` when that is not a
constructor. `class A extends null {}` is the case that matters —
15.7.14 step 10.b gives its constructor `%Function.prototype%` as a
`[[Prototype]]`, which is callable and not constructible, so `super()`
in it refuses exactly as a null parent does. -/
def superConstructor (r : Ref) : EvalM (Option Ref) := do
  match (← readObj r).proto with
  | none => pure none
  | some parent =>
    if ← isConstructor (.obj parent) then pure (some parent) else pure none

/-- PrivateGet (7.3.31). A field answers its value, a method its function,
an accessor its getter's answer with the base as receiver. There is no
prototype walk — a private element is not a property — so a base whose
class did not declare the name is a `TypeError`, and so is a primitive
base. -/
def readPrivate (env : Env) (base : Value) (name : String) : EvalM Value := do
  let k ← privateName env name
  match base with
  | .obj r =>
    match (← readObj r).getPrivate k with
    | some (.field v) => pure v
    | some (.method f) => pure f
    | some (.accessor (some g) _) => callFunction g base []
    | some (.accessor none _) =>
      throwJsError .typeError s!"'#{name}' was defined without a getter"
    | none =>
      throwJsError .typeError
        s!"Cannot read private member #{name} from an object whose class did not declare it"
  | _ =>
    throwJsError .typeError
      s!"Cannot read private member #{name} from an object whose class did not declare it"
  partial_fixpoint

/-- PrivateSet (7.3.32). A field takes the value, a method refuses, an
accessor calls its setter with the base as receiver. A write never
creates an element: only initialization does. -/
def writePrivate (env : Env) (base : Value) (name : String) (v : Value) : EvalM Unit := do
  let k ← privateName env name
  match base with
  | .obj r =>
    match (← readObj r).getPrivate k with
    | some (.field _) => modifyObj r (fun o => o.setPrivate k (.field v))
    | some (.method _) =>
      throwJsError .typeError s!"Private method '#{name}' is not writable"
    | some (.accessor _ (some s)) => do
      let _ ← callFunction s base [v]
      pure ()
    | some (.accessor _ none) =>
      throwJsError .typeError s!"'#{name}' was defined without a setter"
    | none =>
      throwJsError .typeError
        s!"Cannot write private member #{name} to an object whose class did not declare it"
  | _ =>
    throwJsError .typeError
      s!"Cannot write private member #{name} to an object whose class did not declare it"
  partial_fixpoint

/-- The home object, or the `SyntaxError` for `super` where none is bound:
an early error in the specification, which tsc leaves to its checker and
this evaluator reports at the point of use. -/
def superHome (env : Env) : EvalM Value :=
  match Env.lookup env homeName with
  | none => throwJsError .syntaxError "'super' keyword unexpected here"
  | some hr => readCell homeName hr

/-- GetSuperBase (9.1.1.3.5): the home object's prototype, the object a
super reference searches from. -/
def superParent (home : Value) : EvalM (Option Ref) :=
  match home with
  | .obj h => do pure (← readObj h).proto
  | _ => pure none

/-- MakeSuperPropertyReference (13.3.7.2) for `super.name`: the parent
the search runs from and the current `this`, which a getter found there
will see. `this` is read before anything else, so inside a derived
constructor's dead zone the reference is the `ReferenceError`. -/
def superBase (env : Env) : EvalM (Option Ref × Value) := do
  let home ← superHome env
  let receiver ← evalExpr env .this
  pure (← superParent home, receiver)
  partial_fixpoint

/-- The same for `super[key]`, in 13.3.7.1's order: `this`, then the key
expression, then the prototype. So `super[super()]` is the dead zone with
the key unevaluated, and a key that moves the home object's prototype
is seen. The key is answered as a *value*: ToPropertyKey belongs to the
read or write, after the prototype. -/
def superRef (env : Env) (key : Expr) : EvalM (Option Ref × Value × Value) := do
  let home ← superHome env
  let receiver ← evalExpr env .this
  let k ← evalExpr env key
  pure (← superParent home, receiver, k)
  partial_fixpoint

/-- The read itself, once `superBase` has the two halves of the
reference. A home object with no prototype reads through null, which is
`getProp`'s own `TypeError` rather than a message of its own. -/
def superRead (parent : Option Ref) (receiver : Value) (key : Key) : EvalM Value :=
  match parent with
  | some p => getFrom p key receiver
  | none => getProp (.prim .null) key
  partial_fixpoint

/-- PutValue on a Super Reference (6.2.5.6 step 4 with 13.3.7): the
search runs from the home object's prototype, the write lands on the
current `this`. A null parent is the `TypeError` a write through null
already is. -/
def superWrite (parent : Option Ref) (receiver : Value) (key : Key) (v : Value) :
    EvalM Unit := do
  match parent with
  | some p => setFound (← findProperty p key) receiver key v
  | none => setProp (.prim .null) key v
  partial_fixpoint

/-- Evaluate a statement against the running completion value, and
answer the updated one. The environment is not answered:
`instantiateBlock` fixed it before the list started running.

Threading is UpdateEmpty, done once instead of at every statement list.
The spec fills an abrupt completion's empty `[[Value]]` from each list it
crosses on the way out; starting a nested list at the *enclosing* running
value computes exactly the same first-non-empty value, without catching
the completion at every list to patch it. So a statement that completes
empty answers `acc` unchanged, and a `break` throws the value it can see.
`if`, `while`, `try`, and `catch` bodies start from `undefined` rather
than from the enclosing value — `eval("1; if (true) {}")` is `undefined`
— while a bare block, a function body, and the script itself do not. -/
def evalStmt (env : Env) : Stmt → Option Value → EvalM (Option Value)
  | .exprStmt value, _ => do
    let v ← evalExpr env value
    pure (some v)
  | .varDecl kind declarators, acc => do
    evalDeclarators env kind declarators
    pure acc
  | .funcDecl _ _ _, acc =>
    -- Instantiation already built and bound it; the statement itself
    -- completes empty, so `1; function f() {}` still answers 1.
    pure acc
  | .returnStmt argument, _ => do
    let v ← match argument with
      | some e => evalExpr env e
      | none => pure undefValue
    throwCompletion (.«return» v)
  | .ifStmt test consequent alternate, _ => do
    let t ← evalExpr env test
    if toBooleanPrim t then
      evalStmt env consequent (some undefValue)
    else
      match alternate with
      | some s => evalStmt env s (some undefValue)
      | none => pure (some undefValue)
  | .whileStmt test body, _ =>
    -- An unlabelled loop reached directly: no label names it, so only an
    -- unlabelled `continue` is its own.
    evalLoop env [] test body
  | .doWhileStmt body test, _ => evalDoLoop env [] body test
  | .forStmt init test update body, _ => evalForLoop env [] init test update body
  | .forInStmt left right body, _ => evalForInLoop env [] left right body
  | .forOfStmt left right body, _ => evalForOfLoop env [] left right body
  | .switchStmt discriminant cases, _ => evalSwitch env discriminant cases
  | .empty, acc =>
    -- The empty statement completes empty, so the running value stands:
    -- `1; ;` is 1, where `1; undefined;` would be undefined.
    pure acc
  | .block body, acc => evalBlock env body acc
  | .throwStmt argument, _ => do
    let v ← evalExpr env argument
    throwCompletion (.throw v)
  | .tryStmt block handler finalizer, _ => do
    -- The three parts of TryStatement's semantics, in order. The block's
    -- completion is reified rather than propagated, so the finalizer runs
    -- whatever it was; a `catch` replaces it only for a *throw*, which is
    -- why a `return` crossing a `try` is not caught here; and the
    -- finalizer's own abrupt completion escapes this `do` block, which is
    -- exactly the override the spec gives it — `try { return 1; }
    -- finally { return 2; }` is 2.
    let tried ← attempt (evalBlock env block (some undefValue))
    let caught ← match tried, handler with
      | .error (.throw e), some h => attempt (evalCatch env h e)
      | r, _ => pure r
    match finalizer with
    | none => pure ()
    | some fin => do
      let _ ← evalBlock env fin none
      pure ()
    liftCompletion caught
  | .labeled l body, acc =>
    -- A label reached from a statement list starts a fresh label set:
    -- only `a: b: while (…)` puts two in one set, and `evalLabeled` is
    -- what collects them.
    evalLabeled env [] (.labeled l body) acc
  | .breakStmt label, acc => throwCompletion (.«break» label acc)
  | .continueStmt label, acc => throwCompletion (.«continue» label acc)
  | .classDecl name cls, acc => do
    -- The cell instantiation allocated ends its dead zone here; the
    -- statement itself completes empty, as a function declaration does.
    let v ← evalClass env cls name
    match Env.lookup env name with
    | some r => initCell r v
    | none => pure ()
    pure acc
  partial_fixpoint

/-- A statement list with its own scope: instantiated, then run from the
running value it was reached with. -/
def evalBlock (env : Env) (body : List Stmt) (acc : Option Value) :
    EvalM (Option Value) := do
  let inner ← instantiateBlock env body
  evalStmts inner body acc
  partial_fixpoint

/-- CatchClauseEvaluation: the handler's block, run with the thrown value
bound. The binding is mutable — `catch (e) { e = 2; }` is legal — and
lives in a scope holding nothing but itself, so a same-named binding
outside is shadowed for the clause and untouched after it. A clause
without a parameter binds nothing, and a binding pattern binds each of
its leaves in that same scope. -/
def evalCatch (env : Env) (h : CatchClause) (e : Value) : EvalM (Option Value) := do
  let inner ← match h.param with
    | none => pure env
    | some p => do
      let inner ← allocNames env true p.boundNames
      bindPattern inner .init p e
      pure inner
  evalBlock inner h.body (some undefValue)
  partial_fixpoint

/-- InstanceofOperator (13.10.2). `GetMethod(target, @@hasInstance)`
comes first, and only a non-object right operand with no handler at all
is the `not callable` refusal. The intrinsic handler is short-circuited
**by identity**: calling `%Function.prototype[@@hasInstance]%` would run
OrdinaryHasInstance and nothing else, so a proof about an ordinary
`instanceof` pays one `getProp` and no call. -/
def instanceOf (v target : Value) : EvalM Bool := do
  match target with
  | .obj _ => do
    match ← getProp target WellKnownSymbol.hasInstance.key with
    | .obj h =>
      if h == functionHasInstanceRef then ordinaryHasInstance target v
      else if ← isCallable (.obj h) then
        pure (toBooleanPrim (← callFunction (.obj h) target [v]))
      else throwJsError .typeError "Right-hand side of 'instanceof' is not callable"
    | .prim .undef =>
      if ← isCallable target then ordinaryHasInstance target v
      else throwJsError .typeError "Right-hand side of 'instanceof' is not callable"
    | .prim .null =>
      if ← isCallable target then ordinaryHasInstance target v
      else throwJsError .typeError "Right-hand side of 'instanceof' is not callable"
    | _ => throwJsError .typeError "Right-hand side of 'instanceof' is not callable"
  | _ => throwJsError .typeError "Right-hand side of 'instanceof' is not callable"
  partial_fixpoint

/-- OrdinaryHasInstance (7.3.22): a non-callable right operand is
`false` rather than a throw — the refusal belongs to `instanceOf`'s own
step 4 — a bound function defers to its target, the `prototype` property
must be an object, and the question is then whether that object is on the
left operand's prototype chain. A primitive left operand is not an
instance of anything. -/
def ordinaryHasInstance (target v : Value) : EvalM Bool := do
  match target with
  | .obj r =>
    match (← readObj r).callable with
    | none => pure false
    | some (.bound b) => instanceOfBound v b
    | some _ =>
      match v with
      | .obj o =>
        match ← getProp target "prototype" with
        | .obj p => protoChainHas o p
        | _ =>
          throwJsError .typeError "Function has non-object prototype in instanceof check"
      | _ => pure false
  | _ => pure false
  partial_fixpoint

/-- OrdinaryHasInstance step 2: a bound right operand defers to its
target. Split out for the reason `callBound` is — the target is a heap
link — so `instanceOf` itself stays simp-able. -/
def instanceOfBound (v : Value) (b : BoundFunction) : EvalM Bool :=
  instanceOf v (.obj b.target)
  partial_fixpoint

/-- LabelledEvaluation: a statement reached through a set of labels. A
`labeled` adds its own and recurses, so `a: b: while (…)` hands the loop
both; a loop consumes the set, because a labelled `continue` targeting it
must be *its* continue rather than an escape; anything else ignores it
and is an ordinary statement. A labelled `break` is caught by the label
it names and by nothing else, which is why this is the only catch of one
and why an unnamed label set is not a scope. -/
def evalLabeled (env : Env) (labels : List String) :
    Stmt → Option Value → EvalM (Option Value)
  | .labeled l body, acc => do
    match ← attempt (evalLabeled env (l :: labels) body acc) with
    | .ok v => pure v
    | .error (.«break» (some l') v) =>
      if l' == l then pure v else throwCompletion (.«break» (some l') v)
    | .error c => throwCompletion c
  | .whileStmt test body, _ => evalLoop env labels test body
  | .doWhileStmt body test, _ => evalDoLoop env labels body test
  | .forStmt init test update body, _ => evalForLoop env labels init test update body
  | .forInStmt left right body, _ => evalForInLoop env labels left right body
  | .forOfStmt left right body, _ => evalForOfLoop env labels left right body
  | s, acc => evalStmt env s acc
  partial_fixpoint

/-- A loop as a BreakableStatement: an unlabelled `break` is its own and
ends it with the running value, a labelled one is somebody else's. The
loop's running value starts at `undefined`, not at empty, so a loop whose
body never runs still completes with a value. -/
def evalLoop (env : Env) (labels : List String) (test : Expr) (body : Stmt) :
    EvalM (Option Value) := do
  match ← attempt (evalWhile env labels test body (some undefValue)) with
  | .ok v => pure v
  | .error (.«break» none v) => pure v
  | .error c => throwCompletion c
  partial_fixpoint

/-- Initialize a declaration's cells left to right, each initializer
seeing the ones before it. The cells already exist — instantiation
allocated them — so this ends their temporal dead zone rather than
binding anything new. A `let` or `const` declarator without an
initializer binds `undefined`, which is what makes `let x;` different
from a name in its dead zone; a `var` without one does nothing at all,
because `hoistVars` already put `undefined` in the cell and 14.3.2.1
says `var x;` performs no operation. -/
def evalDeclarators (env : Env) (kind : DeclKind) : List Declarator → EvalM Unit
  | [] => pure ()
  | d :: rest => do
    match kind, d.init with
    | .«var», none => pure ()
    | _, init =>
      -- NamedEvaluation: `const f = () => 1;` names the arrow `f`. A
      -- pattern declarator names nothing, having no single name.
      let v ← match init with
        | some e =>
          match d.target with
          | .target (.ident n) => evalNamed env n e
          | _ => evalExpr env e
        | none => pure undefValue
      match kind with
      | .«var» => bindPattern env .«var» d.target v
      | _ => bindPattern env .init d.target v
    evalDeclarators env kind rest
  partial_fixpoint

/-- Run a statement list, threading the running completion value. -/
def evalStmts (env : Env) : List Stmt → Option Value → EvalM (Option Value)
  | [], acc => pure acc
  | s :: rest, acc => do
    let v ← evalStmt env s acc
    evalStmts env rest v
  partial_fixpoint

/-- Run a `while`'s iterations. The loop is the one definition whose
unfolding is a proof step: `rw [evalWhile]` exposes exactly one
iteration, and a postcondition is proved by doing that until the test
fails. A `continue` this loop answers for resumes with the value the body
had reached; any other completion, `break` included, leaves — `evalLoop`
is where an unlabelled `break` stops. -/
def evalWhile (env : Env) (labels : List String) (test : Expr) (body : Stmt)
    (acc : Option Value) : EvalM (Option Value) := do
  let t ← evalExpr env test
  if toBooleanPrim t then
    match ← attempt (evalStmt env body acc) with
    | .ok v => evalWhile env labels test body v
    | .error (.«continue» l v) =>
      if loopContinues labels l then evalWhile env labels test body v
      else throwCompletion (.«continue» l v)
    | .error c => throwCompletion c
  else
    pure acc
  partial_fixpoint

/-- A `do`/`while` as a BreakableStatement — `evalLoop`'s twin. It is a
pair of definitions of its own rather than a flag on the `while` pair
because a body-first iteration is a different equation, and a proof that
unfolds one iteration should do it with one `rw`. -/
def evalDoLoop (env : Env) (labels : List String) (body : Stmt) (test : Expr) :
    EvalM (Option Value) := do
  match ← attempt (evalDoWhile env labels body test (some undefValue)) with
  | .ok v => pure v
  | .error (.«break» none v) => pure v
  | .error c => throwCompletion c
  partial_fixpoint

/-- Run a `do`/`while`'s iterations (14.7.2.2) — `evalWhile`'s twin, with
the body ahead of the test, which is the whole of the difference: the
body runs once whatever the test says. A `continue` this loop answers for
reaches the *test* with the value the body had, rather than leaving; any
other completion, `break` included, leaves, and `evalDoLoop` is where an
unlabelled `break` stops. Never in a simp set: like `evalWhile` it
recurses until a heap value says stop, so it is unfolded one step at a
time with `rw`. -/
def evalDoWhile (env : Env) (labels : List String) (body : Stmt) (test : Expr)
    (acc : Option Value) : EvalM (Option Value) := do
  let v ← match ← attempt (evalStmt env body acc) with
    | .ok v => pure v
    | .error (.«continue» l v) =>
      if loopContinues labels l then pure v else throwCompletion (.«continue» l v)
    | .error c => throwCompletion c
  let t ← evalExpr env test
  if toBooleanPrim t then evalDoWhile env labels body test v else pure v
  partial_fixpoint

/-- ForLoopEvaluation (14.7.4.2) and its two declaration forms. The head
runs first: a `let` or `const` head gets a scope of its own, so its
bindings are the loop's and not the enclosing block's and a self-
referring initializer sees its own dead zone; a `var` head writes cells
`hoistVars` already made; an expression head is evaluated for effect.
Only a `let` head is copied per iteration (14.7.4.3 step 2 is the first
copy, before the first test), because `const` cannot be updated and a
`var` is not the loop's binding at all. The whole thing is a
BreakableStatement, so an unlabelled `break` ends it with the running
value. -/
def evalForLoop (env : Env) (labels : List String) (init : Option ForInit)
    (test update : Option Expr) (body : Stmt) : EvalM (Option Value) := do
  let (loopEnv, perIter) ← match init with
    | none => pure (env, ([] : List String))
    | some (.expr e) => do
      let _ ← evalExpr env e
      pure (env, [])
    | some (.decl .«var» declarators) => do
      evalDeclarators env .«var» declarators
      pure (env, [])
    | some (.decl kind declarators) => do
      let inner ← hoistDeclarators env kind.isMutable declarators
      evalDeclarators inner kind declarators
      pure (inner, if kind == .«let» then declarators.flatMap (·.target.boundNames) else [])
  let firstEnv ← copyBindings loopEnv perIter
  match ← attempt (evalFor firstEnv labels test update body perIter (some undefValue)) with
  | .ok v => pure v
  | .error (.«break» none v) => pure v
  | .error c => throwCompletion c
  partial_fixpoint

/-- ForBodyEvaluation (14.7.4.3) — `evalWhile`'s twin, and the second
definition whose equation is `rw`'s and never a simp set's. An absent
test is one that is always true, which is what makes `for (;;)` a loop
with no exit but a `break`.

The order of steps 3.b–3.f is the whole point: the body runs, *then* the
per-iteration bindings are copied, *then* the update runs in the copies.
So a closure the body made keeps this iteration's cell at the value the
body left, and the update writes the next iteration's cell. A `continue`
this loop answers for reaches the copy and the update like a normal
completion; any other completion, `break` included, leaves. -/
def evalFor (env : Env) (labels : List String) (test update : Option Expr)
    (body : Stmt) (perIter : List String) (acc : Option Value) : EvalM (Option Value) := do
  let running ← match test with
    | none => pure true
    | some t => pure (toBooleanPrim (← evalExpr env t))
  if running then
    let v ← match ← attempt (evalStmt env body acc) with
      | .ok v => pure v
      | .error (.«continue» l v) =>
        if loopContinues labels l then pure v else throwCompletion (.«continue» l v)
      | .error c => throwCompletion c
    let env' ← copyBindings env perIter
    match update with
      | none => pure ()
      | some u => do
        let _ ← evalExpr env' u
        pure ()
    evalFor env' labels test update body perIter v
  else
    pure acc
  partial_fixpoint

/-- ForIn/OfHeadEvaluation (14.7.5.6) and the BreakableStatement around
it. A `let` or `const` head evaluates the right operand in a scope
holding one *uninitialized* cell for the name, so `for (let x in x)` is
the temporal dead zone's `ReferenceError`; every other head evaluates it
in the enclosing scope. A nullish right operand runs the body not at all
and completes `undefined`. -/
def evalForInLoop (env : Env) (labels : List String) (left : ForInLeft) (right : Expr)
    (body : Stmt) : EvalM (Option Value) := do
  let headEnv ←
    match left with
    | .decl .«var» _ => pure env
    | .decl kind p => allocNames env kind.isMutable p.boundNames
    | .target _ => pure env
    | .pattern _ => pure env
  let obj ← evalExpr headEnv right
  match obj with
  | .prim .undef => pure (some undefValue)
  | .prim .null => pure (some undefValue)
  | _ => do
    let r ← toObjectValue obj
    match ← attempt
      (evalForIn env labels left body r (← readObj r).stringKeys [] (some undefValue)) with
    | .ok v => pure v
    | .error (.«break» none v) => pure v
    | .error c => throwCompletion c
  partial_fixpoint

/-- EnumerateObjectProperties' informative algorithm (14.7.5.9) over one
object's snapshotted keys. A key is visited only if it is **still** an
own property when its turn comes and that property is enumerable — a key
the body deleted is skipped, and one the body added is not visited at
all, the list having been taken when the object was reached. A key whose
property is merely non-enumerable still shadows the prototypes', which is
why it joins `visited` either way and a deleted one does not.

This recurses on the key list, which is data; the step to the next object
is `forInNext`'s, and that is the only part a proof unfolds with `rw`. -/
def evalForIn (env : Env) (labels : List String) (left : ForInLeft) (body : Stmt)
    (r : Ref) (keys visited : List String) (acc : Option Value) : EvalM (Option Value) := do
  match keys with
  | [] => forInNext env labels left body r visited acc
  | k :: rest =>
    match (← readObj r).ownProperty k with
    | none => evalForIn env labels left body r rest visited acc
    | some p =>
      if p.enumerable then do
        let inner ← bindForIn env left (.prim (.str k))
        let v ←
          match ← attempt (evalStmt inner body acc) with
          | .ok v => pure v
          | .error (.«continue» l v) =>
            if loopContinues labels l then pure v else throwCompletion (.«continue» l v)
          | .error c => throwCompletion c
        evalForIn env labels left body r rest (k :: visited) v
      else evalForIn env labels left body r rest (k :: visited) acc
  partial_fixpoint

/-- The step to the next object on the prototype chain, with every key
already seen struck from its own. It is the one part of `for`-`in` that
recurses on the heap, so it is the one unfolded with `rw`. -/
def forInNext (env : Env) (labels : List String) (left : ForInLeft) (body : Stmt)
    (r : Ref) (visited : List String) (acc : Option Value) : EvalM (Option Value) := do
  match (← readObj r).proto with
  | none => pure acc
  | some p =>
    evalForIn env labels left body p
      ((← readObj p).stringKeys.filter (fun k => !visited.contains k)) visited acc
  partial_fixpoint

/-- ForIn/OfHeadEvaluation (14.7.5.6) with `iterate`, and the
BreakableStatement around it. The head scope is the `for`-`in`'s: a `let`
or `const` head evaluates the right operand with one *uninitialized* cell
per bound name, so `for (let x of x)` is the dead zone's
`ReferenceError`. There is no `attempt` here — `evalForOf` answers its
own `break`, because it has an iterator to close first. -/
def evalForOfLoop (env : Env) (labels : List String) (left : ForInLeft) (right : Expr)
    (body : Stmt) : EvalM (Option Value) := do
  let headEnv ←
    match left with
    | .decl .«var» _ => pure env
    | .decl kind p => allocNames env kind.isMutable p.boundNames
    | .target _ => pure env
    | .pattern _ => pure env
  let rhs ← evalExpr headEnv right
  let ir ← getIterator rhs
  evalForOf env labels left body ir (some undefValue)
  partial_fixpoint

/-- ForIn/OfBodyEvaluation (14.7.5.7) steps 6.a–6.l for `iterate`. The
binding is *inside* the `attempt` because step 6.h closes the iterator
when the binding itself fails. Exhaustion is the only exit that does not
close, and a throw from the step never reaches here — `iteratorStep`
throws for the iterator, which closes nothing.

This recurses until the iterator says stop, so it is `rw`'s and never a
simp set's. -/
def evalForOf (env : Env) (labels : List String) (left : ForInLeft) (body : Stmt)
    (ir : IteratorRecord) (acc : Option Value) : EvalM (Option Value) := do
  match ← iteratorStep ir with
  | none => pure acc
  | some v =>
    match ← attempt (do
      let inner ← bindForIn env left v
      evalStmt inner body acc) with
    | .ok v' => evalForOf env labels left body ir v'
    | .error (.«continue» l v') =>
      if loopContinues labels l then evalForOf env labels left body ir v'
      else do
        iteratorClose ir (some (.«continue» l v'))
        throwCompletion (.«continue» l v')
    | .error (.«break» none v') => do
      iteratorClose ir none
      pure v'
    | .error c => do
      iteratorClose ir (some c)
      throwCompletion c
  partial_fixpoint

/-- Bind one key or value to the head of a `for`-`in` or a `for`-`of`. A
`var`, an assignment target, and an assignment pattern write the bindings
that are already there and answer the same scope; a `let` or a `const`
gets **fresh cells per iteration**, which is
CreatePerIterationEnvironment's effect and what makes two closures the
body builds see two bindings. -/
def bindForIn (env : Env) (left : ForInLeft) (v : Value) : EvalM Env := do
  match left with
  | .decl .«var» p => do
    bindPattern env .«var» p v
    pure env
  | .decl kind p => do
    let inner ← allocNames env kind.isMutable p.boundNames
    bindPattern inner .init p v
    pure inner
  | .pattern p => do
    bindPattern env .assign p v
    pure env
  | .target (.ident name) => do
    putIdent env name v
    pure env
  | .target (.member object name) => do
    let base ← evalExpr env object
    setProp base name v
    pure env
  | .target (.index object key) => do
    let base ← evalExpr env object
    let k ← evalExpr env key
    setProp base (← toPropertyKey k) v
    pure env
  | .target (.privateMember object name) => do
    let base ← evalExpr env object
    writePrivate env base name v
    pure env
  | .target (.superMember name) => do
    let (parent, receiver) ← superBase env
    superWrite parent receiver name v
    pure env
  | .target (.superIndex key) => do
    let (parent, receiver, k) ← superRef env key
    superWrite parent receiver (← toPropertyKey k) v
    pure env
  partial_fixpoint

/-- CaseBlockEvaluation's frame (14.12.4). The discriminant is evaluated
first, then the whole case block is instantiated as *one* scope — before
any clause's test runs, which is why a `let` in a later clause is in its
dead zone for an earlier one. A `switch` is a BreakableStatement, so an
unlabelled `break` ends it with the running value while a `continue`
passes through to the loop around it. -/
def evalSwitch (env : Env) (discriminant : Expr) (cases : List SwitchCase) :
    EvalM (Option Value) := do
  let v ← evalExpr env discriminant
  let inner ← instantiateBlock env (cases.flatMap (·.body))
  match ← attempt (evalCases inner v cases) with
  | .ok r => pure r
  | .error (.«break» none r) => pure r
  | .error c => throwCompletion c
  partial_fixpoint

/-- CaseBlockEvaluation (14.12.2): the clause the discriminant selects
and every clause after it, or — when nothing matched — `default` and
every clause after *it*. The running value starts at `undefined`, so a
`switch` that selects nothing still completes with one. -/
def evalCases (env : Env) (v : Value) (cases : List SwitchCase) : EvalM (Option Value) := do
  match ← selectCase env v cases with
  | some selected => runCases env selected (some undefValue)
  | none => runCases env (dropUntilDefault cases) (some undefValue)
  partial_fixpoint

/-- The clauses from the first one whose test is strictly equal to the
discriminant, or `none` when none is. The tests run in source order and
`default` is skipped, which is exactly 14.12.2's A-clauses-then-B-clauses
order, since every A clause precedes every B clause in the source. A test
that throws ends the `switch`, and the tests after it never run. -/
def selectCase (env : Env) (v : Value) : List SwitchCase → EvalM (Option (List SwitchCase))
  | [] => pure none
  | c :: rest =>
    match c.test with
    | none => selectCase env v rest
    | some t => do
      let tv ← evalExpr env t
      if strictEqValue v tv then pure (some (c :: rest)) else selectCase env v rest
  partial_fixpoint

/-- Run a run of clauses in order, threading the running completion
value. Fall-through is the list running out rather than a jump: a `break`
in one of the bodies is what stops it, and `evalSwitch` catches that. -/
def runCases (env : Env) : List SwitchCase → Option Value → EvalM (Option Value)
  | [], acc => pure acc
  | c :: rest, acc => do
    let v ← evalStmts env c.body acc
    runCases env rest v
  partial_fixpoint

/-- ToIntegerWithTruncation: ToNumber, so a user `valueOf` runs, then the
truncation, refusing a NaN and both infinities. -/
def toIntegerWithTruncation (v : Value) : EvalM Int := do
  let x ← toNumberValue v
  match truncatedInteger? x with
  | some n => pure n
  | none => throwJsError .rangeError s!"{Number.toDecimalString x} is not a finite number"
  partial_fixpoint

/-- ToIntegerIfIntegral: ToNumber, then refusing whatever is not an
integral Number. -/
def toIntegerIfIntegral (v : Value) : EvalM Int := do
  let x ← toNumberValue v
  match integralInteger? x with
  | some n => pure n
  | none => throwJsError .rangeError s!"{Number.toDecimalString x} is not an integer"
  partial_fixpoint

/-- GetOption at type ~string~, without its list of allowed values: `none`
for `undefined`, and ToString of anything else. Each caller checks the
string against what it accepts. -/
def temporalStringOption (options : Value) (key : String) : EvalM (Option String) := do
  match ← getProp options key with
  | .prim .undef => pure none
  | v => do pure (some (← toStringValue v).toStringLossy)
  partial_fixpoint

/-- GetTemporalOverflowOption. -/
def temporalOverflowOption (options : Value) : EvalM Temporal.Overflow := do
  match ← temporalStringOption options "overflow" with
  | none => pure .constrain
  | some name =>
    if name == "constrain" then pure .constrain
    else if name == "reject" then pure .reject
    else throwJsError .rangeError "Invalid value for option overflow"
  partial_fixpoint

/-- GetRoundingModeOption. -/
def temporalRoundingModeOption (options : Value) (fallback : Temporal.RoundingMode) :
    EvalM Temporal.RoundingMode := do
  match ← temporalStringOption options "roundingMode" with
  | none => pure fallback
  | some name =>
    match Temporal.RoundingMode.ofName? name with
    | some mode => pure mode
    | none => throwJsError .rangeError "Invalid value for option roundingMode"
  partial_fixpoint

/-- GetRoundingIncrementOption: 1 when absent, and otherwise truncated and
held to `[1, 10^9]`. -/
def temporalRoundingIncrementOption (options : Value) : EvalM Int := do
  match ← getProp options "roundingIncrement" with
  | .prim .undef => pure 1
  | v => do
    let n ← toIntegerWithTruncation v
    if n < 1 || n > 1000000000 then
      throwJsError .rangeError "Invalid value for option roundingIncrement"
    else pure n
  partial_fixpoint

/-- GetTemporalUnitValuedOption. `required` is the ~required~ default,
whose absence is the `RangeError`. -/
def temporalUnitOption (options : Value) (key : String) (required : Bool) :
    EvalM UnitChoice := do
  match ← temporalStringOption options key with
  | none =>
    if required then throwJsError .rangeError s!"{key} is required" else pure .unset
  | some name =>
    match UnitChoice.ofName? name with
    | some choice => pure choice
    | none => throwJsError .rangeError s!"Invalid value for option {key}"
  partial_fixpoint

/-- GetTemporalFractionalSecondDigitsOption: `none` is ~auto~. A Number is
floored, not truncated, and anything that is not a Number must spell
`"auto"`. -/
def temporalFractionalSecondDigitsOption (options : Value) : EvalM (Option Nat) := do
  let refuse : EvalM (Option Nat) :=
    throwJsError .rangeError "Invalid value for option fractionalSecondDigits"
  match ← getProp options "fractionalSecondDigits" with
  | .prim .undef => pure none
  | .prim (.num x) =>
    match flooredInteger? x with
    | some n => if 0 ≤ n && n ≤ 9 then pure (some n.toNat) else refuse
    | none => refuse
  | v => do
    if (← toStringValue v).toStringLossy == "auto" then pure none else refuse
  partial_fixpoint

/-- The options `round` and `total` take: a string stands for an object
with that one property, `undefined` is the `TypeError`, and anything else
goes through GetOptionsObject. -/
def temporalRoundToOptions (key : String) (v : Value) : EvalM Value :=
  match v with
  | .prim .undef => throwJsError .typeError s!"{key} is required"
  | .prim (.str _) => do
    let r ← allocObj { proto := none }
    createDataPropertyOrThrow r key v
    pure (.obj r)
  | _ => temporalOptionsObject v
  partial_fixpoint

/-- GetDifferenceSettings: its four reads, in alphabetical order, then
`differenceSettings`' validation. -/
def temporalDifferenceSettings (since : Bool) (options : Value) (group : UnitGroup)
    (disallowed : List Temporal.TimeUnit)
    (fallbackSmallestUnit smallestLargestDefaultUnit : Temporal.TimeUnit) :
    EvalM DifferenceSettings := do
  let largestUnit ← temporalUnitOption options "largestUnit" false
  let increment ← temporalRoundingIncrementOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  match differenceSettings since largestUnit increment mode smallestUnit group disallowed
      fallbackSmallestUnit smallestLargestDefaultUnit with
  | some settings => pure settings
  | none => throwJsError .rangeError "Invalid rounding options"
  partial_fixpoint

/-- Read each named property in order and convert the ones that are
there: ToTemporalTimeRecord's and ToTemporalPartialDurationRecord's
walk. The conversion follows each read, so a user getter and a user
`valueOf` interleave as the specification has them. An empty answer is
the caller's `TypeError`. -/
def temporalReadFields (integral : Bool) (obj : Value) :
    List (String × Temporal.TimeUnit) → EvalM (List (Temporal.TimeUnit × Int))
  | [] => pure []
  | (name, unit) :: rest => do
    match ← getProp obj name with
    | .prim .undef => temporalReadFields integral obj rest
    | v => do
      let n ← if integral then toIntegerIfIntegral v else toIntegerWithTruncation v
      pure ((unit, n) :: (← temporalReadFields integral obj rest))
  partial_fixpoint

/-- A constructor's arguments as integers, `undefined` being 0. -/
def temporalCtorArgs (integral : Bool) : List Value → EvalM (List Int)
  | [] => pure []
  | .prim .undef :: rest => do pure (0 :: (← temporalCtorArgs integral rest))
  | v :: rest => do
    let n ← if integral then toIntegerIfIntegral v else toIntegerWithTruncation v
    pure (n :: (← temporalCtorArgs integral rest))
  partial_fixpoint

/-- IsPartialTemporalObject, refusing where it answers `false`: an object
that is no `Temporal` date or time and has neither a `calendar` nor a
`timeZone`. -/
def requirePartialTemporalObject (v : Value) : EvalM Unit := do
  let refuse : EvalM Unit := throwJsError .typeError
    s!"{formatValue v} is not a partial Temporal object"
  match v with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.duration _) | .temporal (.instant _) => pure ()
    | .temporal _ => refuse
    | _ => pure ()
    match ← getProp v "calendar" with
    | .prim .undef => pure ()
    | _ => refuse
    match ← getProp v "timeZone" with
    | .prim .undef => pure ()
    | _ => refuse
  | _ => refuse
  partial_fixpoint

/-- ToTemporalDuration, as the record: a `Temporal.Duration` is its own
fields, a string is parsed, and any other object is read as a property
bag that must name at least one field. -/
def toTemporalDuration (item : Value) : EvalM Temporal.Duration := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.duration d) => pure d
    | _ => do
      let fields ← temporalReadFields true item durationFieldNames
      if fields.isEmpty then
        throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.Duration"
      else
        match (durationWithAll {} fields).mk? with
        | some d => pure d
        | none => throwJsError .rangeError "Invalid duration"
  | .prim (.str s) =>
    match (Temporal.parseDuration s.toStringLossy.toList).bind Temporal.Duration.mk? with
    | some d => pure d
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.Duration"
  partial_fixpoint

/-- ToTemporalTime, as the record. The options are read *after* the item
is understood — after a property bag's fields, after a string's parse —
and not at all when the item is the wrong type. -/
def toTemporalTime (item : Value) (options : Value) : EvalM Temporal.IsoTime := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainTime t) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure t
    | .temporal (.plainDateTime dt) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure dt.time
    | .temporal (.zonedDateTime ns timeZone) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure (timeZone.isoDateTimeFor ns).time
    | _ => do
      let fields ← temporalReadFields false item timeFieldNames
      if fields.isEmpty then
        throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainTime"
      else
        let overflow ← temporalOverflowOption (← temporalOptionsObject options)
        match Temporal.regulateTime (timeWithAll {} fields) overflow with
        | some t => pure t
        | none => throwJsError .rangeError "Invalid time"
  | .prim (.str s) =>
    match (Temporal.parseIsoDateTime s.toStringLossy.toList [.time]).bind (·.time) with
    | some t => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure t
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainTime"
  partial_fixpoint

/-- DifferenceTemporalPlainTime. -/
def plainTimeDifference (since : Bool) (t : Temporal.IsoTime) (args : List Value) :
    EvalM Value := do
  let other ← toTemporalTime (argAt args 0) undefValue
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .time [] .nanosecond .hour
  let time := (Temporal.roundTimeDuration (Temporal.differenceTime t other)
    settings.roundingIncrement settings.smallestUnit settings.roundingMode).getD 0
  let internal : Temporal.InternalDuration := { time }
  createDurationChecked
    ((internal.toDuration settings.largestUnit).map fun d => if since then d.negated else d)
  partial_fixpoint

/-- `Temporal.PlainTime.prototype.round`. -/
def plainTimeRound (t : Temporal.IsoTime) (arg : Value) : EvalM Value := do
  let roundTo ← temporalRoundToOptions "smallestUnit" arg
  let increment ← temporalRoundingIncrementOption roundTo
  let mode ← temporalRoundingModeOption roundTo .halfExpand
  let smallestUnit ← temporalUnitOption roundTo "smallestUnit" true
  let refuse : EvalM Value := throwJsError .rangeError "Invalid rounding options"
  match smallestUnit with
  | .unit unit =>
    match unit.maximumRoundingIncrement with
    | some maximum =>
      if unit.isDate || !validRoundingIncrement increment maximum false then refuse
      else createPlainTime (Temporal.roundTime t increment unit mode).2
    | none => refuse
  | _ => refuse
  partial_fixpoint

/-- `Temporal.PlainTime.prototype.toString`. -/
def plainTimeToString (t : Temporal.IsoTime) (arg : Value) : EvalM Value := do
  let options ← temporalOptionsObject arg
  let digits ← temporalFractionalSecondDigitsOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  if !smallestUnit.validIn .time || smallestUnit == .unit .hour then
    throwJsError .rangeError "Invalid value for option smallestUnit"
  else
    let p := secondsPrecision smallestUnit digits
    pure (temporalString ((Temporal.roundTime t p.increment p.unit mode).2.format p.precision))
  partial_fixpoint

/-- `Temporal.PlainTime`'s members. The constructor's arm is the call
without `new`; `constructTemporal` is the one with. -/
def callPlainTimeNative (f : PlainTimeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.PlainTime requires 'new'"
  | .«from» => do createPlainTime (← toTemporalTime (argAt args 0) (argAt args 1))
  | .compare => do
    let one ← toTemporalTime (argAt args 0) undefValue
    let two ← toTemporalTime (argAt args 1) undefValue
    pure (Value.ofInt (one.compare two))
  | .getHour => do pure (Value.ofInt (← thisPlainTime "hour" thisArg).hour)
  | .getMinute => do pure (Value.ofInt (← thisPlainTime "minute" thisArg).minute)
  | .getSecond => do pure (Value.ofInt (← thisPlainTime "second" thisArg).second)
  | .getMillisecond => do
    pure (Value.ofInt (← thisPlainTime "millisecond" thisArg).millisecond)
  | .getMicrosecond => do
    pure (Value.ofInt (← thisPlainTime "microsecond" thisArg).microsecond)
  | .getNanosecond => do
    pure (Value.ofInt (← thisPlainTime "nanosecond" thisArg).nanosecond)
  | .add => do
    let t ← thisPlainTime "add" thisArg
    let d ← toTemporalDuration (argAt args 0)
    createPlainTime (Temporal.addTime t d.toInternal.time).2
  | .subtract => do
    let t ← thisPlainTime "subtract" thisArg
    let d ← toTemporalDuration (argAt args 0)
    createPlainTime (Temporal.addTime t d.negated.toInternal.time).2
  | .«with» => do
    let t ← thisPlainTime "with" thisArg
    let like := argAt args 0
    requirePartialTemporalObject like
    let fields ← temporalReadFields false like timeFieldNames
    if fields.isEmpty then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.PlainTime"
    else
      let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
      match Temporal.regulateTime (timeWithAll t fields) overflow with
      | some result => createPlainTime result
      | none => throwJsError .rangeError "Invalid time"
  | .until => do plainTimeDifference false (← thisPlainTime "until" thisArg) args
  | .since => do plainTimeDifference true (← thisPlainTime "since" thisArg) args
  | .«round» => do plainTimeRound (← thisPlainTime "round" thisArg) (argAt args 0)
  | .equals => do
    let t ← thisPlainTime "equals" thisArg
    let other ← toTemporalTime (argAt args 0) undefValue
    pure (.prim (.bool (t.compare other == 0)))
  | .«toString» => do plainTimeToString (← thisPlainTime "toString" thisArg) (argAt args 0)
  | .toLocaleString => do
    pure (temporalString ((← thisPlainTime "toLocaleString" thisArg).format .auto))
  | .toJSON => do pure (temporalString ((← thisPlainTime "toJSON" thisArg).format .auto))
  | .valueOf => throwJsError .typeError "Cannot convert a Temporal.PlainTime to a primitive value"
  partial_fixpoint

/-- AddDurations: time units only, days counted as 24 hours. A calendar
unit on either side is the `RangeError`. -/
def durationAdd (d : Temporal.Duration) (subtract : Bool) (arg : Value) : EvalM Value := do
  let other ← toTemporalDuration arg
  let other := if subtract then other.negated else other
  let largestUnit := Temporal.TimeUnit.larger d.defaultLargestUnit other.defaultLargestUnit
  if largestUnit.isCalendar then
    throwJsError .rangeError "A duration with years, months, or weeks needs a relativeTo"
  else
    createDurationChecked do
      let a ← d.toInternalWith24HourDays
      let b ← other.toInternalWith24HourDays
      let time ← Temporal.addTimeDuration a.time b.time
      ({ time } : Temporal.InternalDuration).toDuration largestUnit
  partial_fixpoint

/-- `Temporal.Duration.prototype.round`. -/
def durationRound (d : Temporal.Duration) (arg : Value) : EvalM Value := do
  let roundTo ← temporalRoundToOptions "smallestUnit" arg
  let largestChoice ← temporalUnitOption roundTo "largestUnit" false
  let relativeTo ← temporalRelativeToOption roundTo
  let increment ← temporalRoundingIncrementOption roundTo
  let mode ← temporalRoundingModeOption roundTo .halfExpand
  let smallestChoice ← temporalUnitOption roundTo "smallestUnit" false
  let refuse : EvalM Value := throwJsError .rangeError "Invalid rounding options"
  let smallestUnit := match smallestChoice with
    | .unit unit => unit
    | _ => .nanosecond
  let existing := d.defaultLargestUnit
  let largestUnit := match largestChoice with
    | .unit unit => unit
    | _ => Temporal.TimeUnit.larger existing smallestUnit
  let incrementFits := match smallestUnit.maximumRoundingIncrement with
    | some maximum => validRoundingIncrement increment maximum false
    | none => true
  if !smallestChoice.validIn .dateTime then refuse
  else if smallestChoice == .unset && largestChoice == .unset then refuse
  else if Temporal.TimeUnit.larger largestUnit smallestUnit != largestUnit then refuse
  else if !incrementFits then refuse
  else if increment > 1 && largestUnit != smallestUnit && smallestUnit.isDate then refuse
  else if let some (ns, timeZone) := relativeTo.bind (·.zoned?) then
    createDurationChecked do
      let target ← Temporal.addZonedDateTime? ns timeZone d.toInternal .constrain
      let rounded ← Temporal.differenceZonedDateTimeWithRounding ns target timeZone largestUnit
        increment smallestUnit mode
      -- Days and larger are the zone's; what is left of the time is in hours.
      rounded.toDuration (if largestUnit.isDate then .hour else largestUnit)
  else if let some relativeTo := relativeTo.bind (·.plain?) then
    createDurationChecked do
      let target ← durationTargetFrom d relativeTo
      let rounded ← Temporal.differencePlainDateTimeWithRounding { date := relativeTo, time := {} }
        target largestUnit increment smallestUnit mode
      rounded.toDuration largestUnit
  else if existing.isCalendar || largestUnit.isCalendar then
    throwJsError .rangeError "A duration with years, months, or weeks needs a relativeTo"
  else
    createDurationChecked do
      let internal ← d.toInternalWith24HourDays
      let rounded : Temporal.InternalDuration ←
        if smallestUnit == .day then do
          let date ← Temporal.DateDuration.mk?
            { days := Temporal.roundRatToIncrement internal.time Temporal.nsPerDay increment mode }
          pure { date }
        else do
          let time ← Temporal.roundTimeDuration internal.time increment smallestUnit mode
          pure { time }
      rounded.toDuration largestUnit
  partial_fixpoint

/-- `Temporal.Duration.prototype.total`, without a `relativeTo`: the time
duration over the unit's length, as the Number nearest the exact
quotient. -/
def durationTotal (d : Temporal.Duration) (arg : Value) : EvalM Value := do
  let totalOf ← temporalRoundToOptions "unit" arg
  let relativeTo ← temporalRelativeToOption totalOf
  match ← temporalUnitOption totalOf "unit" true with
  | .unit unit =>
    if let some (ns, timeZone) := relativeTo.bind (·.zoned?) then
      let total := do
        let target ← Temporal.addZonedDateTime? ns timeZone d.toInternal .constrain
        Temporal.differenceZonedDateTimeWithTotal ns target timeZone unit
      match total with
      | some (num, den) => pure (.prim (.num (floatOfRat num den)))
      | none => throwJsError .rangeError "Invalid duration"
    else if let some relativeTo := relativeTo.bind (·.plain?) then
      let total := do
        let target ← durationTargetFrom d relativeTo
        Temporal.differencePlainDateTimeWithTotal { date := relativeTo, time := {} } target unit
      match total with
      | some (num, den) => pure (.prim (.num (floatOfRat num den)))
      | none => throwJsError .rangeError "Invalid duration"
    else if d.defaultLargestUnit.isCalendar || unit.isCalendar then
      throwJsError .rangeError "A duration with years, months, or weeks needs a relativeTo"
    else
      match d.toInternalWith24HourDays with
      | some internal => pure (.prim (.num (floatOfRat internal.time unit.nanoseconds)))
      | none => throwJsError .rangeError "Invalid duration"
  | _ => throwJsError .rangeError "Invalid value for option unit"
  partial_fixpoint

/-- `Temporal.Duration.prototype.toString`. -/
def durationToString (d : Temporal.Duration) (arg : Value) : EvalM Value := do
  let options ← temporalOptionsObject arg
  let digits ← temporalFractionalSecondDigitsOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  if !smallestUnit.validIn .time || smallestUnit == .unit .hour
      || smallestUnit == .unit .minute then
    throwJsError .rangeError "Invalid value for option smallestUnit"
  else
    let p := secondsPrecision smallestUnit digits
    if p.unit == .nanosecond && p.increment == 1 then
      pure (temporalString (d.format p.precision))
    else
      let internal := d.toInternal
      let rounded : Option Temporal.Duration := do
        let time ← Temporal.roundTimeDuration internal.time p.increment p.unit mode
        ({ internal with time } : Temporal.InternalDuration).toDuration
          (Temporal.TimeUnit.larger d.defaultLargestUnit .second)
      match rounded with
      | some r => pure (temporalString (r.format p.precision))
      | none => throwJsError .rangeError "Invalid duration"
  partial_fixpoint

/-- `Temporal.Duration`'s members. -/
def callDurationNative (f : DurationFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.Duration requires 'new'"
  | .«from» => do createDuration (← toTemporalDuration (argAt args 0))
  | .compare => do
    let one ← toTemporalDuration (argAt args 0)
    let two ← toTemporalDuration (argAt args 1)
    let options ← temporalOptionsObject (argAt args 2)
    let relativeToRecord ← temporalRelativeToOption options
    let relativeTo : Option Temporal.IsoDate := relativeToRecord.bind (·.plain?)
    let calendarUnits :=
      one.defaultLargestUnit.isCalendar || two.defaultLargestUnit.isCalendar
    -- Years, months, and weeks are measured from `relativeTo`; without
    -- them a day is 24 hours and the date is not consulted.
    let daysOf (d : Temporal.Duration) : Option Int :=
      match relativeTo with
      | some date => if calendarUnits then Temporal.dateDurationDays d.toInternal.date date
                     else some d.days
      | none => some d.days
    let dateUnits := one.defaultLargestUnit.isDate || two.defaultLargestUnit.isDate
    if one == two then pure (Value.ofInt 0)
    else if let some (ns, timeZone) :=
        (if dateUnits then relativeToRecord.bind (·.zoned?) else none) then
      -- In a zone a day is the zone's: both are added to the same exact time.
      match Temporal.addZonedDateTime? ns timeZone one.toInternal .constrain,
            Temporal.addZonedDateTime? ns timeZone two.toInternal .constrain with
      | some a, some b => pure (Value.ofInt (Temporal.compareEpochNanoseconds a b))
      | _, _ => throwJsError .rangeError "Invalid duration"
    else if calendarUnits && relativeTo.isNone then
      throwJsError .rangeError "A duration with years, months, or weeks needs a relativeTo"
    else
      match (daysOf one).bind (Temporal.add24HourDaysToTimeDuration one.timeDuration),
            (daysOf two).bind (Temporal.add24HourDaysToTimeDuration two.timeDuration) with
      | some a, some b => pure (Value.ofInt (if a > b then 1 else if a < b then -1 else 0))
      | _, _ => throwJsError .rangeError "Invalid duration"
  | .getYears => do pure (Value.ofInt (← thisDuration "years" thisArg).years)
  | .getMonths => do pure (Value.ofInt (← thisDuration "months" thisArg).months)
  | .getWeeks => do pure (Value.ofInt (← thisDuration "weeks" thisArg).weeks)
  | .getDays => do pure (Value.ofInt (← thisDuration "days" thisArg).days)
  | .getHours => do pure (Value.ofInt (← thisDuration "hours" thisArg).hours)
  | .getMinutes => do pure (Value.ofInt (← thisDuration "minutes" thisArg).minutes)
  | .getSeconds => do pure (Value.ofInt (← thisDuration "seconds" thisArg).seconds)
  | .getMilliseconds => do
    pure (Value.ofInt (← thisDuration "milliseconds" thisArg).milliseconds)
  | .getMicroseconds => do
    pure (Value.ofInt (← thisDuration "microseconds" thisArg).microseconds)
  | .getNanoseconds => do
    pure (Value.ofInt (← thisDuration "nanoseconds" thisArg).nanoseconds)
  | .getSign => do pure (Value.ofInt (← thisDuration "sign" thisArg).sign)
  | .getBlank => do pure (.prim (.bool ((← thisDuration "blank" thisArg).sign == 0)))
  | .«with» => do
    let d ← thisDuration "with" thisArg
    let like := argAt args 0
    if !isObjectValue like then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.Duration"
    else
      let fields ← temporalReadFields true like durationFieldNames
      if fields.isEmpty then
        throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.Duration"
      else createDurationChecked (some (durationWithAll d fields))
  | .negated => do createDuration (← thisDuration "negated" thisArg).negated
  | .«abs» => do createDuration (← thisDuration "abs" thisArg).absolute
  | .add => do durationAdd (← thisDuration "add" thisArg) false (argAt args 0)
  | .subtract => do durationAdd (← thisDuration "subtract" thisArg) true (argAt args 0)
  | .«round» => do durationRound (← thisDuration "round" thisArg) (argAt args 0)
  | .total => do durationTotal (← thisDuration "total" thisArg) (argAt args 0)
  | .«toString» => do durationToString (← thisDuration "toString" thisArg) (argAt args 0)
  | .toJSON => do pure (temporalString ((← thisDuration "toJSON" thisArg).format .auto))
  | .toLocaleString => do
    pure (temporalString ((← thisDuration "toLocaleString" thisArg).format .auto))
  | .valueOf => throwJsError .typeError "Cannot convert a Temporal.Duration to a primitive value"
  partial_fixpoint

/-- ToPositiveIntegerWithTruncation. -/
def toPositiveIntegerWithTruncation (name : String) (v : Value) : EvalM Int := do
  let n ← toIntegerWithTruncation v
  if n ≤ 0 then throwJsError .rangeError s!"Invalid value for field {name}" else pure n
  partial_fixpoint

/-- A month code or an offset: ToPrimitive with hint string, which must
answer a String. -/
def temporalStringField (name : String) (v : Value) : EvalM String := do
  match ← toPrimitive .string v with
  | .prim (.str s) => pure s.toStringLossy
  | _ => throwJsError .typeError s!"{name} must be a string"
  partial_fixpoint

/-- One property of PrepareCalendarFields' walk, converted as its row of
the fields table says and recorded. -/
def prepareTemporalField (name : String) (v : Value) (acc : PreparedFields) :
    EvalM PreparedFields :=
  match name with
  | "year" => do
    let n ← toIntegerWithTruncation v
    pure { acc with date := { acc.date with year := some n } }
  | "month" => do
    let n ← toPositiveIntegerWithTruncation name v
    pure { acc with date := { acc.date with month := some n } }
  | "day" => do
    let n ← toPositiveIntegerWithTruncation name v
    pure { acc with date := { acc.date with day := some n } }
  | "monthCode" => do
    let code ← temporalStringField name v
    if (Temporal.parseMonthCode code).isSome then
      pure { acc with date := { acc.date with monthCode := some code } }
    else throwJsError .rangeError s!"Invalid value for field {name}"
  | "offset" => do
    let offset ← temporalStringField name v
    if Temporal.isUtcOffsetString offset then pure { acc with offset := some offset }
    else throwJsError .rangeError s!"Invalid value for field {name}"
  | "timeZone" => do pure { acc with timeZone := some (← toTemporalTimeZone v) }
  | _ => do
    let n ← toIntegerWithTruncation v
    pure ((Temporal.TimeUnit.ofName? name).elim acc (acc.withTime · n))
  partial_fixpoint

/-- PrepareCalendarFields' walk: each named property read in the order
given, which the caller has sorted, and converted when it is there. -/
def prepareTemporalFields (obj : Value) : List String → PreparedFields → EvalM PreparedFields
  | [], acc => pure acc
  | name :: rest, acc => do
    match ← getProp obj name with
    | .prim .undef => prepareTemporalFields obj rest acc
    | v => do
      let acc ← prepareTemporalField name v { acc with any := true }
      prepareTemporalFields obj rest acc
  partial_fixpoint

/-- GetTemporalCalendarIdentifierWithISODefault on an object with no
`Temporal` slot: its `calendar` property, when it has one, must name a
calendar. -/
def temporalCalendarOf (item : Value) : EvalM Unit := do
  match ← getProp item "calendar" with
  | .prim .undef => pure ()
  | v => toTemporalCalendarIdentifier v
  partial_fixpoint

/-- ToTemporalDate, as the record. The options are read after the item
is understood, and not at all when it is the wrong type. -/
def toTemporalDate (item : Value) (options : Value) : EvalM Temporal.IsoDate := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainDate d) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure d
    | .temporal (.plainDateTime dt) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure dt.date
    | .temporal (.zonedDateTime ns timeZone) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure (timeZone.isoDateTimeFor ns).date
    | _ => do
      temporalCalendarOf item
      let fields ← prepareTemporalFields item dateFieldNames {}
      let overflow ← temporalOverflowOption (← temporalOptionsObject options)
      match fields.date.toDate overflow with
      | .ok d => pure d
      | .error e => throwFieldError e
  | .prim (.str s) =>
    match parseDateString s.toStringLossy with
    | some d => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      if d.withinLimits then pure d else throwJsError .rangeError "Invalid date"
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainDate"
  partial_fixpoint

/-- GetTemporalRelativeToOption: what a duration's calendar units are
measured from, or `none` when the option is absent. A
`Temporal.ZonedDateTime`, a property bag with a `timeZone`, and a string
with a time zone annotation are zoned; everything else is a plain date.
A stated offset must be the zone's. -/
def temporalRelativeToOption (options : Value) : EvalM (Option RelativeTo) := do
  match ← getProp options "relativeTo" with
  | .prim .undef => pure none
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.zonedDateTime ns timeZone) => pure (some (.zoned ns timeZone))
    | .temporal (.plainDate d) => pure (some (.plain d))
    | .temporal (.plainDateTime dt) => pure (some (.plain dt.date))
    | _ => do
      temporalCalendarOf (.obj r)
      let fields ← prepareTemporalFields (.obj r) relativeToFieldNames {}
      match fields.timeZone with
      | none =>
        match fields.date.toDate .constrain with
        | .ok d => pure (some (.plain d))
        | .error e => throwFieldError e
      | some timeZone =>
        match Temporal.interpretDateTimeFields fields.date fields.time .constrain with
        | .ok dt => do
          let ns ← interpretZonedDateTime dt.date (some dt.time) fields.offset false false
            timeZone .reject
          pure (some (.zoned ns timeZone))
        | .error e => throwFieldError e
  | .prim (.str s) =>
    let text := s.toStringLossy
    match parseRelativeToString text with
    | .plain date => pure (some (.plain date))
    | .zoned date time offset z timeZone => do
      let ns ← interpretZonedDateTime date time offset z (offsetMatchesMinutes offset) timeZone
        .reject
      pure (some (.zoned ns timeZone))
    | .invalid => throwJsError .rangeError s!"Invalid ISO 8601 string: {text}"
    | .invalidTimeZone annotation => throwJsError .rangeError s!"Invalid time zone: {annotation}"
    | .invalidDate => throwJsError .rangeError "Invalid date"
  | v => throwJsError .typeError s!"Cannot convert {formatValue v} to a Temporal.PlainDate"
  partial_fixpoint

/-- AddDurationToDate. -/
def plainDateAdd (d : Temporal.IsoDate) (subtract : Bool) (args : List Value) : EvalM Value := do
  let duration ← toTemporalDuration (argAt args 0)
  let duration := if subtract then duration.negated else duration
  let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
  match duration.toDateDurationWithoutTime.bind fun dd => Temporal.dateAdd d dd overflow with
  | some result => createTemporal plainDateProtoRef (.plainDate result)
  | none => throwJsError .rangeError "Invalid date"
  partial_fixpoint

/-- DifferenceTemporalPlainDate. -/
def plainDateDifference (since : Bool) (d : Temporal.IsoDate) (args : List Value) :
    EvalM Value := do
  let other ← toTemporalDate (argAt args 0) undefValue
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .date [] .day .day
  if d.compare other == 0 then createDuration {}
  else
    let difference : Temporal.InternalDuration :=
      { date := Temporal.dateUntil d other settings.largestUnit }
    let rounded : Option Temporal.InternalDuration :=
      if settings.smallestUnit != .day || settings.roundingIncrement != 1 then
        Temporal.roundRelativeDuration difference (Temporal.utcEpochNs d {})
          (Temporal.utcEpochNs other {}) { date := d, time := {} } settings.largestUnit
          settings.roundingIncrement settings.smallestUnit settings.roundingMode
      else some difference
    createDurationChecked
      ((rounded.bind (·.toDuration .day)).map fun r => if since then r.negated else r)
  partial_fixpoint

/-- GetTemporalShowCalendarNameOption. -/
def temporalShowCalendarOption (options : Value) : EvalM Temporal.ShowCalendar := do
  match ← temporalStringOption options "calendarName" with
  | none => pure .auto
  | some name =>
    if name == "auto" then pure .auto
    else if name == "always" then pure .always
    else if name == "never" then pure .never
    else if name == "critical" then pure .critical
    else throwJsError .rangeError "Invalid value for option calendarName"
  partial_fixpoint

/-- `Temporal.PlainDate.prototype.toZonedDateTime`. An object is a time
zone itself or names one and perhaps a time; without a time the answer
is the start of the day in the zone. -/
def plainDateToZonedDateTime (d : Temporal.IsoDate) (item : Value) : EvalM Value := do
  let timeZoneLike : Value ← match item with
    | .obj _ => getProp item "timeZone"
    | _ => (pure undefValue : EvalM Value)
  let named : Bool := timeZoneLike != undefValue
  let timeZone : Temporal.TimeZone ← toTemporalTimeZone (if named then timeZoneLike else item)
  let timeLike : Value ← if named then getProp item "plainTime" else (pure undefValue : EvalM Value)
  if timeLike == undefValue then createZonedDateTimeChecked (timeZone.startOfDay? d) timeZone
  else
    let time : Temporal.IsoTime ← toTemporalTime timeLike undefValue
    let dt : Temporal.IsoDateTime := { date := d, time }
    if !dt.withinLimits then throwJsError .rangeError "Invalid date"
    else createZonedDateTimeChecked (timeZone.epochNanosecondsFor? dt) timeZone
  partial_fixpoint

/-- `Temporal.PlainDate`'s members. -/
def callPlainDateNative (f : PlainDateFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.PlainDate requires 'new'"
  | .«from» => do
    createTemporal plainDateProtoRef (.plainDate (← toTemporalDate (argAt args 0) (argAt args 1)))
  | .compare => do
    let one ← toTemporalDate (argAt args 0) undefValue
    let two ← toTemporalDate (argAt args 1) undefValue
    pure (Value.ofInt (one.compare two))
  | .toPlainYearMonth => do
    let d ← thisPlainDate "toPlainYearMonth" thisArg
    match (d.toFields .date).toYearMonth .constrain with
    | .ok result => createPlainYearMonth result
    | .error e => throwFieldError e
  | .toPlainMonthDay => do
    let d ← thisPlainDate "toPlainMonthDay" thisArg
    match (d.toFields .date).toMonthDay .constrain with
    | .ok result => createPlainMonthDay result
    | .error e => throwFieldError e
  | .add => do plainDateAdd (← thisPlainDate "add" thisArg) false args
  | .subtract => do plainDateAdd (← thisPlainDate "subtract" thisArg) true args
  | .«with» => do
    let d ← thisPlainDate "with" thisArg
    let like := argAt args 0
    requirePartialTemporalObject like
    let partialFields ← prepareTemporalFields like dateFieldNames {}
    if !partialFields.any then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.PlainDate"
    else
      let fields := Temporal.CalendarFields.merge (d.toFields .date) partialFields.date
      let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
      match fields.toDate overflow with
      | .ok result => createTemporal plainDateProtoRef (.plainDate result)
      | .error e => throwFieldError e
  | .withCalendar => do
    let d ← thisPlainDate "withCalendar" thisArg
    toTemporalCalendarIdentifier (argAt args 0)
    createTemporal plainDateProtoRef (.plainDate d)
  | .until => do plainDateDifference false (← thisPlainDate "until" thisArg) args
  | .since => do plainDateDifference true (← thisPlainDate "since" thisArg) args
  | .equals => do
    let d ← thisPlainDate "equals" thisArg
    let other ← toTemporalDate (argAt args 0) undefValue
    pure (.prim (.bool (d.compare other == 0)))
  | .toPlainDateTime => do
    let d ← thisPlainDate "toPlainDateTime" thisArg
    createPlainDateTime { date := d, time := ← toTimeRecordOrMidnight (argAt args 0) }
  | .toZonedDateTime => do
    plainDateToZonedDateTime (← thisPlainDate "toZonedDateTime" thisArg) (argAt args 0)
  | .«toString» => do
    let d ← thisPlainDate "toString" thisArg
    let showCalendar ← temporalShowCalendarOption (← temporalOptionsObject (argAt args 0))
    pure (temporalString (d.format "iso8601" showCalendar))
  | .toLocaleString => do
    pure (temporalString ((← thisPlainDate "toLocaleString" thisArg).format "iso8601" .auto))
  | .toJSON => do
    pure (temporalString ((← thisPlainDate "toJSON" thisArg).format "iso8601" .auto))
  | .valueOf => throwJsError .typeError "Cannot convert a Temporal.PlainDate to a primitive value"
  -- What is left is the accessors, each a function of the date alone.
  | getter => do pure (plainDateField getter (← thisPlainDate getter.name thisArg))
  partial_fixpoint

/-- ToTimeRecordOrMidnight. -/
def toTimeRecordOrMidnight (item : Value) : EvalM Temporal.IsoTime :=
  match item with
  | .prim .undef => pure {}
  | _ => toTemporalTime item undefValue
  partial_fixpoint

/-- ToTemporalDateTime, as the record. -/
def toTemporalDateTime (item : Value) (options : Value) : EvalM Temporal.IsoDateTime := do
  let checked (dt : Temporal.IsoDateTime) : EvalM Temporal.IsoDateTime :=
    if dt.withinLimits then pure dt else throwJsError .rangeError "Invalid date"
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainDateTime dt) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure dt
    | .temporal (.plainDate d) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      checked { date := d, time := {} }
    | .temporal (.zonedDateTime ns timeZone) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure (timeZone.isoDateTimeFor ns)
    | _ => do
      temporalCalendarOf item
      let fields ← prepareTemporalFields item dateTimeFieldNames {}
      let overflow ← temporalOverflowOption (← temporalOptionsObject options)
      match Temporal.interpretDateTimeFields fields.date fields.time overflow with
      | .ok dt => pure dt
      | .error e => throwFieldError e
  | .prim (.str s) =>
    match parseDateTimeString s.toStringLossy with
    | some dt => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      checked dt
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainDateTime"
  partial_fixpoint

/-- AddDurationToDateTime. -/
def plainDateTimeAdd (dt : Temporal.IsoDateTime) (subtract : Bool) (args : List Value) :
    EvalM Value := do
  let duration ← toTemporalDuration (argAt args 0)
  let duration := if subtract then duration.negated else duration
  let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
  match Temporal.addDurationToDateTime dt duration overflow with
  | some result => createPlainDateTime result
  | none => throwJsError .rangeError "Invalid date"
  partial_fixpoint

/-- DifferenceTemporalPlainDateTime. -/
def plainDateTimeDifference (since : Bool) (dt : Temporal.IsoDateTime) (args : List Value) :
    EvalM Value := do
  let other ← toTemporalDateTime (argAt args 0) undefValue
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .dateTime [] .nanosecond .day
  if dt.compare other == 0 then createDuration {}
  else
    let rounded := Temporal.differencePlainDateTimeWithRounding dt other settings.largestUnit
      settings.roundingIncrement settings.smallestUnit settings.roundingMode
    createDurationChecked
      ((rounded.bind (·.toDuration settings.largestUnit)).map fun r =>
        if since then r.negated else r)
  partial_fixpoint

/-- `Temporal.PlainDateTime.prototype.round`: a time unit, or the day, of
which the only increment is one. -/
def plainDateTimeRound (dt : Temporal.IsoDateTime) (arg : Value) : EvalM Value := do
  let roundTo ← temporalRoundToOptions "smallestUnit" arg
  let increment ← temporalRoundingIncrementOption roundTo
  let mode ← temporalRoundingModeOption roundTo .halfExpand
  let smallestUnit ← temporalUnitOption roundTo "smallestUnit" true
  let refuse : EvalM Value := throwJsError .rangeError "Invalid rounding options"
  match smallestUnit with
  | .unit .day =>
    if !validRoundingIncrement increment 1 true then refuse
    else createPlainDateTime (Temporal.roundIsoDateTime dt increment .day mode)
  | .unit unit =>
    match unit.maximumRoundingIncrement with
    | some maximum =>
      if unit.isDate || !validRoundingIncrement increment maximum false then refuse
      else createPlainDateTime (Temporal.roundIsoDateTime dt increment unit mode)
    | none => refuse
  | _ => refuse
  partial_fixpoint

/-- `Temporal.PlainDateTime.prototype.toString`. -/
def plainDateTimeToString (dt : Temporal.IsoDateTime) (arg : Value) : EvalM Value := do
  let options ← temporalOptionsObject arg
  let showCalendar ← temporalShowCalendarOption options
  let digits ← temporalFractionalSecondDigitsOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  if !smallestUnit.validIn .time || smallestUnit == .unit .hour then
    throwJsError .rangeError "Invalid value for option smallestUnit"
  else
    let p := secondsPrecision smallestUnit digits
    let result := Temporal.roundIsoDateTime dt p.increment p.unit mode
    if !result.withinLimits then throwJsError .rangeError "Invalid date"
    else pure (temporalString (result.format "iso8601" p.precision showCalendar))
  partial_fixpoint

/-- `Temporal.PlainDateTime`'s members. -/
def callPlainDateTimeNative (f : PlainDateTimeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.PlainDateTime requires 'new'"
  | .«from» => do createPlainDateTime (← toTemporalDateTime (argAt args 0) (argAt args 1))
  | .compare => do
    let one ← toTemporalDateTime (argAt args 0) undefValue
    let two ← toTemporalDateTime (argAt args 1) undefValue
    pure (Value.ofInt (one.compare two))
  | .«with» => do
    let dt ← thisPlainDateTime "with" thisArg
    let like := argAt args 0
    requirePartialTemporalObject like
    let partialFields ← prepareTemporalFields like dateTimeFieldNames {}
    if !partialFields.any then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.PlainDateTime"
    else
      let fields := Temporal.CalendarFields.merge (dt.date.toFields .date) partialFields.date
      let time := timeWithAll dt.time partialFields.timeFields
      let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
      match Temporal.interpretDateTimeFields fields time overflow with
      | .ok result => createPlainDateTime result
      | .error e => throwFieldError e
  | .withPlainTime => do
    let dt ← thisPlainDateTime "withPlainTime" thisArg
    createPlainDateTime { dt with time := ← toTimeRecordOrMidnight (argAt args 0) }
  | .withCalendar => do
    let dt ← thisPlainDateTime "withCalendar" thisArg
    toTemporalCalendarIdentifier (argAt args 0)
    createPlainDateTime dt
  | .add => do plainDateTimeAdd (← thisPlainDateTime "add" thisArg) false args
  | .subtract => do plainDateTimeAdd (← thisPlainDateTime "subtract" thisArg) true args
  | .until => do plainDateTimeDifference false (← thisPlainDateTime "until" thisArg) args
  | .since => do plainDateTimeDifference true (← thisPlainDateTime "since" thisArg) args
  | .«round» => do plainDateTimeRound (← thisPlainDateTime "round" thisArg) (argAt args 0)
  | .equals => do
    let dt ← thisPlainDateTime "equals" thisArg
    let other ← toTemporalDateTime (argAt args 0) undefValue
    pure (.prim (.bool (dt.compare other == 0)))
  | .«toString» => do
    plainDateTimeToString (← thisPlainDateTime "toString" thisArg) (argAt args 0)
  | .toLocaleString => do
    pure (temporalString
      ((← thisPlainDateTime "toLocaleString" thisArg).format "iso8601" .auto .auto))
  | .toJSON => do
    pure (temporalString ((← thisPlainDateTime "toJSON" thisArg).format "iso8601" .auto .auto))
  | .valueOf =>
    throwJsError .typeError "Cannot convert a Temporal.PlainDateTime to a primitive value"
  | .toZonedDateTime => do
    let dt ← thisPlainDateTime "toZonedDateTime" thisArg
    let timeZone ← toTemporalTimeZone (argAt args 0)
    temporalDisambiguationOption (← temporalOptionsObject (argAt args 1))
    createZonedDateTimeChecked (timeZone.epochNanosecondsFor? dt) timeZone
  | .toPlainDate => do
    createTemporal plainDateProtoRef (.plainDate (← thisPlainDateTime "toPlainDate" thisArg).date)
  | .toPlainTime => do createPlainTime (← thisPlainDateTime "toPlainTime" thisArg).time
  -- What is left is the accessors, each a function of the date-time alone.
  | getter => do
    let dt ← thisPlainDateTime getter.name thisArg
    pure (temporalFieldValue getter.name dt.date dt.time)
  partial_fixpoint

/-- ToTemporalYearMonth, as the record, whose day is the reference day. -/
def toTemporalYearMonth (item : Value) (options : Value) : EvalM Temporal.IsoDate := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainYearMonth d) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure d
    | _ => do
      temporalCalendarOf item
      let fields ← prepareTemporalFields item yearMonthFieldNames {}
      let overflow ← temporalOverflowOption (← temporalOptionsObject options)
      match fields.date.toYearMonth overflow with
      | .ok d =>
        if Temporal.yearMonthWithinLimits d.year d.month then pure d
        else throwJsError .rangeError "Invalid date"
      | .error e => throwFieldError e
  | .prim (.str s) =>
    match parseYearMonthString s.toStringLossy with
    | some d => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      if Temporal.yearMonthWithinLimits d.year d.month then pure d
      else throwJsError .rangeError "Invalid date"
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainYearMonth"
  partial_fixpoint

/-- AddDurationToYearMonth. -/
def plainYearMonthAdd (ym : Temporal.IsoDate) (subtract : Bool) (args : List Value) :
    EvalM Value := do
  let duration ← toTemporalDuration (argAt args 0)
  let duration := if subtract then duration.negated else duration
  let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
  let internal := duration.toInternal
  if internal.date.weeks != 0 || internal.date.days != 0 || internal.time != 0 then
    throwJsError .rangeError "A year-month takes only years and months"
  else
    match Temporal.addDurationToYearMonth ym duration overflow with
    | some result => createPlainYearMonth result
    | none => throwJsError .rangeError "Invalid date"
  partial_fixpoint

/-- DifferenceTemporalPlainYearMonth. -/
def plainYearMonthDifference (since : Bool) (ym : Temporal.IsoDate) (args : List Value) :
    EvalM Value := do
  let other ← toTemporalYearMonth (argAt args 0) undefValue
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .date [.week, .day] .month .year
  if ym.compare other == 0 then createDuration {}
  else
    let rounded := Temporal.differenceYearMonth ym other settings.largestUnit
      settings.roundingIncrement settings.smallestUnit settings.roundingMode
    match rounded with
    | none => throwJsError .rangeError "Invalid date"
    | some rounded =>
      createDurationChecked
        ((rounded.toDuration .day).map fun r => if since then r.negated else r)
  partial_fixpoint

/-- `Temporal.PlainYearMonth`'s members. -/
def callPlainYearMonthNative (f : PlainYearMonthFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.PlainYearMonth requires 'new'"
  | .«from» => do createPlainYearMonth (← toTemporalYearMonth (argAt args 0) (argAt args 1))
  | .compare => do
    let one ← toTemporalYearMonth (argAt args 0) undefValue
    let two ← toTemporalYearMonth (argAt args 1) undefValue
    pure (Value.ofInt (one.compare two))
  | .«with» => do
    let ym ← thisPlainYearMonth "with" thisArg
    let like := argAt args 0
    requirePartialTemporalObject like
    let partialFields ← prepareTemporalFields like yearMonthFieldNames {}
    if !partialFields.any then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.PlainYearMonth"
    else
      let fields := Temporal.CalendarFields.merge (ym.toFields .yearMonth) partialFields.date
      let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
      match fields.toYearMonth overflow with
      | .ok result => createPlainYearMonth result
      | .error e => throwFieldError e
  | .add => do plainYearMonthAdd (← thisPlainYearMonth "add" thisArg) false args
  | .subtract => do plainYearMonthAdd (← thisPlainYearMonth "subtract" thisArg) true args
  | .until => do plainYearMonthDifference false (← thisPlainYearMonth "until" thisArg) args
  | .since => do plainYearMonthDifference true (← thisPlainYearMonth "since" thisArg) args
  | .equals => do
    let ym ← thisPlainYearMonth "equals" thisArg
    let other ← toTemporalYearMonth (argAt args 0) undefValue
    pure (.prim (.bool (ym.compare other == 0)))
  | .«toString» => do
    let ym ← thisPlainYearMonth "toString" thisArg
    let showCalendar ← temporalShowCalendarOption (← temporalOptionsObject (argAt args 0))
    pure (temporalString (Temporal.formatYearMonth ym "iso8601" showCalendar))
  | .toLocaleString => do
    let ym ← thisPlainYearMonth "toLocaleString" thisArg
    pure (temporalString (Temporal.formatYearMonth ym "iso8601" .auto))
  | .toJSON => do
    let ym ← thisPlainYearMonth "toJSON" thisArg
    pure (temporalString (Temporal.formatYearMonth ym "iso8601" .auto))
  | .valueOf =>
    throwJsError .typeError "Cannot convert a Temporal.PlainYearMonth to a primitive value"
  | .toPlainDate => do
    let ym ← thisPlainYearMonth "toPlainDate" thisArg
    let item := argAt args 0
    if !isObjectValue item then
      throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainDate"
    else
      let input ← prepareTemporalFields item ["day"] {}
      let fields := Temporal.CalendarFields.merge (ym.toFields .yearMonth) input.date
      match fields.toDate .constrain with
      | .ok result =>
        if result.withinLimits then createTemporal plainDateProtoRef (.plainDate result)
        else throwJsError .rangeError "Invalid date"
      | .error e => throwFieldError e
  -- What is left is the accessors, each a function of the year and month.
  | getter => do
    pure (temporalFieldValue getter.name (← thisPlainYearMonth getter.name thisArg) {})
  partial_fixpoint

/-- ToTemporalMonthDay, as the record, whose year is the reference year. -/
def toTemporalMonthDay (item : Value) (options : Value) : EvalM Temporal.IsoDate := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.plainMonthDay d) => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure d
    | _ => do
      temporalCalendarOf item
      let fields ← prepareTemporalFields item dateFieldNames {}
      let overflow ← temporalOverflowOption (← temporalOptionsObject options)
      match fields.date.toMonthDay overflow with
      | .ok d => pure d
      | .error e => throwFieldError e
  | .prim (.str s) =>
    match parseMonthDayString s.toStringLossy with
    | some d => do
      let _ ← temporalOverflowOption (← temporalOptionsObject options)
      pure d
    | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainMonthDay"
  partial_fixpoint

/-- `Temporal.PlainMonthDay`'s members. -/
def callPlainMonthDayNative (f : PlainMonthDayFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.PlainMonthDay requires 'new'"
  | .«from» => do createPlainMonthDay (← toTemporalMonthDay (argAt args 0) (argAt args 1))
  | .«with» => do
    let md ← thisPlainMonthDay "with" thisArg
    let like := argAt args 0
    requirePartialTemporalObject like
    let partialFields ← prepareTemporalFields like dateFieldNames {}
    if !partialFields.any then
      throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.PlainMonthDay"
    else
      let fields := Temporal.CalendarFields.merge (md.toFields .monthDay) partialFields.date
      let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
      match fields.toMonthDay overflow with
      | .ok result => createPlainMonthDay result
      | .error e => throwFieldError e
  | .equals => do
    let md ← thisPlainMonthDay "equals" thisArg
    let other ← toTemporalMonthDay (argAt args 0) undefValue
    pure (.prim (.bool (md.compare other == 0)))
  | .«toString» => do
    let md ← thisPlainMonthDay "toString" thisArg
    let showCalendar ← temporalShowCalendarOption (← temporalOptionsObject (argAt args 0))
    pure (temporalString (Temporal.formatMonthDay md "iso8601" showCalendar))
  | .toLocaleString => do
    let md ← thisPlainMonthDay "toLocaleString" thisArg
    pure (temporalString (Temporal.formatMonthDay md "iso8601" .auto))
  | .toJSON => do
    let md ← thisPlainMonthDay "toJSON" thisArg
    pure (temporalString (Temporal.formatMonthDay md "iso8601" .auto))
  | .valueOf =>
    throwJsError .typeError "Cannot convert a Temporal.PlainMonthDay to a primitive value"
  | .toPlainDate => do
    let md ← thisPlainMonthDay "toPlainDate" thisArg
    let item := argAt args 0
    if !isObjectValue item then
      throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.PlainDate"
    else
      let input ← prepareTemporalFields item ["year"] {}
      let fields := Temporal.CalendarFields.merge (md.toFields .monthDay) input.date
      match fields.toDate .constrain with
      | .ok result =>
        if result.withinLimits then createTemporal plainDateProtoRef (.plainDate result)
        else throwJsError .rangeError "Invalid date"
      | .error e => throwFieldError e
  -- What is left is the accessors, each a function of the month and day.
  | getter => do
    pure (temporalFieldValue getter.name (← thisPlainMonthDay getter.name thisArg) {})
  partial_fixpoint

/-- ToBigInt (7.1.13) on a primitive ToPrimitive has answered. A Number
is refused here — only `BigInt(n)` converts one, and it does so before
asking — and a String that is not a BigInt is a `SyntaxError`. -/
def toBigIntPrim (v : Value) : EvalM Int :=
  match v with
  | .prim (.bigint i) => pure i
  | .prim (.bool b) => pure (if b then 1 else 0)
  | .prim (.str s) =>
    match BigInt.ofString? s.toStringLossy with
    | some i => pure i
    | none => throwJsError .syntaxError s!"Cannot convert {s.toStringLossy} to a BigInt"
  | other => throwJsError .typeError s!"Cannot convert {formatValue other} to a BigInt"

/-- ToIndex (7.1.22): ToIntegerOrInfinity, which must land in
`[0, 2^53 - 1]`. -/
def toIndexValue (v : Value) : EvalM Nat := do
  match ← toIntegerOrInfinityValue v with
  | some i =>
    if 0 ≤ i && i ≤ 9007199254740991 then pure i.toNat
    else throwJsError .rangeError "Invalid index"
  | none => throwJsError .rangeError "Invalid index"
  partial_fixpoint

/-- ToBigInt on a value: ToPrimitive with the number hint first. -/
def toBigIntValue (v : Value) : EvalM Int := do
  toBigIntPrim (← toPrimitive .number v)
  partial_fixpoint

/-- `BigInt`'s members. The function called is 21.2.1.1 from step 2:
ToPrimitive, then NumberToBigInt for a Number — an integral one — and
ToBigInt for anything else. -/
def callBigIntNative (f : BigIntFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .ctor => do
    match ← toPrimitive .number (argAt args 0) with
    | .prim (.num x) =>
      match BigInt.ofNumber? x with
      | some i => pure (.prim (.bigint i))
      | none =>
        throwJsError .rangeError
          s!"The number {formatValue (.prim (.num x))} cannot be converted to a BigInt because it is not an integer"
    | prim => do pure (.prim (.bigint (← toBigIntPrim prim)))
  | .asIntN => do
    -- ToIndex of the width first, then ToBigInt of the value.
    let bits ← toIndexValue (argAt args 0)
    let i ← toBigIntValue (argAt args 1)
    pure (.prim (.bigint (BigInt.asIntN bits i)))
  | .asUintN => do
    let bits ← toIndexValue (argAt args 0)
    let i ← toBigIntValue (argAt args 1)
    pure (.prim (.bigint (BigInt.asUintN bits i)))
  | .«toString» => do
    let i ← thisBigIntValue "toString" thisArg
    match argAt args 0 with
    | .prim .undef => pure (.prim (.str (JsString.ofString (BigInt.toRadixString i))))
    | r =>
      match radix? (← toNumberValue r) with
      | none => throwJsError .rangeError "toString() radix must be between 2 and 36"
      | some n => pure (.prim (.str (JsString.ofString (BigInt.toRadixString i n))))
  | .valueOf => do pure (.prim (.bigint (← thisBigIntValue "valueOf" thisArg)))
  -- Intl is outside the model, so this is `toString` in base ten.
  | .toLocaleString => do
    let i ← thisBigIntValue "toLocaleString" thisArg
    pure (.prim (.str (JsString.ofString (BigInt.toRadixString i))))
  partial_fixpoint

/-- ToTemporalInstant, as the epoch nanoseconds: an instant or a zoned
date-time is its own, and anything else is ToPrimitive with hint string,
which must answer a String that spells an exact time. -/
def toTemporalInstant (item : Value) : EvalM Int := do
  let ofPrimitive (v : Value) : EvalM Int :=
    match v with
    | .prim (.str s) =>
      match Temporal.parseInstant? s.toStringLossy with
      | some ns => pure ns
      | none => throwJsError .rangeError s!"Invalid ISO 8601 string: {s.toStringLossy}"
    | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.Instant"
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.instant ns) => pure ns
    | .temporal (.zonedDateTime ns _) => pure ns
    | _ => do ofPrimitive (← toPrimitive .string item)
  | _ => ofPrimitive item
  partial_fixpoint

/-- AddDurationToInstant: time units only, days counted as 24 hours. A
date unit is the `RangeError`. -/
def instantAdd (epochNs : Int) (subtract : Bool) (arg : Value) : EvalM Value := do
  let d ← toTemporalDuration arg
  let d := if subtract then d.negated else d
  if d.defaultLargestUnit.isDate then
    throwJsError .rangeError "An instant takes only hours and smaller units"
  else
    match d.toInternalWith24HourDays.bind fun i => Temporal.addInstant? epochNs i.time with
    | some result => createInstant result
    | none => throwJsError .rangeError "Invalid epoch nanoseconds"
  partial_fixpoint

/-- DifferenceTemporalInstant. -/
def instantDifference (since : Bool) (epochNs : Int) (args : List Value) : EvalM Value := do
  let other ← toTemporalInstant (argAt args 0)
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .time [] .nanosecond .second
  let internal := Temporal.differenceInstant epochNs other settings.roundingIncrement
    settings.smallestUnit settings.roundingMode
  createDurationChecked
    ((internal.toDuration settings.largestUnit).map fun d => if since then d.negated else d)
  partial_fixpoint

/-- `Temporal.Instant.prototype.round`. The increment may be as long as a
day, whatever the unit, and must divide it. -/
def instantRound (epochNs : Int) (arg : Value) : EvalM Value := do
  let roundTo ← temporalRoundToOptions "smallestUnit" arg
  let increment ← temporalRoundingIncrementOption roundTo
  let mode ← temporalRoundingModeOption roundTo .halfExpand
  let smallestUnit ← temporalUnitOption roundTo "smallestUnit" true
  let refuse : EvalM Value := throwJsError .rangeError "Invalid rounding options"
  match smallestUnit with
  | .unit unit =>
    if unit.isDate
        || !validRoundingIncrement increment (Temporal.nsPerDay / unit.nanoseconds) true then
      refuse
    else createInstant (Temporal.roundInstant epochNs increment unit mode)
  | _ => refuse
  partial_fixpoint

/-- `Temporal.Instant.prototype.toString`. The `timeZone` is read with the
other options and understood only after the unit is validated. -/
def instantToString (epochNs : Int) (arg : Value) : EvalM Value := do
  let options ← temporalOptionsObject arg
  let digits ← temporalFractionalSecondDigitsOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  let timeZoneLike ← getProp options "timeZone"
  if !smallestUnit.validIn .time || smallestUnit == .unit .hour then
    throwJsError .rangeError "Invalid value for option smallestUnit"
  else
    let timeZone ← match timeZoneLike with
      | .prim .undef => pure none
      | v => do pure (some (← toTemporalTimeZone v))
    let p := secondsPrecision smallestUnit digits
    pure (temporalString (Temporal.formatInstant
      (Temporal.roundInstant epochNs p.increment p.unit mode) timeZone p.precision))
  partial_fixpoint

/-- `Temporal.Instant`'s members. The constructor's arm is the call
without `new`; `constructTemporal` is the one with. -/
def callInstantNative (f : InstantFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.Instant requires 'new'"
  | .«from» => do createInstant (← toTemporalInstant (argAt args 0))
  | .fromEpochMilliseconds => do
    -- ToNumber, then NumberToBigInt, which refuses what is not integral.
    let x ← toNumberValue (argAt args 0)
    match BigInt.ofNumber? x with
    | some ms => createInstantChecked (ms * 1000000)
    | none =>
      throwJsError .rangeError
        s!"The number {formatValue (.prim (.num x))} cannot be converted to a BigInt because it is not an integer"
  | .fromEpochNanoseconds => do createInstantChecked (← toBigIntValue (argAt args 0))
  | .compare => do
    let one ← toTemporalInstant (argAt args 0)
    let two ← toTemporalInstant (argAt args 1)
    pure (Value.ofInt (Temporal.compareEpochNanoseconds one two))
  | .getEpochMilliseconds => do
    pure (Value.ofInt (Temporal.epochMilliseconds (← thisInstant "epochMilliseconds" thisArg)))
  | .getEpochNanoseconds => do
    pure (.prim (.bigint (← thisInstant "epochNanoseconds" thisArg)))
  | .add => do instantAdd (← thisInstant "add" thisArg) false (argAt args 0)
  | .subtract => do instantAdd (← thisInstant "subtract" thisArg) true (argAt args 0)
  | .until => do instantDifference false (← thisInstant "until" thisArg) args
  | .since => do instantDifference true (← thisInstant "since" thisArg) args
  | .«round» => do instantRound (← thisInstant "round" thisArg) (argAt args 0)
  | .equals => do
    let ns ← thisInstant "equals" thisArg
    let other ← toTemporalInstant (argAt args 0)
    pure (.prim (.bool (ns == other)))
  | .«toString» => do instantToString (← thisInstant "toString" thisArg) (argAt args 0)
  | .toLocaleString => do
    pure (temporalString
      (Temporal.formatInstant (← thisInstant "toLocaleString" thisArg) none .auto))
  | .toJSON => do
    pure (temporalString (Temporal.formatInstant (← thisInstant "toJSON" thisArg) none .auto))
  | .valueOf => throwJsError .typeError "Cannot convert a Temporal.Instant to a primitive value"
  | .toZonedDateTimeISO => do
    let ns ← thisInstant "toZonedDateTimeISO" thisArg
    createZonedDateTime ns (← toTemporalTimeZone (argAt args 0))
  partial_fixpoint

/-- PrepareCalendarFields' walk with required fields: as
`prepareTemporalFields`, and a required property that is absent is the
`TypeError` at the point it is read, before any property after it. -/
def prepareRequiredTemporalFields (obj : Value) (required : List String) :
    List String → PreparedFields → EvalM PreparedFields
  | [], acc => pure acc
  | name :: rest, acc => do
    match ← getProp obj name with
    | .prim .undef =>
      if required.contains name then
        throwJsError .typeError "A required Temporal field is missing"
      else prepareRequiredTemporalFields obj required rest acc
    | v => do
      let acc ← prepareTemporalField name v { acc with any := true }
      prepareRequiredTemporalFields obj required rest acc
  partial_fixpoint

/-- GetTemporalDisambiguationOption, for its read and its validation. A
wall-clock time has exactly one exact time in every zone there is, so no
answer depends on which of the four it names. -/
def temporalDisambiguationOption (options : Value) : EvalM Unit := do
  match ← temporalStringOption options "disambiguation" with
  | none => pure ()
  | some name =>
    if ["compatible", "earlier", "later", "reject"].contains name then pure ()
    else throwJsError .rangeError "Invalid value for option disambiguation"
  partial_fixpoint

/-- GetTemporalOffsetOption. -/
def temporalOffsetOption (options : Value) (fallback : Temporal.OffsetOption) :
    EvalM Temporal.OffsetOption := do
  match ← temporalStringOption options "offset" with
  | none => pure fallback
  | some name =>
    match Temporal.OffsetOption.ofName? name with
    | some choice => pure choice
    | none => throwJsError .rangeError "Invalid value for option offset"
  partial_fixpoint

/-- GetTemporalShowOffsetOption: `false` is ~never~. -/
def temporalShowOffsetOption (options : Value) : EvalM Bool := do
  match ← temporalStringOption options "offset" with
  | none => pure true
  | some name =>
    if name == "auto" then pure true
    else if name == "never" then pure false
    else throwJsError .rangeError "Invalid value for option offset"
  partial_fixpoint

/-- GetTemporalShowTimeZoneNameOption. -/
def temporalShowTimeZoneOption (options : Value) : EvalM Temporal.ShowTimeZone := do
  match ← temporalStringOption options "timeZoneName" with
  | none => pure .auto
  | some name =>
    if name == "auto" then pure .auto
    else if name == "never" then pure .never
    else if name == "critical" then pure .critical
    else throwJsError .rangeError "Invalid value for option timeZoneName"
  partial_fixpoint

/-- ToTemporalZonedDateTime, as the exact time and the zone. A property
bag must name a `timeZone`; a string must carry a time zone annotation,
and its offset, when it states one only to the minute, also matches a
zone offset that rounds to it. The options are read after the item is
understood, and not at all when it is the wrong type. -/
def toTemporalZonedDateTime (item : Value) (options : Value) :
    EvalM (Int × Temporal.TimeZone) := do
  match item with
  | .obj r =>
    match (← readObj r).kind with
    | .temporal (.zonedDateTime ns timeZone) => do
      let resolved ← temporalOptionsObject options
      temporalDisambiguationOption resolved
      let _ ← temporalOffsetOption resolved .reject
      let _ ← temporalOverflowOption resolved
      pure (ns, timeZone)
    | _ => do
      temporalCalendarOf item
      let fields ← prepareRequiredTemporalFields item ["timeZone"] relativeToFieldNames {}
      let resolved ← temporalOptionsObject options
      temporalDisambiguationOption resolved
      let offsetOption ← temporalOffsetOption resolved .reject
      let overflow ← temporalOverflowOption resolved
      match fields.timeZone, Temporal.interpretDateTimeFields fields.date fields.time overflow with
      | some timeZone, .ok dt => do
        pure (← interpretZonedDateTime dt.date (some dt.time) fields.offset false false timeZone
          offsetOption, timeZone)
      | _, .error e => throwFieldError e
      | none, _ => throwJsError .typeError "A required Temporal field is missing"
  | .prim (.str s) =>
    let text := s.toStringLossy
    let refuse : EvalM (Int × Temporal.TimeZone) :=
      throwJsError .rangeError s!"Invalid ISO 8601 string: {text}"
    match Temporal.parseIsoDateTime text.toList [.dateTime true] with
    | none => refuse
    | some record => do
      let annotation := record.timeZone.annotation.getD ""
      let timeZone ← match Temporal.TimeZone.ofString? annotation with
        | some timeZone => pure timeZone
        | none => throwJsError .rangeError s!"Invalid time zone: {annotation}"
      let calendar := record.calendar.getD "iso8601"
      if (Temporal.canonicalizeCalendar calendar).isNone then
        throwJsError .rangeError s!"Invalid calendar: {calendar}"
      let resolved ← temporalOptionsObject options
      temporalDisambiguationOption resolved
      let offsetOption ← temporalOffsetOption resolved .reject
      let _ ← temporalOverflowOption resolved
      match record.year with
      | some year => do
        pure (← interpretZonedDateTime { year, month := record.month, day := record.day }
          record.time record.timeZone.offset record.timeZone.z
          (offsetMatchesMinutes record.timeZone.offset) timeZone offsetOption, timeZone)
      | none => refuse
  | _ => throwJsError .typeError s!"Cannot convert {formatValue item} to a Temporal.ZonedDateTime"
  partial_fixpoint

/-- `Temporal.ZonedDateTime.prototype.toString`. -/
def zonedDateTimeToString (epochNs : Int) (timeZone : Temporal.TimeZone) (arg : Value) :
    EvalM Value := do
  let options ← temporalOptionsObject arg
  let showCalendar ← temporalShowCalendarOption options
  let digits ← temporalFractionalSecondDigitsOption options
  let showOffset ← temporalShowOffsetOption options
  let mode ← temporalRoundingModeOption options .trunc
  let smallestUnit ← temporalUnitOption options "smallestUnit" false
  let showTimeZone ← temporalShowTimeZoneOption options
  if !smallestUnit.validIn .time || smallestUnit == .unit .hour then
    throwJsError .rangeError "Invalid value for option smallestUnit"
  else
    let p := secondsPrecision smallestUnit digits
    pure (temporalString (Temporal.formatZonedDateTime epochNs timeZone p.precision showCalendar
      showTimeZone showOffset p.increment p.unit mode))
  partial_fixpoint

/-- AddDurationToZonedDateTime. -/
def zonedDateTimeAdd (epochNs : Int) (timeZone : Temporal.TimeZone) (subtract : Bool)
    (args : List Value) : EvalM Value := do
  let duration ← toTemporalDuration (argAt args 0)
  let duration := if subtract then duration.negated else duration
  let overflow ← temporalOverflowOption (← temporalOptionsObject (argAt args 1))
  match Temporal.addZonedDateTime? epochNs timeZone duration.toInternal overflow with
  | some result => createZonedDateTime result timeZone
  | none => throwJsError .rangeError "Invalid epoch nanoseconds"
  partial_fixpoint

/-- DifferenceTemporalZonedDateTime. A time `largestUnit` is a difference
of exact times, whatever the zones; a date one needs both in the same
zone, since a day is the zone's. -/
def zonedDateTimeDifference (since : Bool) (epochNs : Int) (timeZone : Temporal.TimeZone)
    (args : List Value) : EvalM Value := do
  let (other, otherZone) ← toTemporalZonedDateTime (argAt args 0) undefValue
  let options ← temporalOptionsObject (argAt args 1)
  let settings ← temporalDifferenceSettings since options .dateTime [] .nanosecond .hour
  let answer (d : Option Temporal.Duration) : EvalM Value :=
    createDurationChecked (d.map fun d => if since then d.negated else d)
  if !settings.largestUnit.isDate then
    answer ((Temporal.differenceInstant epochNs other settings.roundingIncrement
      settings.smallestUnit settings.roundingMode).toDuration settings.largestUnit)
  else if timeZone != otherZone then
    throwJsError .rangeError
      "A difference in days or larger units needs both date-times in the same time zone"
  else if epochNs == other then createDuration {}
  else
    answer ((Temporal.differenceZonedDateTimeWithRounding epochNs other timeZone
      settings.largestUnit settings.roundingIncrement settings.smallestUnit
      settings.roundingMode).bind (·.toDuration .hour))
  partial_fixpoint

/-- `Temporal.ZonedDateTime.prototype.round`: a time unit, or the day, of
which the only increment is one. -/
def zonedDateTimeRound (epochNs : Int) (timeZone : Temporal.TimeZone) (arg : Value) :
    EvalM Value := do
  let roundTo ← temporalRoundToOptions "smallestUnit" arg
  let increment ← temporalRoundingIncrementOption roundTo
  let mode ← temporalRoundingModeOption roundTo .halfExpand
  let smallestUnit ← temporalUnitOption roundTo "smallestUnit" true
  let refuse : EvalM Value := throwJsError .rangeError "Invalid rounding options"
  let rounded (unit : Temporal.TimeUnit) : EvalM Value :=
    createZonedDateTimeChecked (Temporal.roundZonedDateTime? epochNs timeZone increment unit mode)
      timeZone
  match smallestUnit with
  | .unit .day => if !validRoundingIncrement increment 1 true then refuse else rounded .day
  | .unit unit =>
    match unit.maximumRoundingIncrement with
    | some maximum =>
      if unit.isDate || !validRoundingIncrement increment maximum false then refuse
      else rounded unit
    | none => refuse
  | _ => refuse
  partial_fixpoint

/-- `Temporal.ZonedDateTime.prototype.with`: the wall-clock fields and the
offset, each replaced where the argument names it, read back in the same
zone. The offset is preferred, not required, unless the option says so. -/
def zonedDateTimeWith (epochNs : Int) (timeZone : Temporal.TimeZone) (args : List Value) :
    EvalM Value := do
  let like := argAt args 0
  requirePartialTemporalObject like
  let dt := timeZone.isoDateTimeFor epochNs
  let partialFields ← prepareTemporalFields like zonedDateTimeWithFieldNames {}
  if !partialFields.any then
    throwJsError .typeError s!"Cannot convert {formatValue like} to a Temporal.ZonedDateTime"
  else
    let fields := Temporal.CalendarFields.merge (dt.date.toFields .date) partialFields.date
    let time := timeWithAll dt.time partialFields.timeFields
    let resolved ← temporalOptionsObject (argAt args 1)
    temporalDisambiguationOption resolved
    let offsetOption ← temporalOffsetOption resolved .prefer
    let overflow ← temporalOverflowOption resolved
    match Temporal.interpretDateTimeFields fields time overflow with
    | .error e => throwFieldError e
    | .ok result =>
      let offsetNs := (partialFields.offset.bind (Temporal.parseUtcOffset? ·)).getD
        timeZone.offsetNanoseconds
      match Temporal.interpretIsoDateTimeOffset result.date (some result.time) .option offsetNs
          timeZone offsetOption false with
      | .ok ns => createZonedDateTime ns timeZone
      | .error e => throwZonedError e
  partial_fixpoint

/-- `Temporal.ZonedDateTime`'s members. The constructor's arm is the call
without `new`; `constructTemporal` is the one with. No zone here has a
transition, so `getTimeZoneTransition` validates its argument and answers
`null`. -/
def callZonedDateTimeNative (f : ZonedDateTimeFn) (thisArg : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .ctor => throwJsError .typeError "Constructor Temporal.ZonedDateTime requires 'new'"
  | .«from» => do
    let (ns, timeZone) ← toTemporalZonedDateTime (argAt args 0) (argAt args 1)
    createZonedDateTime ns timeZone
  | .compare => do
    let (one, _) ← toTemporalZonedDateTime (argAt args 0) undefValue
    let (two, _) ← toTemporalZonedDateTime (argAt args 1) undefValue
    pure (Value.ofInt (Temporal.compareEpochNanoseconds one two))
  | .getTimeZoneId => do
    pure (temporalString (← thisZonedDateTime "timeZoneId" thisArg).2.id)
  | .getEpochMilliseconds => do
    let (ns, _) ← thisZonedDateTime "epochMilliseconds" thisArg
    pure (Value.ofInt (Temporal.epochMilliseconds ns))
  | .getEpochNanoseconds => do
    pure (.prim (.bigint (← thisZonedDateTime "epochNanoseconds" thisArg).1))
  | .getHoursInDay => do
    let (ns, timeZone) ← thisZonedDateTime "hoursInDay" thisArg
    match Temporal.dayLengthNanoseconds? timeZone ns with
    | some length => pure (Value.ofInt (length / 3600000000000))
    | none => throwJsError .rangeError "Invalid epoch nanoseconds"
  | .getOffsetNanoseconds => do
    pure (Value.ofInt (← thisZonedDateTime "offsetNanoseconds" thisArg).2.offsetNanoseconds)
  | .getOffset => do
    let (_, timeZone) ← thisZonedDateTime "offset" thisArg
    pure (temporalString (Temporal.formatUtcOffsetNanoseconds timeZone.offsetNanoseconds))
  | .«with» => do
    let (ns, timeZone) ← thisZonedDateTime "with" thisArg
    zonedDateTimeWith ns timeZone args
  | .add => do
    let (ns, timeZone) ← thisZonedDateTime "add" thisArg
    zonedDateTimeAdd ns timeZone false args
  | .subtract => do
    let (ns, timeZone) ← thisZonedDateTime "subtract" thisArg
    zonedDateTimeAdd ns timeZone true args
  | .until => do
    let (ns, timeZone) ← thisZonedDateTime "until" thisArg
    zonedDateTimeDifference false ns timeZone args
  | .since => do
    let (ns, timeZone) ← thisZonedDateTime "since" thisArg
    zonedDateTimeDifference true ns timeZone args
  | .«round» => do
    let (ns, timeZone) ← thisZonedDateTime "round" thisArg
    zonedDateTimeRound ns timeZone (argAt args 0)
  | .withPlainTime => do
    let (ns, timeZone) ← thisZonedDateTime "withPlainTime" thisArg
    let date := (timeZone.isoDateTimeFor ns).date
    match argAt args 0 with
    | .prim .undef => createZonedDateTimeChecked (timeZone.startOfDay? date) timeZone
    | like => do
      let time ← toTemporalTime like undefValue
      createZonedDateTimeChecked (timeZone.epochNanosecondsFor? { date, time }) timeZone
  | .withTimeZone => do
    let (ns, _) ← thisZonedDateTime "withTimeZone" thisArg
    createZonedDateTime ns (← toTemporalTimeZone (argAt args 0))
  | .withCalendar => do
    let (ns, timeZone) ← thisZonedDateTime "withCalendar" thisArg
    toTemporalCalendarIdentifier (argAt args 0)
    createZonedDateTime ns timeZone
  | .equals => do
    let (ns, timeZone) ← thisZonedDateTime "equals" thisArg
    let (other, otherZone) ← toTemporalZonedDateTime (argAt args 0) undefValue
    pure (.prim (.bool (ns == other && timeZone == otherZone)))
  | .«toString» => do
    let (ns, timeZone) ← thisZonedDateTime "toString" thisArg
    zonedDateTimeToString ns timeZone (argAt args 0)
  | .toLocaleString => do
    let (ns, timeZone) ← thisZonedDateTime "toLocaleString" thisArg
    pure (temporalString (Temporal.formatZonedDateTime ns timeZone .auto .auto .auto true))
  | .toJSON => do
    let (ns, timeZone) ← thisZonedDateTime "toJSON" thisArg
    pure (temporalString (Temporal.formatZonedDateTime ns timeZone .auto .auto .auto true))
  | .valueOf =>
    throwJsError .typeError "Cannot convert a Temporal.ZonedDateTime to a primitive value"
  | .startOfDay => do
    let (ns, timeZone) ← thisZonedDateTime "startOfDay" thisArg
    createZonedDateTimeChecked (timeZone.startOfDay? (timeZone.isoDateTimeFor ns).date) timeZone
  | .getTimeZoneTransition => do
    let _ ← thisZonedDateTime "getTimeZoneTransition" thisArg
    let param ← temporalRoundToOptions "direction" (argAt args 0)
    match ← temporalStringOption param "direction" with
    | none => throwJsError .rangeError "direction is required"
    | some name =>
      if name == "next" || name == "previous" then pure (.prim .null)
      else throwJsError .rangeError "Invalid value for option direction"
  | .toInstant => do createInstant (← thisZonedDateTime "toInstant" thisArg).1
  | .toPlainDate => do
    let (ns, timeZone) ← thisZonedDateTime "toPlainDate" thisArg
    createTemporal plainDateProtoRef (.plainDate (timeZone.isoDateTimeFor ns).date)
  | .toPlainTime => do
    let (ns, timeZone) ← thisZonedDateTime "toPlainTime" thisArg
    createPlainTime (timeZone.isoDateTimeFor ns).time
  | .toPlainDateTime => do
    let (ns, timeZone) ← thisZonedDateTime "toPlainDateTime" thisArg
    createTemporal plainDateTimeProtoRef (.plainDateTime (timeZone.isoDateTimeFor ns))
  -- What is left is the accessors a date-time has, read off the wall-clock
  -- date and time in the zone.
  | getter => do
    let (ns, timeZone) ← thisZonedDateTime getter.name thisArg
    let dt := timeZone.isoDateTimeFor ns
    pure (temporalFieldValue getter.name dt.date dt.time)
  partial_fixpoint

/-- A `Temporal` member called. One arm per class, each its own
definition, for the reason `callStringNative` is one. -/
def callTemporalNative (f : TemporalFn) (thisArg : Value) (args : List Value) : EvalM Value :=
  match f with
  | .plainTime g => callPlainTimeNative g thisArg args
  | .duration g => callDurationNative g thisArg args
  | .plainDate g => callPlainDateNative g thisArg args
  | .plainDateTime g => callPlainDateTimeNative g thisArg args
  | .plainYearMonth g => callPlainYearMonthNative g thisArg args
  | .plainMonthDay g => callPlainMonthDayNative g thisArg args
  | .instant g => callInstantNative g thisArg args
  | .zonedDateTime g => callZonedDateTimeNative g thisArg args
  | .now g => callNowNative g args
  partial_fixpoint

/-- A `Temporal` constructor's `[[Construct]]`. The arguments are
converted and the record validated *before* the prototype is read off
NewTarget, which is the order CreateTemporalTime and
CreateTemporalDuration have and what a NewTarget with a `prototype`
getter observes. -/
def constructTemporal (f : TemporalFn) (newTarget : Value) (args : List Value) :
    EvalM Value :=
  match f with
  | .plainTime .ctor => do
    let xs ← temporalCtorArgs false (args.take 6)
    let t : Temporal.IsoTime :=
      { hour := xs.getD 0 0, minute := xs.getD 1 0, second := xs.getD 2 0,
        millisecond := xs.getD 3 0, microsecond := xs.getD 4 0, nanosecond := xs.getD 5 0 }
    if !t.isValid then throwJsError .rangeError "Invalid time"
    else
      let r ← allocFromConstructor newTarget plainTimeProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.plainTime t) })
      pure (.obj r)
  | .duration .ctor => do
    let xs ← temporalCtorArgs true (args.take 10)
    match (durationOfList xs).mk? with
    | none => throwJsError .rangeError "Invalid duration"
    | some d =>
      let r ← allocFromConstructor newTarget durationProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.duration d) })
      pure (.obj r)
  | .plainDate .ctor => do
    -- No default: an absent year, month, or day is ToNumber of `undefined`.
    let y ← toIntegerWithTruncation (argAt args 0)
    let m ← toIntegerWithTruncation (argAt args 1)
    let d ← toIntegerWithTruncation (argAt args 2)
    temporalCtorCalendar (argAt args 3)
    let date : Temporal.IsoDate := { year := y, month := m, day := d }
    if !date.isValid || !date.withinLimits then throwJsError .rangeError "Invalid date"
    else
      let r ← allocFromConstructor newTarget plainDateProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.plainDate date) })
      pure (.obj r)
  | .plainDateTime .ctor => do
    let y ← toIntegerWithTruncation (argAt args 0)
    let m ← toIntegerWithTruncation (argAt args 1)
    let d ← toIntegerWithTruncation (argAt args 2)
    -- The time's six, unlike the date's three, default to zero.
    let xs ← temporalCtorArgs false ((args.drop 3).take 6)
    temporalCtorCalendar (argAt args 9)
    let date : Temporal.IsoDate := { year := y, month := m, day := d }
    let time : Temporal.IsoTime :=
      { hour := xs.getD 0 0, minute := xs.getD 1 0, second := xs.getD 2 0,
        millisecond := xs.getD 3 0, microsecond := xs.getD 4 0, nanosecond := xs.getD 5 0 }
    let dt : Temporal.IsoDateTime := { date, time }
    if !date.isValid then throwJsError .rangeError "Invalid date"
    else if !time.isValid then throwJsError .rangeError "Invalid time"
    else if !dt.withinLimits then throwJsError .rangeError "Invalid date"
    else
      let r ← allocFromConstructor newTarget plainDateTimeProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.plainDateTime dt) })
      pure (.obj r)
  | .plainYearMonth .ctor => do
    let y ← toIntegerWithTruncation (argAt args 0)
    let m ← toIntegerWithTruncation (argAt args 1)
    temporalCtorCalendar (argAt args 2)
    -- The reference day is read last, and is the first when absent.
    let day ← match argAt args 3 with
      | .prim .undef => pure 1
      | v => toIntegerWithTruncation v
    let date : Temporal.IsoDate := { year := y, month := m, day }
    if !date.isValid || !Temporal.yearMonthWithinLimits y m then
      throwJsError .rangeError "Invalid date"
    else
      let r ← allocFromConstructor newTarget plainYearMonthProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.plainYearMonth date) })
      pure (.obj r)
  | .plainMonthDay .ctor => do
    let m ← toIntegerWithTruncation (argAt args 0)
    let d ← toIntegerWithTruncation (argAt args 1)
    temporalCtorCalendar (argAt args 2)
    -- The reference year is read last, and is 1972 when absent: the first
    -- leap year after the epoch, so that February 29 has a year to be in.
    let year ← match argAt args 3 with
      | .prim .undef => pure 1972
      | v => toIntegerWithTruncation v
    let date : Temporal.IsoDate := { year, month := m, day := d }
    if !date.isValid || !date.withinLimits then throwJsError .rangeError "Invalid date"
    else
      let r ← allocFromConstructor newTarget plainMonthDayProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.plainMonthDay date) })
      pure (.obj r)
  | .instant .ctor => do
    let ns ← toBigIntValue (argAt args 0)
    if !Temporal.isValidEpochNanoseconds ns then
      throwJsError .rangeError "Invalid epoch nanoseconds"
    else
      let r ← allocFromConstructor newTarget instantProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.instant ns) })
      pure (.obj r)
  | .zonedDateTime .ctor => do
    let ns ← toBigIntValue (argAt args 0)
    if !Temporal.isValidEpochNanoseconds ns then
      throwJsError .rangeError "Invalid epoch nanoseconds"
    else
      -- An identifier, not an ISO 8601 string: ParseTimeZoneIdentifier.
      let timeZone ← match argAt args 1 with
        | .prim (.str s) =>
          match Temporal.TimeZone.ofIdentifier? s.toStringLossy with
          | some timeZone => pure timeZone
          | none => throwJsError .rangeError s!"Invalid time zone: {s.toStringLossy}"
        | v => throwJsError .typeError s!"Cannot convert {formatValue v} to a time zone"
      temporalCtorCalendar (argAt args 2)
      let r ← allocFromConstructor newTarget zonedDateTimeProtoRef
      modifyObj r (fun o => { o with kind := .temporal (.zonedDateTime ns timeZone) })
      pure (.obj r)
  | _ => throwJsError .typeError "not a constructor"
  partial_fixpoint

end


/-- Run a whole script from the realm's global environment. The script
body is a block like any other, so it is instantiated first — on top of
`globalEnv`, which is where `Error` and its subclasses are bound.

GlobalDeclarationInstantiation (16.1.7) puts the `var`s in ahead of that,
skipping every name the global environment already has: `var Error;` at
top level leaves `Error` where it was, and `var print = 1;` writes the
existing binding rather than shadowing it with `undefined`. -/
def evalProgram (p : Program) : EvalM (Option Value) := do
  let hoisted ← hoistVars globalEnv (globalEnv.map (·.1)) (varNames p)
  let env ← instantiateBlock hoisted p
  evalStmts env p none

/-- A script's run, heap and all: `none` is divergence, `.error` an
uncaught abrupt completion, `.ok` the completion value (`none` when no
statement produced one). The binary reads this, because reporting an
uncaught error means following the reference it threw. -/
def runScript (p : Program) : Option (Except Completion (Option Value) × Heap) :=
  ((evalProgram p).run).run Heap.initial

/-- `runScript` with the host's clock in place of the default one: the
same run wherever `Temporal.Now` is not read. -/
def runScriptAt (clock : Clock) (p : Program) :
    Option (Except Completion (Option Value) × Heap) :=
  ((evalProgram p).run).run { Heap.initial with clock }

/-- A script's outcome with the heap dropped, which is what a proof
states: a theorem about a program should say what it answers, not what
realm it answered in. -/
def runProgram (p : Program) : Option (Except Completion (Option Value)) :=
  (runScript p).map (·.1)

/-- A thrown object's own ToString, for the report. This is
`Error.prototype.toString` for an `Error`, and the harness's own
`Test262Error.prototype.toString` for a `Test262Error` — which is not an
`Error` subclass at all, so reading the chain would miss it. test262
identifies the class of an uncaught error by name, and the name is what
this line carries. A primitive has no `toString` to run, and an object
with none of its own — every plain object until `Object.prototype`
grows one (lakatos-ts/lakatos#389) — ends abruptly here; both answer `none` and fall back
to the printed form. -/
def thrownSummary (v : Value) : EvalM (Option String) := do
  match v with
  | .obj _ =>
    match ← attempt (toStringValue v) with
    | .ok s => pure (some s.toStringLossy)
    | .error _ => pure none
  | _ => pure none

/-- How the binary names a thrown value: the object's own ToString —
`<name>: <message>` for an Error — and its printed form for anything
else, since a script may `throw 1`. The summary is computed in the heap
the throw came out with, since that is where the object is. A `toString`
that itself ends abruptly falls back to the printed form rather than
replacing one uncaught throw with another. -/
def describeThrown (h : Heap) (v : Value) : String :=
  match ((thrownSummary v).run).run h with
  | some (.ok (some s), _) => s
  | _ => formatValue v

/-- What `print` wrote, in order: `%PrintLog%`'s index properties `0 …
length - 1`, the strings among them. The binary reads this after the run
and writes one line per entry. -/
def Heap.printedLines (h : Heap) : List String :=
  match h.objects[printLogRef]? with
  | none => []
  | some o =>
    match o.kind with
    | .array len _ =>
      (List.range len).filterMap fun i =>
        match o.getOwn (Key.str (toString i)) with
        | some (.prim (.str s)) => some s.toStringLossy
        | _ => none
    | _ => []

end Tarski

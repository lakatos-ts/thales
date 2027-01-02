import Tarski.Realm

/-! The realm's literal against the realm's constants.

`Heap.initial` is written out by hand, and every reference into it —
`ErrorKind.protoRef`, `ctorRef`, `errorToStringRef`, `cellRef`, and the
`Object`, `Array`, and `String` references — is a constant written out
beside it. Nothing makes the two agree except this
file: a prototype moved without its constant, or a constructor pointing
at the wrong `prototype`, would be a realm that is quietly wrong
everywhere rather than a build that fails. So each case below reads one
of the layout's claims back out of the literal by its constant. -/

open Tarski

/-! ## The shape -/

#guard Heap.initial.cells.size == 43
#guard Heap.initial.objects.size == 476

/-! ## Each kind's prototype

`name` and `message` are what `Error.prototype.toString` reads, and
`constructor` is what points back; the `[[Prototype]]` link is what makes
`new TypeError("t") instanceof Error` true. -/

private def protoOf (k : ErrorKind) : Option Obj := Heap.initial.readObj k.protoRef

#guard ErrorKind.all.all fun k =>
  match protoOf k with
  | none => false
  | some o =>
    o.getOwn "name" == some (.prim (.str k.name))
      && o.getOwn "message" == some (.prim (.str ""))
      && o.getOwn "constructor" == some (.obj k.ctorRef)
      && o.proto == (if k == .error then some objectProtoRef else some ErrorKind.error.protoRef)

-- `Error.prototype` is the one that carries `toString`; the subclasses
-- inherit it.
#guard (protoOf .error).bind (fun o => o.getOwn "toString") == some (.obj errorToStringRef)
#guard (protoOf .typeError).bind (fun o => o.getOwn "toString") == none

/-! ## Each kind's constructor

`Obj` has no `DecidableEq` — a `Closure` holds syntax — so `callable` is
matched rather than compared. -/

private def ctorOf (k : ErrorKind) : Option Obj := Heap.initial.readObj k.ctorRef

#guard ErrorKind.all.all fun k =>
  match ctorOf k with
  | none => false
  | some o =>
    o.getOwn "prototype" == some (.obj k.protoRef)
      && o.proto == (if k == .error then some functionProtoRef else some ErrorKind.error.ctorRef)
      && (match o.callable with
          | some (.native (.errorCtor k')) => k' == k
          | _ => false)

/-! ## The global bindings

Each constructor is bound under its own `name`, in a cell holding the
constructor object. -/

#guard ErrorKind.all.all fun k =>
  Env.lookup globalEnv k.name == some k.cellRef
    && (match Heap.initial.read k.cellRef with
        | some c => c.value == some (.obj k.ctorRef)
        | none => false)

#guard globalEnv.length == 29

/-! ## `Error.prototype.toString` -/

#guard match Heap.initial.readObj errorToStringRef with
  | some { callable := some (.native .errorToString), .. } => true
  | _ => false

/-! ## `Object.prototype` and `Object`

`Object.prototype` carries the whole of 20.1.3 but `__proto__` (#41)
and `@@toStringTag` (lakatos-ts/lakatos#392); `Object` carries the whole of 20.1.2 but
`getOwnPropertySymbols` (lakatos-ts/lakatos#392). -/

#guard match Heap.initial.readObj objectProtoRef with
  | some o =>
    o.proto == none
      && o.getOwn "constructor" == some (.obj objectCtorRef)
      && o.getOwn "hasOwnProperty" == some (.obj objectHasOwnPropertyRef)
      && o.getOwn "toString" == some (.obj objectProtoToStringRef)
      && o.getOwn "valueOf" == some (.obj objectProtoValueOfRef)
      && o.getOwn "toLocaleString" == some (.obj objectProtoToLocaleStringRef)
      && o.getOwn "isPrototypeOf" == some (.obj objectProtoIsPrototypeOfRef)
      && o.getOwn "propertyIsEnumerable" == some (.obj objectProtoPropertyIsEnumerableRef)
      && o.getOwn "__proto__" == none
      && o.kind == .ordinary
  | none => false

private def objectStatics : List (String × Ref) :=
  [ ("assign", objectAssignRef),
    ("create", objectCreateRef),
    ("defineProperties", objectDefinePropertiesRef),
    ("defineProperty", objectDefinePropertyRef),
    ("entries", objectEntriesRef),
    ("freeze", objectFreezeRef),
    ("fromEntries", objectFromEntriesRef),
    ("getOwnPropertyDescriptor", objectGetOwnPropertyDescriptorRef),
    ("getOwnPropertyDescriptors", objectGetOwnPropertyDescriptorsRef),
    ("getOwnPropertyNames", objectGetOwnPropertyNamesRef),
    ("getPrototypeOf", objectGetPrototypeOfRef),
    ("groupBy", objectGroupByRef),
    ("hasOwn", objectHasOwnRef),
    ("is", objectIsRef),
    ("isExtensible", objectIsExtensibleRef),
    ("isFrozen", objectIsFrozenRef),
    ("isSealed", objectIsSealedRef),
    ("keys", objectKeysRef),
    ("preventExtensions", objectPreventExtensionsRef),
    ("seal", objectSealRef),
    ("setPrototypeOf", objectSetPrototypeOfRef),
    ("values", objectValuesRef) ]

#guard match Heap.initial.readObj objectCtorRef with
  | some o =>
    o.getOwn "prototype" == some (.obj objectProtoRef)
      && objectStatics.all (fun p => o.getOwn p.1 == some (.obj p.2))
      && (match o.callable with
          | some (.native .objectCtor) => true
          | _ => false)
  | none => false

/-! ## `Function.prototype` and `Function`

`Function.prototype` is itself a function — 20.2.3 makes it callable and
has it answer `undefined` — and it is the one function object whose
`[[Prototype]]` is `Object.prototype` rather than itself. Its `name` is
the empty string. -/

#guard match Heap.initial.readObj functionProtoRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.getOwn "name" == some (.prim (.str ""))
      && o.getOwn "length" == some (Value.ofNat 0)
      && o.getOwn "constructor" == some (.obj functionCtorRef)
      && o.getOwn "call" == some (.obj functionCallRef)
      && o.getOwn "apply" == some (.obj functionApplyRef)
      && o.getOwn "bind" == some (.obj functionBindRef)
      && o.getOwn "toString" == some (.obj functionToStringRef)
      && o.getOwn "prototype" == none
      && (match o.callable with
          | some (.native .functionProto) => true
          | _ => false)
  | none => false

#guard match Heap.initial.readObj functionCtorRef with
  | some o =>
    o.proto == some functionProtoRef
      && o.getOwn "prototype" == some (.obj functionProtoRef)
      && o.getOwn "name" == some (.prim (.str "Function"))
      && (match o.callable with
          | some (.native .functionCtor) => true
          | _ => false)
  | none => false

#guard Env.lookup globalEnv "Function" == some functionCellRef
#guard (Heap.initial.read functionCellRef).bind (·.value) == some (.obj functionCtorRef)

/-! ## Every function object links to `Function.prototype`

That is what `f.call`, `f.bind`, and `(function () {}) instanceof
Function` all read through. The one exception is `Function.prototype`
itself, whose own `[[Prototype]]` is `Object.prototype`; the `Error`
subclass constructors link to `Error`, which links to
`Function.prototype` in its turn. -/

#guard (List.range Heap.initial.objects.size).all fun r =>
  match Heap.initial.readObj r with
  | some o =>
    if o.callable.isNone then true
    else if r == functionProtoRef then o.proto == some objectProtoRef
    else o.proto.isSome
  | none => false

#guard (List.range Heap.initial.objects.size).all fun r =>
  match Heap.initial.readObj r with
  | some o =>
    if o.callable.isNone || r == functionProtoRef then true
    else
      -- Either linked straight to `Function.prototype`, or — for the six
      -- `Error` subclass constructors — to `Error`, which is.
      o.proto == some functionProtoRef || o.proto == some ErrorKind.error.ctorRef
  | none => false

/-! ## Property attributes

Every built-in function has a non-writable, non-enumerable,
configurable `length` and `name`, in that order (17.1), `%ThrowTypeError%`'s
alone being non-configurable (10.2.4.1); a method is
writable and configurable but never enumerable; a constructor's
`prototype` and every `Number` and `Math` constant have no attribute at
all. -/

#guard (List.range Heap.initial.objects.size).all fun r =>
  match Heap.initial.readObj r with
  | some o =>
    if o.callable.isNone then true
    else
      match o.properties with
      | ("length", lp) :: ("name", np) :: _ =>
        -- `%ThrowTypeError%` is the exception 10.2.4.1 makes: both of
        -- its own properties are non-configurable too, so a script that
        -- reaches it through `arguments.callee` cannot redefine either.
        [lp, np].all fun p =>
          !p.enumerable && p.configurable == (r != throwTypeErrorRef)
            && p.writable? == some false
      | _ => false
  | none => false

/-! ## Extensibility

`%ThrowTypeError%` is the one intrinsic whose `[[Extensible]]` slot is
`false` (10.2.4.1), which with its two non-configurable, non-writable
properties makes it frozen. Every other object of the realm is
extensible. -/

#guard (List.range Heap.initial.objects.size).all fun r =>
  match Heap.initial.readObj r with
  | some o => o.extensible == (r != throwTypeErrorRef)
  | none => false

#guard match (Heap.initial.readObj numberCtorRef).bind (·.getOwnProperty "EPSILON") with
  | some p => !p.enumerable && !p.configurable && p.writable? == some false
  | none => false

#guard match (Heap.initial.readObj objectProtoRef).bind (·.getOwnProperty "hasOwnProperty") with
  | some p => !p.enumerable && p.configurable && p.writable? == some true
  | none => false

#guard match (Heap.initial.readObj ErrorKind.error.protoRef).bind (·.getOwnProperty "name") with
  | some p => !p.enumerable && p.configurable && p.writable? == some true
  | none => false

#guard match (Heap.initial.readObj objectCtorRef).bind (·.getOwnProperty "prototype") with
  | some p => !p.enumerable && !p.configurable && p.writable? == some false
  | none => false

/-! ## `[[ErrorData]]` is on the instances, not on the prototypes

`Object.prototype.toString.call(Error.prototype)` is `[object Object]`,
which is what the suite checks; `throwJsError` and the `Error`
constructors are what set the kind. -/

#guard ErrorKind.all.all fun k =>
  match Heap.initial.readObj k.protoRef with
  | some o => o.kind == .ordinary
  | none => false

#guard match Heap.initial.readObj objectHasOwnPropertyRef with
  | some { callable := some (.native .objectHasOwnProperty), .. } => true
  | _ => false

#guard match Heap.initial.readObj objectIsRef with
  | some { callable := some (.native .objectIs), .. } => true
  | _ => false

#guard match Heap.initial.readObj objectKeysRef with
  | some { callable := some (.native .objectKeys), .. } => true
  | _ => false

/-! ## `Array.prototype` and `Array`

`Array.prototype` is itself an array of length 0, which the spec is
explicit about and `Array.isArray(Array.prototype)` observes. -/

#guard match Heap.initial.readObj arrayProtoRef with
  | some o =>
    o.kind == .array 0 true
      && o.proto == some objectProtoRef
      && o.getOwn "constructor" == some (.obj arrayCtorRef)
      && o.getOwn "push" == some (.obj arrayPushRef)
      && o.getOwn "join" == some (.obj arrayJoinRef)
  | none => false

-- 23.1.3's own order, with `length` ahead of it: `length` is the array
-- exotic object's own property and `Obj.ownKeys` puts it after the index
-- keys, of which `Array.prototype` has none. `@@unscopables` (#63) is
-- the whole of what is missing, and `@@iterator` is `values` itself.
#guard (Heap.initial.readObj arrayProtoRef).map (·.ownKeys) ==
  some ([ Key.str "length",
  Key.str "at",
  Key.str "concat",
  Key.str "constructor",
  Key.str "copyWithin",
  Key.str "entries",
  Key.str "every",
  Key.str "fill",
  Key.str "filter",
  Key.str "find",
  Key.str "findIndex",
  Key.str "findLast",
  Key.str "findLastIndex",
  Key.str "flat",
  Key.str "flatMap",
  Key.str "forEach",
  Key.str "includes",
  Key.str "indexOf",
  Key.str "join",
  Key.str "keys",
  Key.str "lastIndexOf",
  Key.str "map",
  Key.str "pop",
  Key.str "push",
  Key.str "reduce",
  Key.str "reduceRight",
  Key.str "reverse",
  Key.str "shift",
  Key.str "slice",
  Key.str "some",
  Key.str "sort",
  Key.str "splice",
  Key.str "toLocaleString",
  Key.str "toReversed",
  Key.str "toSorted",
  Key.str "toSpliced",
  Key.str "toString",
  Key.str "unshift",
  Key.str "values",
  Key.str "with",
  WellKnownSymbol.iterator.key ] : List Key)

#guard match Heap.initial.readObj arrayCtorRef with
  | some o =>
    o.getOwn "prototype" == some (.obj arrayProtoRef)
      && o.getOwn "from" == some (.obj arrayFromRef)
      && o.getOwn "isArray" == some (.obj arrayIsArrayRef)
      && o.getOwn "of" == some (.obj arrayOfRef)
      && (match o.callable with
          | some (.native .arrayCtor) => true
          | _ => false)
  | none => false

/-! ## The rest of the `Array` surface

Each of the thirty-five references 23.1.2 and 23.1.3 add is its own
native, under its own name, with 17.1's `length` — the six ES2023
members among them, laid out after everything that came before. -/

#guard [ (arrayFromRef, (NativeFn.arrayFrom, "from", 1)),
         (arrayOfRef, (NativeFn.arrayOf, "of", 0)),
         (arrayAtRef, (NativeFn.arrayAt, "at", 1)),
         (arrayConcatRef, (NativeFn.arrayConcat, "concat", 1)),
         (arrayCopyWithinRef, (NativeFn.arrayCopyWithin, "copyWithin", 2)),
         (arrayEveryRef, (NativeFn.arrayEvery, "every", 1)),
         (arrayFillRef, (NativeFn.arrayFill, "fill", 1)),
         (arrayFilterRef, (NativeFn.arrayFilter, "filter", 1)),
         (arrayFindRef, (NativeFn.arrayFind, "find", 1)),
         (arrayFindIndexRef, (NativeFn.arrayFindIndex, "findIndex", 1)),
         (arrayFlatRef, (NativeFn.arrayFlat, "flat", 0)),
         (arrayFlatMapRef, (NativeFn.arrayFlatMap, "flatMap", 1)),
         (arrayForEachRef, (NativeFn.arrayForEach, "forEach", 1)),
         (arrayIncludesRef, (NativeFn.arrayIncludes, "includes", 1)),
         (arrayIndexOfRef, (NativeFn.arrayIndexOf, "indexOf", 1)),
         (arrayLastIndexOfRef, (NativeFn.arrayLastIndexOf, "lastIndexOf", 1)),
         (arrayMapRef, (NativeFn.arrayMap, "map", 1)),
         (arrayPopRef, (NativeFn.arrayPop, "pop", 0)),
         (arrayReduceRef, (NativeFn.arrayReduce, "reduce", 1)),
         (arrayReduceRightRef, (NativeFn.arrayReduceRight, "reduceRight", 1)),
         (arrayReverseRef, (NativeFn.arrayReverse, "reverse", 0)),
         (arrayShiftRef, (NativeFn.arrayShift, "shift", 0)),
         (arraySliceRef, (NativeFn.arraySlice, "slice", 2)),
         (arraySomeRef, (NativeFn.arraySome, "some", 1)),
         (arraySortRef, (NativeFn.arraySort, "sort", 1)),
         (arraySpliceRef, (NativeFn.arraySplice, "splice", 2)),
         (arrayToLocaleStringRef, (NativeFn.arrayToLocaleString, "toLocaleString", 0)),
         (arrayToStringRef, (NativeFn.arrayToString, "toString", 0)),
         (arrayUnshiftRef, (NativeFn.arrayUnshift, "unshift", 1)),
         (arrayFindLastRef, (NativeFn.arrayFindLast, "findLast", 1)),
         (arrayFindLastIndexRef, (NativeFn.arrayFindLastIndex, "findLastIndex", 1)),
         (arrayToReversedRef, (NativeFn.arrayToReversed, "toReversed", 0)),
         (arrayToSortedRef, (NativeFn.arrayToSorted, "toSorted", 1)),
         (arrayToSplicedRef, (NativeFn.arrayToSpliced, "toSpliced", 2)),
         (arrayWithRef, (NativeFn.arrayWith, "with", 2)) ].all fun p =>
  match Heap.initial.readObj p.1 with
  | some o =>
    (match o.callable with
     | some (.native n) => n == p.2.1
     | _ => false)
      && o.getOwn "name" == some (.prim (.str p.2.2.1))
      && o.getOwn "length" == some (Value.ofNat p.2.2.2)
      && o.proto == some functionProtoRef
  | none => false

#guard match Heap.initial.readObj arrayPushRef with
  | some { callable := some (.native .arrayPush), .. } => true
  | _ => false

#guard match Heap.initial.readObj arrayJoinRef with
  | some { callable := some (.native .arrayJoin), .. } => true
  | _ => false

#guard match Heap.initial.readObj arrayIsArrayRef with
  | some { callable := some (.native .arrayIsArray), .. } => true
  | _ => false

/-! ## `String`

`String` carries its `prototype` and its three statics, and
`String.prototype` is itself a String exotic object of the empty string,
as 22.1.3 has it — so `Object.prototype.toString.call(String.prototype)`
is `[object String]` and `String.prototype.length` is `0`.

The table below is the whole surface, and it is read three ways: each
member's object is at `StringFn.ref`, carries that member's `NativeFn`,
and has 17.1's `name` and `length`; and `String.prototype`'s property
list is the thirty-one prototype members **in `StringFn.all`'s order**,
after `length` and `constructor`. -/

#guard match Heap.initial.readObj stringCtorRef with
  | some o =>
    o.getOwn "prototype" == some (.obj stringProtoRef)
      && o.getOwn "fromCharCode" == some (.obj (StringFn.ref .fromCharCode))
      && o.getOwn "fromCodePoint" == some (.obj (StringFn.ref .fromCodePoint))
      && o.getOwn "raw" == some (.obj (StringFn.ref .raw))
      && (match o.callable with
          | some (.native .stringCtor) => true
          | _ => false)
  | none => false

#guard match Heap.initial.readObj stringProtoRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.kind == .string (Js.JsString.ofString "")
      && o.getOwnProperty "length" == some (Property.constant (Value.ofNat 0))
      && o.getOwn "constructor" == some (.obj stringCtorRef)
  | none => false

/-- Every `String` member: its constructor, its `name`, and 17.1's
`length`. -/
private def stringMembers : List (StringFn × String × Nat) :=
  [
    (.fromCharCode, "fromCharCode", 1),
    (.fromCodePoint, "fromCodePoint", 1),
    (.raw, "raw", 1),
    (.at, "at", 1),
    (.charAt, "charAt", 1),
    (.charCodeAt, "charCodeAt", 1),
    (.codePointAt, "codePointAt", 1),
    (.concat, "concat", 1),
    (.endsWith, "endsWith", 1),
    (.includes, "includes", 1),
    (.indexOf, "indexOf", 1),
    (.isWellFormed, "isWellFormed", 0),
    (.lastIndexOf, "lastIndexOf", 1),
    (.localeCompare, "localeCompare", 1),
    (.normalize, "normalize", 0),
    (.padEnd, "padEnd", 1),
    (.padStart, "padStart", 1),
    (.«repeat», "repeat", 1),
    (.replace, "replace", 2),
    (.replaceAll, "replaceAll", 2),
    (.slice, "slice", 2),
    (.split, "split", 2),
    (.startsWith, "startsWith", 1),
    (.substring, "substring", 2),
    (.toLocaleLowerCase, "toLocaleLowerCase", 0),
    (.toLocaleUpperCase, "toLocaleUpperCase", 0),
    (.toLowerCase, "toLowerCase", 0),
    (.«toString», "toString", 0),
    (.«toUpperCase», "toUpperCase", 0),
    (.toWellFormed, "toWellFormed", 0),
    (.trim, "trim", 0),
    (.trimEnd, "trimEnd", 0),
    (.trimStart, "trimStart", 0),
    (.valueOf, "valueOf", 0) ]

-- The table is `StringFn.all`, in order: nothing is missing and nothing
-- is there twice.
#guard stringMembers.map (·.1) == StringFn.all

-- Each member's object is at its reference, with its native and 17.1's
-- shape.
#guard stringMembers.all fun m =>
  match Heap.initial.readObj (StringFn.ref m.1) with
  | some o =>
    (match o.callable with
     | some (.native (.string g)) => g == m.1
     | _ => false)
      && o.proto == some functionProtoRef
      && o.getOwn "name" == some (.prim (.str m.2.1))
      && o.getOwn "length" == some (Value.ofNat m.2.2)
  | none => false

-- `String.prototype`'s property list is `length`, `constructor`, the
-- thirty-one methods in `StringFn.all`'s order, and then `@@iterator`,
-- which is a symbol key and so last (`Obj.ownKeys`).
#guard match Heap.initial.readObj stringProtoRef with
  | some o =>
    o.properties.map (·.1)
      == ("length" :: "constructor" :: (stringMembers.drop 3).map (·.2.1)).map Key.str
        ++ [WellKnownSymbol.iterator.key]
  | none => false

-- The regex-taking members, the iterator, and Annex B are *not* here:
-- each is out of scope and a call of one is `not a function`.
#guard match Heap.initial.readObj stringProtoRef with
  | some o =>
    ["match", "matchAll", "search", "substr", "trimLeft", "trimRight", "anchor"].all
      (fun k => o.getOwn k == none)
  | none => false

/-! ## The `Object`, `Array`, and `String` global bindings -/

#guard Env.lookup globalEnv "Object" == some objectCellRef
#guard Env.lookup globalEnv "Array" == some arrayCellRef
#guard Env.lookup globalEnv "String" == some stringCellRef

#guard (Heap.initial.read objectCellRef).bind (·.value) == some (.obj objectCtorRef)
#guard (Heap.initial.read arrayCellRef).bind (·.value) == some (.obj arrayCtorRef)
#guard (Heap.initial.read stringCellRef).bind (·.value) == some (.obj stringCtorRef)

/-! ## The host bindings

`print` and `$262` are what test262 asks a host for. `%PrintLog%` is the
array `print` appends to: an intrinsic nothing binds, so a run's log is
exactly what `print` put there. `$262` is empty on purpose — its hooks
are decoder refusals, and what is left is an object for `typeof` to see
and an absent `IsHTMLDDA` to read as `undefined`. -/

#guard match Heap.initial.readObj printLogRef with
  | some o => o.kind == .array 0 true && o.proto == some arrayProtoRef && o.properties == []
  | none => false

#guard match Heap.initial.readObj printRef with
  | some { callable := some (.native .print), .. } => true
  | _ => false

#guard match Heap.initial.readObj hostRef with
  | some o => o.properties == [] && o.proto == some objectProtoRef && o.callable.isNone
  | none => false

#guard Env.lookup globalEnv "print" == some printCellRef
#guard Env.lookup globalEnv "$262" == some hostCellRef

#guard (Heap.initial.read printCellRef).bind (·.value) == some (.obj printRef)
#guard (Heap.initial.read hostCellRef).bind (·.value) == some (.obj hostRef)

/-! `console` is not one of test262's: it is `tarski <file.ts>`'s, the binding
an ordinary program writes through. It carries `log` and nothing else,
and `log` writes to the same `%PrintLog%` `print` does. -/

#guard match Heap.initial.readObj consoleRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.callable.isNone
      && o.properties == [(Key.str "log", Property.method (.obj consoleLogRef))]
  | none => false

#guard match Heap.initial.readObj consoleLogRef with
  | some { callable := some (.native .consoleLog), .. } => true
  | _ => false

#guard Env.lookup globalEnv "console" == some consoleCellRef
#guard (Heap.initial.read consoleCellRef).bind (·.value) == some (.obj consoleRef)
#guard (Heap.initial.read consoleCellRef).map (·.mutable) == some true

/-! ## `Number.prototype` and `Number`

`Number.prototype` is itself a Number object whose `[[NumberData]]` is
`+0`, as the spec has it, which is what makes `Number.prototype.valueOf()`
answer `0`. Every constant on `Number` is the library's own definition
under its source spelling, so the realm and a `Theorem` name the same
double; the list is walked rather than written out twice. -/

#guard match Heap.initial.readObj numberProtoRef with
  | some o =>
    o.kind == .number 0.0
      && o.proto == some objectProtoRef
      && o.getOwn "constructor" == some (.obj numberCtorRef)
      && o.getOwn "toString" == some (.obj numberToStringRef)
      && o.getOwn "valueOf" == some (.obj numberValueOfRef)
      && o.getOwn "toFixed" == some (.obj numberToFixedRef)
      && o.getOwn "toExponential" == some (.obj numberToExponentialRef)
      && o.getOwn "toPrecision" == some (.obj numberToPrecisionRef)
      && o.getOwn "toLocaleString" == some (.obj numberToLocaleStringRef)
  | none => false

#guard match Heap.initial.readObj numberCtorRef with
  | some o =>
    o.getOwn "prototype" == some (.obj numberProtoRef)
      && o.getOwn "isFinite" == some (.obj numberIsFiniteRef)
      && o.getOwn "isInteger" == some (.obj numberIsIntegerRef)
      && o.getOwn "isNaN" == some (.obj numberIsNaNRef)
      && o.getOwn "isSafeInteger" == some (.obj numberIsSafeIntegerRef)
      -- The same two objects the globals are bound to, so
      -- `Number.parseInt === parseInt`.
      && o.getOwn "parseFloat" == some (.obj parseFloatRef)
      && o.getOwn "parseInt" == some (.obj parseIntRef)
      && (match o.callable with
          | some (.native .numberCtor) => true
          | _ => false)
  | none => false

private def numberConstants : List (String × Float) :=
  [ ("EPSILON", Js.Number.EPSILON),
    ("MAX_SAFE_INTEGER", Js.Number.MAX_SAFE_INTEGER),
    ("MIN_SAFE_INTEGER", Js.Number.MIN_SAFE_INTEGER),
    ("MAX_VALUE", Js.Number.MAX_VALUE),
    ("MIN_VALUE", Js.Number.MIN_VALUE),
    ("POSITIVE_INFINITY", Js.Number.POSITIVE_INFINITY),
    ("NEGATIVE_INFINITY", Js.Number.NEGATIVE_INFINITY),
    ("NaN", Js.Number.NaN) ]

#guard match Heap.initial.readObj numberCtorRef with
  | some o => numberConstants.all fun p => o.getOwn p.1 == some (.prim (.num p.2))
  | none => false

/-! ## The four `Number.prototype` formatters and the two global parsers

Each is one object with a `[[Call]]` and nothing else, and `parseFloat`
and `parseInt` are each **one** object: the global cell and the property
on `Number` name the same reference, which is what
`Number.parseInt === parseInt` observes. -/

#guard Env.lookup globalEnv "parseFloat" == some parseFloatCellRef
#guard Env.lookup globalEnv "parseInt" == some parseIntCellRef
#guard (Heap.initial.read parseFloatCellRef).bind (·.value) == some (.obj parseFloatRef)
#guard (Heap.initial.read parseIntCellRef).bind (·.value) == some (.obj parseIntRef)

/-! ## The global `isNaN` and `isFinite`

One object each with a `[[Call]]` and nothing else, bound globally in a
writable cell and distinct from `Number.isNaN` and `Number.isFinite`,
which do not coerce. Their cells come after the well-known symbols'
because references and cells are only ever appended. -/

#guard Env.lookup globalEnv "isNaN" == some isNaNCellRef
#guard Env.lookup globalEnv "isFinite" == some isFiniteCellRef
#guard (Heap.initial.read isNaNCellRef).bind (·.value) == some (.obj isNaNRef)
#guard (Heap.initial.read isFiniteCellRef).bind (·.value) == some (.obj isFiniteRef)
#guard (Heap.initial.read isNaNCellRef).map (·.mutable) == some true
#guard isNaNRef != numberIsNaNRef && isFiniteRef != numberIsFiniteRef
#guard match Heap.initial.readObj isNaNRef, Heap.initial.readObj isFiniteRef with
  | some a, some b =>
    (match a.callable, b.callable with
      | some (.native .globalIsNaN), some (.native .globalIsFinite) => true
      | _, _ => false)
      && a.getOwn "prototype" == none
      && b.getOwn "prototype" == none
  | _, _ => false

/-! ## `Boolean.prototype` and `Boolean` -/

#guard match Heap.initial.readObj booleanProtoRef with
  | some o =>
    o.kind == .boolean false
      && o.proto == some objectProtoRef
      && o.getOwn "constructor" == some (.obj booleanCtorRef)
      && o.getOwn "toString" == some (.obj booleanToStringRef)
      && o.getOwn "valueOf" == some (.obj booleanValueOfRef)
  | none => false

#guard match Heap.initial.readObj booleanCtorRef with
  | some o =>
    o.getOwn "prototype" == some (.obj booleanProtoRef)
      && (match o.callable with
          | some (.native .booleanCtor) => true
          | _ => false)
  | none => false

/-! ## `Math`

No `[[Call]]`: `Math()` is `not a function`. Its members are exactly the
ones the library expresses — the transcendental family and `random` are
absent rather than faked. -/

#guard match Heap.initial.readObj mathRef with
  | some o => o.proto == some objectProtoRef && o.callable.isNone
  | none => false

private def mathConstants : List (String × Float) :=
  [ ("E", Js.Math.E),
    ("LN10", Js.Math.LN10),
    ("LN2", Js.Math.LN2),
    ("LOG10E", Js.Math.LOG10E),
    ("LOG2E", Js.Math.LOG2E),
    ("PI", Js.Math.PI),
    ("SQRT1_2", Js.Math.SQRT1_2),
    ("SQRT2", Js.Math.SQRT2) ]

#guard match Heap.initial.readObj mathRef with
  | some o => mathConstants.all fun p => o.getOwn p.1 == some (.prim (.num p.2))
  | none => false

private def mathMembers : List (String × Ref) :=
  [ ("abs", mathAbsRef),
    ("ceil", mathCeilRef),
    ("floor", mathFloorRef),
    ("fround", mathFroundRef),
    ("round", mathRoundRef),
    ("sign", mathSignRef),
    ("sqrt", mathSqrtRef),
    ("trunc", mathTruncRef),
    ("max", mathMaxRef),
    ("min", mathMinRef),
    ("pow", mathPowRef),
    ("clz32", mathClz32Ref),
    ("imul", mathImulRef) ]

#guard match Heap.initial.readObj mathRef with
  | some o => mathMembers.all fun p => o.getOwn p.1 == some (.obj p.2)
  | none => false

#guard (Heap.initial.readObj mathClz32Ref).bind (·.getOwn "length") == some (Value.ofNat 1)
#guard (Heap.initial.readObj mathImulRef).bind (·.getOwn "length") == some (Value.ofNat 2)

#guard match Heap.initial.readObj mathRef with
  | some o =>
    ["cbrt", "random", "hypot", "exp", "log", "log2", "log10", "atan2", "sin", "cos",
      "f16round", "sumPrecise"].all fun k => o.getOwn k == none
  | none => false

/-! ## `%TemplateMap%`

The realm's `[[TemplateMap]]` starts as a bare object with a null
prototype, no properties, and nothing callable: GetTemplateObject is the
only thing that ever writes to it, and no source name reaches it. -/

#guard match Heap.initial.readObj templateMapRef with
  | some o => o.proto == none && o.properties.isEmpty && o.callable.isNone
  | none => false

/-! ## Each native is the one its reference names -/

private def nativeAt (r : Ref) (n : NativeFn) : Bool :=
  match Heap.initial.readObj r with
  | some { callable := some (.native n'), .. } => n' == n
  | _ => false

#guard [ (parseFloatRef, NativeFn.parseFloat),
         (parseIntRef, .parseInt),
         (numberToFixedRef, .numberToFixed),
         (numberToExponentialRef, .numberToExponential),
         (numberToPrecisionRef, .numberToPrecision),
         (numberToLocaleStringRef, .numberToLocaleString),
         -- %ThrowTypeError%: one object per realm, so `arguments.callee`'s
         -- getter and setter are the same function.
         (throwTypeErrorRef, .throwTypeError) ].all fun p => nativeAt p.1 p.2

#guard [ (numberCtorRef, NativeFn.numberCtor),
         (numberToStringRef, .numberToString),
         (numberValueOfRef, .numberValueOf),
         (numberIsFiniteRef, .numberIsFinite),
         (numberIsIntegerRef, .numberIsInteger),
         (numberIsNaNRef, .numberIsNaN),
         (numberIsSafeIntegerRef, .numberIsSafeInteger),
         (booleanCtorRef, .booleanCtor),
         (booleanToStringRef, .booleanToString),
         (booleanValueOfRef, .booleanValueOf),
         (mathAbsRef, .mathAbs),
         (mathCeilRef, .mathCeil),
         (mathFloorRef, .mathFloor),
         (mathFroundRef, .mathFround),
         (mathRoundRef, .mathRound),
         (mathSignRef, .mathSign),
         (mathSqrtRef, .mathSqrt),
         (mathTruncRef, .mathTrunc),
         (mathMaxRef, .mathMax),
         (mathMinRef, .mathMin),
         (mathPowRef, .mathPow),
         (mathClz32Ref, .mathClz32),
         (mathImulRef, .mathImul),
         (functionProtoRef, .functionProto),
         (functionCtorRef, .functionCtor),
         (functionCallRef, .functionCall),
         (functionApplyRef, .functionApply),
         (functionBindRef, .functionBind),
         (functionToStringRef, .functionToString),
         (objectProtoToStringRef, .objectProtoToString),
         (objectProtoValueOfRef, .objectProtoValueOf),
         (objectProtoToLocaleStringRef, .objectProtoToLocaleString),
         (objectProtoIsPrototypeOfRef, .objectProtoIsPrototypeOf),
         (objectProtoPropertyIsEnumerableRef, .objectProtoPropertyIsEnumerable),
         (objectAssignRef, .objectAssign),
         (objectCreateRef, .objectCreate),
         (objectDefinePropertiesRef, .objectDefineProperties),
         (objectDefinePropertyRef, .objectDefineProperty),
         (objectEntriesRef, .objectEntries),
         (objectFreezeRef, .objectFreeze),
         (objectGetOwnPropertyDescriptorRef, .objectGetOwnPropertyDescriptor),
         (objectGetOwnPropertyDescriptorsRef, .objectGetOwnPropertyDescriptors),
         (objectGetOwnPropertyNamesRef, .objectGetOwnPropertyNames),
         (objectGetPrototypeOfRef, .objectGetPrototypeOf),
         (objectHasOwnRef, .objectHasOwn),
         (objectIsExtensibleRef, .objectIsExtensible),
         (objectIsFrozenRef, .objectIsFrozen),
         (objectIsSealedRef, .objectIsSealed),
         (objectPreventExtensionsRef, .objectPreventExtensions),
         (objectSealRef, .objectSeal),
         (objectSetPrototypeOfRef, .objectSetPrototypeOf),
         (objectValuesRef, .objectValues) ].all fun p => nativeAt p.1 p.2

/-! ## The iterators

The twelve objects lakatos-ts/lakatos#394 appended: `%IteratorPrototype%` and its
`@@iterator`, `%ArrayIteratorPrototype%` and its `next`, the three
`Array.prototype` iterator-producing methods, the two `Object` members
that consume an iterable, and `%StringIteratorPrototype%` with its `next`
and `String.prototype[@@iterator]`. Neither prototype has a global
binding: nothing in source names one.

`Array.prototype[@@iterator]` **is** `Array.prototype.values`
(23.1.3.40), one object and not two, and an `arguments` object's
`@@iterator` is that same object. -/

#guard [ (iteratorProtoIteratorRef, NativeFn.iteratorProtoIterator, "[Symbol.iterator]", 0),
         (arrayIteratorNextRef, .arrayIteratorNext, "next", 0),
         (arrayKeysRef, .arrayKeys, "keys", 0),
         (arrayValuesRef, .arrayValues, "values", 0),
         (arrayEntriesRef, .arrayEntries, "entries", 0),
         (objectFromEntriesRef, .objectFromEntries, "fromEntries", 1),
         (objectGroupByRef, .objectGroupBy, "groupBy", 2),
         (stringIteratorNextRef, .stringIteratorNext, "next", 0),
         (stringProtoIteratorRef, .stringProtoIterator, "[Symbol.iterator]", 0) ].all fun p =>
  match Heap.initial.readObj p.1 with
  | some o =>
    (match o.callable with
     | some (.native f) => f == p.2.1
     | _ => false)
      && o.getOwn "name" == some (.prim (.str p.2.2.1))
      && o.getOwn "length" == some (.prim (.num p.2.2.2.toFloat))
      && o.proto == some functionProtoRef
  | none => false

#guard match Heap.initial.readObj iteratorProtoRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.getOwn WellKnownSymbol.iterator.key == some (.obj iteratorProtoIteratorRef)
  | none => false

/-! `%IteratorPrototype%[@@toStringTag]` is an **accessor**
(`Iterator.prototype [ %Symbol.toStringTag% ]`, #67), not the data property every other tag here is: a getter that
answers `"Iterator"` and a setter that is
SetterThatIgnoresPrototypeProperties, non-enumerable and configurable.
The two functions were appended after everything that came before them. -/

#guard iteratorProtoToStringTagGetRef == 196 && iteratorProtoToStringTagSetRef == 197
#guard (Heap.initial.readObj iteratorProtoRef).bind
  (·.getOwnProperty WellKnownSymbol.toStringTag.key)
  == some { slot := .accessor { getter := some (.obj iteratorProtoToStringTagGetRef),
                                setter := some (.obj iteratorProtoToStringTagSetRef) },
            enumerable := false, configurable := true }
#guard [ (iteratorProtoToStringTagGetRef, NativeFn.iteratorProtoToStringTagGet,
            "get [Symbol.toStringTag]", 0),
         (iteratorProtoToStringTagSetRef, .iteratorProtoToStringTagSet,
            "set [Symbol.toStringTag]", 1) ].all fun p =>
  match Heap.initial.readObj p.1 with
  | some o =>
    (match o.callable with
     | some (.native f) => f == p.2.1
     | _ => false)
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str p.2.2.1)))
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat p.2.2.2))
      && o.proto == some functionProtoRef
  | none => false

/-! ## `Iterator`, the global (#150)

`Iterator` is bound in a writable cell appended after the global
predicates', and its `prototype` — no attribute at all — is
`%IteratorPrototype%`, an object allocated long before the constructor.
`Iterator.prototype.constructor` is an accessor of the shape the tag's
is, answering `Iterator`. `%WrapForValidIteratorPrototype%` inherits from
`Iterator.prototype` and has no binding. -/

#guard iteratorCtorRef == 198 && iteratorFromRef == 199
  && iteratorProtoConstructorGetRef == 200 && iteratorProtoConstructorSetRef == 201
  && iteratorWrapProtoRef == 202 && iteratorWrapNextRef == 203
  && iteratorWrapReturnRef == 204 && iteratorCellRef == 39
#guard Env.lookup globalEnv "Iterator" == some iteratorCellRef
#guard (Heap.initial.read iteratorCellRef).bind (·.value) == some (.obj iteratorCtorRef)
#guard (Heap.initial.read iteratorCellRef).map (·.mutable) == some true
#guard match Heap.initial.readObj iteratorCtorRef with
  | some o =>
    (match o.callable with
     | some (.native .iteratorCtor) => true
     | _ => false)
      && o.proto == some functionProtoRef
      && o.getOwnProperty "prototype" == some (Property.constant (.obj iteratorProtoRef))
      && o.getOwnProperty "from" == some (Property.method (.obj iteratorFromRef))
      && o.getOwnProperty "concat" == some (Property.method (.obj iteratorConcatRef))
      && iteratorConcatRef == 219
      && o.getOwnProperty "zip" == some (Property.method (.obj iteratorZipRef))
      && o.getOwnProperty "zipKeyed" == some (Property.method (.obj iteratorZipKeyedRef))
      && iteratorZipRef == 224 && iteratorZipKeyedRef == 225
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str "Iterator")))
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat 0))
  | none => false
#guard (Heap.initial.readObj iteratorProtoRef).bind (·.getOwnProperty "constructor")
  == some { slot := .accessor { getter := some (.obj iteratorProtoConstructorGetRef),
                                setter := some (.obj iteratorProtoConstructorSetRef) },
            enumerable := false, configurable := true }
#guard [ (iteratorFromRef, NativeFn.iteratorFrom, "from", 1),
         (iteratorProtoConstructorGetRef, .iteratorProtoConstructorGet, "get constructor", 0),
         (iteratorProtoConstructorSetRef, .iteratorProtoConstructorSet, "set constructor", 1),
         (iteratorWrapNextRef, .iteratorWrapNext, "next", 0),
         (iteratorWrapReturnRef, .iteratorWrapReturn, "return", 0),
         (iteratorToArrayRef, .iteratorToArray, "toArray", 0),
         (iteratorForEachRef, .iteratorForEach, "forEach", 1),
         (iteratorSomeRef, .iteratorSome, "some", 1),
         (iteratorEveryRef, .iteratorEvery, "every", 1),
         (iteratorFindRef, .iteratorFind, "find", 1),
         (iteratorReduceRef, .iteratorReduce, "reduce", 1),
         (iteratorHelperNextRef, .iteratorHelperNext, "next", 0),
         (iteratorHelperReturnRef, .iteratorHelperReturn, "return", 0),
         (iteratorMapRef, .iteratorMap, "map", 1),
         (iteratorFilterRef, .iteratorFilter, "filter", 1),
         (iteratorTakeRef, .iteratorTake, "take", 1),
         (iteratorDropRef, .iteratorDrop, "drop", 1),
         (iteratorFlatMapRef, .iteratorFlatMap, "flatMap", 1),
         (iteratorConcatRef, .iteratorConcat, "concat", 0),
         (iteratorIncludesRef, .iteratorIncludes, "includes", 1),
         (iteratorJoinRef, .iteratorJoin, "join", 1),
         (iteratorChunksRef, .iteratorChunks, "chunks", 1),
         (iteratorWindowsRef, .iteratorWindows, "windows", 1),
         (iteratorZipRef, .iteratorZip, "zip", 1),
         (iteratorZipKeyedRef, .iteratorZipKeyed, "zipKeyed", 1),
         (iteratorProtoDisposeRef, .iteratorProtoDispose, "[Symbol.dispose]", 0) ].all fun p =>
  match Heap.initial.readObj p.1 with
  | some o =>
    (match o.callable with
     | some (.native f) => f == p.2.1
     | _ => false)
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str p.2.2.1)))
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat p.2.2.2))
      && o.proto == some functionProtoRef
      && o.getOwn "prototype" == none
  | none => false
-- The eager methods (27.1.4), appended at 205–210 and each an ordinary
-- method of `Iterator.prototype`.
#guard iteratorToArrayRef == 205 && iteratorReduceRef == 210
#guard [ ("toArray", iteratorToArrayRef), ("forEach", iteratorForEachRef),
         ("some", iteratorSomeRef), ("every", iteratorEveryRef),
         ("find", iteratorFindRef), ("reduce", iteratorReduceRef) ].all fun p =>
  (Heap.initial.readObj iteratorProtoRef).bind (·.getOwnProperty p.1)
    == some (Property.method (.obj p.2))
-- The lazy helpers, appended at 214–218, and `%IteratorHelperPrototype%`
-- at 211: `next`, `return`, and a read-only tag, inheriting from
-- `Iterator.prototype` and bound to no name.
#guard iteratorHelperProtoRef == 211 && iteratorMapRef == 214 && iteratorFlatMapRef == 218
  && iteratorIncludesRef == 220 && iteratorJoinRef == 221
  && iteratorChunksRef == 222 && iteratorWindowsRef == 223
#guard [ ("map", iteratorMapRef), ("filter", iteratorFilterRef),
         ("take", iteratorTakeRef), ("drop", iteratorDropRef),
         ("flatMap", iteratorFlatMapRef), ("includes", iteratorIncludesRef),
         ("join", iteratorJoinRef), ("chunks", iteratorChunksRef),
         ("windows", iteratorWindowsRef) ].all fun p =>
  (Heap.initial.readObj iteratorProtoRef).bind (·.getOwnProperty p.1)
    == some (Property.method (.obj p.2))
#guard match Heap.initial.readObj iteratorHelperProtoRef with
  | some o =>
    o.proto == some iteratorProtoRef
      && o.callable.isNone
      && o.getOwnProperty "next" == some (Property.method (.obj iteratorHelperNextRef))
      && o.getOwnProperty "return" == some (Property.method (.obj iteratorHelperReturnRef))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "Iterator Helper")))
  | none => false
#guard match Heap.initial.readObj iteratorWrapProtoRef with
  | some o =>
    o.proto == some iteratorProtoRef
      && o.callable.isNone
      && o.getOwnProperty "next" == some (Property.method (.obj iteratorWrapNextRef))
      && o.getOwnProperty "return" == some (Property.method (.obj iteratorWrapReturnRef))
  | none => false

#guard match Heap.initial.readObj arrayIteratorProtoRef with
  | some o =>
    o.proto == some iteratorProtoRef
      && o.getOwn "next" == some (.obj arrayIteratorNextRef)
      && o.getOwn WellKnownSymbol.toStringTag.key
        == some (.prim (.str "Array Iterator"))
  | none => false

#guard match Heap.initial.readObj stringIteratorProtoRef with
  | some o =>
    o.proto == some iteratorProtoRef
      && o.getOwn "next" == some (.obj stringIteratorNextRef)
      && o.getOwn WellKnownSymbol.toStringTag.key
        == some (.prim (.str "String Iterator"))
  | none => false

#guard match Heap.initial.readObj stringProtoRef with
  | some o =>
    o.getOwn WellKnownSymbol.iterator.key == some (.obj stringProtoIteratorRef)
  | none => false

#guard match Heap.initial.readObj arrayProtoRef with
  | some o =>
    o.getOwn "entries" == some (.obj arrayEntriesRef)
      && o.getOwn "keys" == some (.obj arrayKeysRef)
      && o.getOwn "values" == some (.obj arrayValuesRef)
      && o.getOwn WellKnownSymbol.iterator.key == some (.obj arrayValuesRef)
  | none => false

/-! ## The five new global bindings

`Number`, `Boolean`, and `Math` are writable cells like every other
global function binding. `NaN` and `Infinity` are the global object's
non-writable value properties, so their cells are immutable and hold the
library's own constants — which is what makes `NaN = 1` a strict-mode
`TypeError`. -/

#guard Env.lookup globalEnv "Number" == some numberCellRef
#guard Env.lookup globalEnv "Boolean" == some booleanCellRef
#guard Env.lookup globalEnv "Math" == some mathCellRef
#guard Env.lookup globalEnv "NaN" == some nanCellRef
#guard Env.lookup globalEnv "Infinity" == some infinityCellRef

#guard (Heap.initial.read numberCellRef).bind (·.value) == some (.obj numberCtorRef)
#guard (Heap.initial.read booleanCellRef).bind (·.value) == some (.obj booleanCtorRef)
#guard (Heap.initial.read mathCellRef).bind (·.value) == some (.obj mathRef)

#guard (Heap.initial.read numberCellRef).map (·.mutable) == some true
#guard (Heap.initial.read booleanCellRef).map (·.mutable) == some true
#guard (Heap.initial.read mathCellRef).map (·.mutable) == some true

#guard (Heap.initial.read nanCellRef).map (·.mutable) == some false
#guard (Heap.initial.read infinityCellRef).map (·.mutable) == some false
#guard (Heap.initial.read nanCellRef).bind (·.value) == some (.prim (.num Js.Number.NaN))
#guard (Heap.initial.read infinityCellRef).bind (·.value)
  == some (.prim (.num Js.Number.POSITIVE_INFINITY))

/-! ## `Symbol`, `JSON`, and `AggregateError`

The seventeen objects and sixteen cells this slice appended. The
thirteen identity cells are the well-known symbols': a symbol's identity
*is* a cell, so they are allocated like any other binding, and they are
immutable, empty, and never read. -/

#guard Env.lookup globalEnv "Symbol" == some symbolCellRef
#guard Env.lookup globalEnv "JSON" == some jsonCellRef
#guard Env.lookup globalEnv "AggregateError" == some aggregateErrorCellRef
#guard (Heap.initial.read symbolCellRef).bind (·.value) == some (.obj symbolCtorRef)
#guard (Heap.initial.read jsonCellRef).bind (·.value) == some (.obj jsonRef)
#guard (Heap.initial.read aggregateErrorCellRef).bind (·.value)
  == some (.obj aggregateErrorCtorRef)
#guard (Heap.initial.read symbolCellRef).map (·.mutable) == some true
#guard (Heap.initial.read jsonCellRef).map (·.mutable) == some true
#guard (Heap.initial.read aggregateErrorCellRef).map (·.mutable) == some true

-- Thirteen identity cells, in 6.1.5.1's order, starting where the three
-- bindings above leave off, and `Symbol.dispose`'s, appended at 40.
#guard WellKnownSymbol.all.map (·.id)
  == (List.range 13).map (fun i => wellKnownSymbolCellBase + i) ++ [40]
#guard (Heap.initial.readObj iteratorProtoRef).bind
    (·.getOwnProperty WellKnownSymbol.dispose.key)
  == some (Property.method (.obj iteratorProtoDisposeRef))
#guard iteratorProtoDisposeRef == 226
#guard WellKnownSymbol.all.all fun w =>
  match Heap.initial.read w.id with
  | some c => !c.mutable && c.value.isNone
  | none => false

/-- The built-in function at a reference, with its `length` and `name`
read back out of the literal — 17.1's shape, which is what
`Object.getOwnPropertyNames` on any of these starts with. -/
private def builtinShape (r : Ref) (f : NativeFn) (name : String) (length : Nat) : Bool :=
  match Heap.initial.readObj r with
  | some o =>
    o.proto == some functionProtoRef
      && (match o.callable with | some (.native g) => g == f | _ => false)
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat length))
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str name)))
  | none => false

#guard builtinShape symbolCtorRef .symbolCtor "Symbol" 0
#guard builtinShape symbolForRef .symbolFor "for" 1
#guard builtinShape symbolKeyForRef .symbolKeyFor "keyFor" 1
#guard builtinShape symbolProtoToStringRef .symbolProtoToString "toString" 0
#guard builtinShape symbolProtoValueOfRef .symbolProtoValueOf "valueOf" 0
#guard builtinShape symbolDescriptionRef .symbolDescription "get description" 0
#guard builtinShape symbolToPrimitiveRef .symbolToPrimitive "[Symbol.toPrimitive]" 1
#guard builtinShape jsonParseRef .jsonParse "parse" 2
#guard builtinShape jsonStringifyRef .jsonStringify "stringify" 3
#guard builtinShape functionHasInstanceRef .functionHasInstance "[Symbol.hasInstance]" 1
#guard builtinShape objectGetOwnPropertySymbolsRef .objectGetOwnPropertySymbols
  "getOwnPropertySymbols" 1
#guard builtinShape errorIsErrorRef .errorIsError "isError" 1

/-! `Symbol.prototype`: the two methods, the `description` accessor whose
setter half is absent, and the two symbol-keyed members. -/

#guard match Heap.initial.readObj symbolProtoRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.callable.isNone
      && o.getOwnProperty "constructor" == some (Property.method (.obj symbolCtorRef))
      && o.getOwnProperty "toString" == some (Property.method (.obj symbolProtoToStringRef))
      && o.getOwnProperty "valueOf" == some (Property.method (.obj symbolProtoValueOfRef))
      && o.getOwnProperty "description"
        == some { slot := .accessor { getter := some (.obj symbolDescriptionRef) },
                  enumerable := false, configurable := true }
      && o.getOwnProperty WellKnownSymbol.toPrimitive.key
        == some (Property.attribute (.obj symbolToPrimitiveRef))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "Symbol")))
  | none => false

/-! `Symbol`'s fourteen constants have no attribute at all, so
`Symbol.iterator = 1` is the refusal `Math.PI = 1` is. -/

#guard match Heap.initial.readObj symbolCtorRef with
  | some o =>
    o.getOwnProperty "prototype" == some (Property.constant (.obj symbolProtoRef))
      && o.getOwnProperty "for" == some (Property.method (.obj symbolForRef))
      && o.getOwnProperty "keyFor" == some (Property.method (.obj symbolKeyForRef))
      && WellKnownSymbol.all.all fun w =>
           o.getOwnProperty (.str w.name) == some (Property.constant (.sym w.symbol))
  | none => false

/-! `%SymbolRegistry%` is empty, null-prototyped, and bound to no name. -/

#guard match Heap.initial.readObj symbolRegistryRef with
  | some o => o.proto.isNone && o.properties.isEmpty && o.callable.isNone
  | none => false
#guard globalEnv.all fun b =>
  (Heap.initial.read b.2).bind (·.value) != some (.obj symbolRegistryRef)

/-! `JSON` has no `[[Call]]`, and its tag is what makes
`Object.prototype.toString.call(JSON)` `[object JSON]`. -/

#guard match Heap.initial.readObj jsonRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.callable.isNone
      && o.getOwnProperty "parse" == some (Property.method (.obj jsonParseRef))
      && o.getOwnProperty "stringify" == some (Property.method (.obj jsonStringifyRef))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "JSON")))
  | none => false

/-! The other two `@@toStringTag`s this slice installs. -/

#guard (Heap.initial.readObj mathRef).bind
  (·.getOwnProperty WellKnownSymbol.toStringTag.key)
  == some (Property.attribute (.prim (.str "Math")))

/-! `%Function.prototype[@@hasInstance]%` has no attribute at all
(20.2.3.6), so a script can neither replace nor delete it. -/

#guard (Heap.initial.readObj functionProtoRef).bind
  (·.getOwnProperty WellKnownSymbol.hasInstance.key)
  == some (Property.constant (.obj functionHasInstanceRef))

/-! `Function.prototype` carries the two restricted properties
AddRestrictedFunctionProperties (10.2.4) gives it: `caller` and
`arguments`, in that order, each a configurable, non-enumerable accessor
whose getter and setter are both `%ThrowTypeError%` — the same object a
strict `arguments` object's `callee` reaches. -/

#guard
  let restricted : Property :=
    { slot := .accessor { getter := some (.obj throwTypeErrorRef),
                          setter := some (.obj throwTypeErrorRef) },
      enumerable := false, configurable := true }
  match Heap.initial.readObj functionProtoRef with
  | some o =>
    o.getOwnProperty "caller" == some restricted
      && o.getOwnProperty "arguments" == some restricted
      && (o.properties.map (·.1)).filter
            (fun k => k == Key.str "caller" || k == Key.str "arguments")
          == [Key.str "caller", Key.str "arguments"]
  | none => false

/-! `AggregateError`'s two links: its `prototype` chains to
`Error.prototype`, and the constructor's own `[[Prototype]]` is `Error`,
as every `NativeError`'s is. -/

#guard match Heap.initial.readObj aggregateErrorProtoRef with
  | some o =>
    o.proto == some ErrorKind.error.protoRef
      && o.callable.isNone
      && o.getOwnProperty "constructor" == some (Property.method (.obj aggregateErrorCtorRef))
      && o.getOwnProperty "name" == some (Property.method (.prim (.str "AggregateError")))
      && o.getOwnProperty "message" == some (Property.method (.prim (.str "")))
  | none => false

#guard (Heap.initial.readObj aggregateErrorCtorRef).bind (·.proto)
  == some ErrorKind.error.ctorRef
#guard match Heap.initial.readObj aggregateErrorCtorRef with
  | some o =>
    (match o.callable with | some (.native .aggregateErrorCtor) => true | _ => false)
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat 2))
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str "AggregateError")))
  | none => false
#guard (Heap.initial.readObj aggregateErrorCtorRef).bind (·.getOwnProperty "prototype")
  == some (Property.constant (.obj aggregateErrorProtoRef))

/-! The two statics this slice hangs off existing constructors. -/

#guard (Heap.initial.readObj objectCtorRef).bind
  (·.getOwnProperty "getOwnPropertySymbols")
  == some (Property.method (.obj objectGetOwnPropertySymbolsRef))
#guard (Heap.initial.readObj ErrorKind.error.ctorRef).bind (·.getOwnProperty "isError")
  == some (Property.method (.obj errorIsErrorRef))

/-! ## `Temporal` (#161)

`Temporal` is a namespace object bound in a writable cell appended after
`Symbol.dispose`'s, ordinary and not callable. Each class under it is a
constructor whose `prototype` has no attribute at all, a prototype that
is an ordinary object with no slot, and one function object per member,
at `PlainTimeFn.ref` and `DurationFn.ref` in `all`'s order. An accessor
has a getter and no setter. -/

#guard temporalRef == 227 && temporalCellRef == 41
#guard Env.lookup globalEnv "Temporal" == some temporalCellRef
#guard (Heap.initial.read temporalCellRef).bind (·.value) == some (.obj temporalRef)
#guard (Heap.initial.read temporalCellRef).map (·.mutable) == some true
#guard match Heap.initial.readObj temporalRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.callable.isNone
      && o.getOwnProperty "PlainTime" == some (Property.method (.obj (PlainTimeFn.ref .ctor)))
      && o.getOwnProperty "Duration" == some (Property.method (.obj (DurationFn.ref .ctor)))
      && o.getOwnProperty "PlainDate" == some (Property.method (.obj (PlainDateFn.ref .ctor)))
      && o.getOwnProperty "PlainDateTime"
        == some (Property.method (.obj (PlainDateTimeFn.ref .ctor)))
      && o.getOwnProperty "PlainYearMonth"
        == some (Property.method (.obj (PlainYearMonthFn.ref .ctor)))
      && o.getOwnProperty "PlainMonthDay"
        == some (Property.method (.obj (PlainMonthDayFn.ref .ctor)))
      && o.getOwnProperty "Instant" == some (Property.method (.obj (InstantFn.ref .ctor)))
      && o.getOwnProperty "ZonedDateTime"
        == some (Property.method (.obj (ZonedDateTimeFn.ref .ctor)))
      && o.getOwnProperty "Now" == some (Property.method (.obj nowRef))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "Temporal")))
  | none => false

#guard PlainTimeFn.ref .ctor == 228 && plainTimeProtoRef == 229
#guard (PlainTimeFn.all.drop 1).map PlainTimeFn.ref == (List.range 19).map (· + 230)
#guard DurationFn.ref .ctor == 249 && durationProtoRef == 250
#guard (DurationFn.all.drop 1).map DurationFn.ref == (List.range 25).map (· + 251)
#guard PlainDateFn.ref .ctor == 276 && plainDateProtoRef == 277
#guard (PlainDateFn.all.drop 1).map PlainDateFn.ref == (List.range 33).map (· + 278)
#guard PlainDateTimeFn.ref .ctor == 311 && plainDateTimeProtoRef == 312
#guard (PlainDateTimeFn.all.drop 1).map PlainDateTimeFn.ref == (List.range 40).map (· + 313)
#guard PlainYearMonthFn.ref .ctor == 353 && plainYearMonthProtoRef == 354
#guard (PlainYearMonthFn.all.drop 1).map PlainYearMonthFn.ref == (List.range 23).map (· + 355)
#guard PlainMonthDayFn.ref .ctor == 378 && plainMonthDayProtoRef == 379
#guard (PlainMonthDayFn.all.drop 1).map PlainMonthDayFn.ref == (List.range 11).map (· + 380)

/-- Whether the object at a member's reference is that member's function,
with its name and length. -/
private def isTemporalMember (f : TemporalFn) (name : String) (length : Nat) : Bool :=
  match Heap.initial.readObj f.ref with
  | some o =>
    (match o.callable with
     | some (.native (.temporal g)) => g == f
     | _ => false)
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str name)))
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat length))
      && o.proto == some functionProtoRef
  | none => false

#guard PlainTimeFn.all.all fun f => isTemporalMember (.plainTime f) f.name f.length
#guard DurationFn.all.all fun f => isTemporalMember (.duration f) f.name f.length
#guard PlainDateFn.all.all fun f => isTemporalMember (.plainDate f) f.name f.length
#guard PlainDateTimeFn.all.all fun f => isTemporalMember (.plainDateTime f) f.name f.length
#guard PlainYearMonthFn.all.all fun f => isTemporalMember (.plainYearMonth f) f.name f.length
#guard PlainMonthDayFn.all.all fun f => isTemporalMember (.plainMonthDay f) f.name f.length

/-- Whether a class's constructor and prototype point at each other, and
the prototype is tagged and ordinary. -/
private def isTemporalClass (ctor proto : Ref) (tag : String) : Bool :=
  (Heap.initial.readObj ctor).bind (·.getOwnProperty "prototype")
      == some (Property.constant (.obj proto))
    && match Heap.initial.readObj proto with
      | some o =>
        o.proto == some objectProtoRef
          && o.callable.isNone
          && o.getOwnProperty "constructor" == some (Property.method (.obj ctor))
          && o.getOwnProperty WellKnownSymbol.toStringTag.key
            == some (Property.attribute (.prim (.str tag)))
      | none => false

#guard isTemporalClass (PlainTimeFn.ref .ctor) plainTimeProtoRef "Temporal.PlainTime"
#guard isTemporalClass (DurationFn.ref .ctor) durationProtoRef "Temporal.Duration"
#guard isTemporalClass (PlainDateFn.ref .ctor) plainDateProtoRef "Temporal.PlainDate"
#guard isTemporalClass (PlainDateTimeFn.ref .ctor) plainDateTimeProtoRef "Temporal.PlainDateTime"
#guard isTemporalClass (PlainYearMonthFn.ref .ctor) plainYearMonthProtoRef
  "Temporal.PlainYearMonth"
#guard isTemporalClass (PlainMonthDayFn.ref .ctor) plainMonthDayProtoRef "Temporal.PlainMonthDay"
-- A month-day has a month code and a day, and no `month`.
#guard ((Heap.initial.readObj plainMonthDayProtoRef).bind (·.getOwnProperty "month")).isNone
#guard (Heap.initial.readObj plainMonthDayProtoRef).bind (·.getOwnProperty "toPlainDate")
  == some (Property.method (.obj (PlainMonthDayFn.ref .toPlainDate)))
#guard (Heap.initial.readObj (PlainDateFn.ref .ctor)).bind (·.getOwnProperty "length")
  == some (Property.attribute (Value.ofNat 3))
#guard (Heap.initial.readObj plainDateProtoRef).bind (·.getOwnProperty "monthCode")
  == some { slot := .accessor { getter := some (.obj (PlainDateFn.ref .getMonthCode)) },
            enumerable := false, configurable := true }

#guard (Heap.initial.readObj (PlainTimeFn.ref .ctor)).bind (·.getOwnProperty "from")
  == some (Property.method (.obj (PlainTimeFn.ref .«from»)))
#guard (Heap.initial.readObj plainTimeProtoRef).bind (·.getOwnProperty "hour")
  == some { slot := .accessor { getter := some (.obj (PlainTimeFn.ref .getHour)) },
            enumerable := false, configurable := true }
#guard (Heap.initial.readObj plainTimeProtoRef).bind (·.getOwnProperty "round")
  == some (Property.method (.obj (PlainTimeFn.ref .«round»)))
#guard (Heap.initial.readObj durationProtoRef).bind (·.getOwnProperty "blank")
  == some { slot := .accessor { getter := some (.obj (DurationFn.ref .getBlank)) },
            enumerable := false, configurable := true }
#guard (Heap.initial.readObj durationProtoRef).bind (·.getOwnProperty "total")
  == some (Property.method (.obj (DurationFn.ref .total)))

/-! ## `Temporal.Instant`, `Temporal.ZonedDateTime`, and `Temporal.Now` (#176)

Appended after `BigInt`, and otherwise laid out as the plain classes are.
`Temporal.Now` is a namespace object, not a class: ordinary, not
callable, tagged, with a function object per method and no prototype. -/

#guard InstantFn.ref .ctor == 398 && instantProtoRef == 399
#guard (InstantFn.all.drop 1).map InstantFn.ref == (List.range 17).map (· + 400)
#guard ZonedDateTimeFn.ref .ctor == 417 && zonedDateTimeProtoRef == 418
#guard (ZonedDateTimeFn.all.drop 1).map ZonedDateTimeFn.ref == (List.range 50).map (· + 419)
#guard nowRef == 469
#guard NowFn.all.map NowFn.ref == (List.range 6).map (· + 470)

#guard InstantFn.all.all fun f => isTemporalMember (.instant f) f.name f.length
#guard ZonedDateTimeFn.all.all fun f => isTemporalMember (.zonedDateTime f) f.name f.length
#guard NowFn.all.all fun f => isTemporalMember (.now f) f.name f.length

#guard isTemporalClass (InstantFn.ref .ctor) instantProtoRef "Temporal.Instant"
#guard isTemporalClass (ZonedDateTimeFn.ref .ctor) zonedDateTimeProtoRef "Temporal.ZonedDateTime"

#guard (Heap.initial.readObj (InstantFn.ref .ctor)).bind (·.getOwnProperty "fromEpochNanoseconds")
  == some (Property.method (.obj (InstantFn.ref .fromEpochNanoseconds)))
#guard (Heap.initial.readObj instantProtoRef).bind (·.getOwnProperty "epochNanoseconds")
  == some { slot := .accessor { getter := some (.obj (InstantFn.ref .getEpochNanoseconds)) },
            enumerable := false, configurable := true }
#guard (Heap.initial.readObj instantProtoRef).bind (·.getOwnProperty "toZonedDateTimeISO")
  == some (Property.method (.obj (InstantFn.ref .toZonedDateTimeISO)))
-- Every accessor and method of a zoned date-time is on its prototype under its own name.
#guard (ZonedDateTimeFn.all.drop 3).all fun f =>
  match (Heap.initial.readObj zonedDateTimeProtoRef).bind
      (·.getOwnProperty (if f.name.startsWith "get " then (f.name.drop 4).toString else f.name)) with
  | some p =>
    if f.name.startsWith "get " then
      p == { slot := .accessor { getter := some (.obj f.ref) }, enumerable := false,
             configurable := true }
    else p == Property.method (.obj f.ref)
  | none => false
#guard (Heap.initial.readObj (ZonedDateTimeFn.ref .ctor)).bind (·.getOwnProperty "length")
  == some (Property.attribute (Value.ofNat 2))

#guard match Heap.initial.readObj nowRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.callable.isNone
      && (o.getOwnProperty "prototype").isNone
      && (NowFn.all.all fun f => o.getOwnProperty f.name == some (Property.method (.obj f.ref)))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "Temporal.Now")))
  | none => false

/-! ## `BigInt` (#168)

`BigInt` is a function bound in a writable cell appended after
`Temporal`'s. Its prototype is an ordinary object: it has no
`[[BigIntData]]`, so `BigInt.prototype.valueOf()` throws. -/

#guard Env.lookup globalEnv "BigInt" == some bigintCellRef
#guard (Heap.initial.read bigintCellRef).bind (·.value) == some (.obj (BigIntFn.ref .ctor))
#guard (Heap.initial.read bigintCellRef).map (·.mutable) == some true
#guard BigIntFn.ref .ctor == 391 && bigintProtoRef == 392
#guard (BigIntFn.all.drop 1).map BigIntFn.ref == (List.range 5).map (· + 393)

#guard BigIntFn.all.all fun f =>
  match Heap.initial.readObj f.ref with
  | some o =>
    (match o.callable with
     | some (.native (.bigint g)) => g == f
     | _ => false)
      && o.getOwnProperty "name" == some (Property.attribute (.prim (.str f.name)))
      && o.getOwnProperty "length" == some (Property.attribute (Value.ofNat f.length))
  | none => false

#guard match Heap.initial.readObj (BigIntFn.ref .ctor) with
  | some o =>
    o.getOwnProperty "prototype" == some (Property.constant (.obj bigintProtoRef))
      && o.getOwnProperty "asIntN" == some (Property.method (.obj (BigIntFn.ref .asIntN)))
      && o.getOwnProperty "asUintN" == some (Property.method (.obj (BigIntFn.ref .asUintN)))
  | none => false

#guard match Heap.initial.readObj bigintProtoRef with
  | some o =>
    o.proto == some objectProtoRef
      && o.kind == .ordinary
      && o.getOwnProperty "constructor" == some (Property.method (.obj (BigIntFn.ref .ctor)))
      && o.getOwnProperty "toString" == some (Property.method (.obj (BigIntFn.ref .«toString»)))
      && o.getOwnProperty "valueOf" == some (Property.method (.obj (BigIntFn.ref .valueOf)))
      && o.getOwnProperty "toLocaleString"
        == some (Property.method (.obj (BigIntFn.ref .toLocaleString)))
      && o.getOwnProperty WellKnownSymbol.toStringTag.key
        == some (Property.attribute (.prim (.str "BigInt")))
  | none => false

import Tarski.Test262.Frontmatter

/-! What to do with one test file: run this text, file it as not run, or
skip it entirely.

INTERPRETING.md fixes the assembly: `sta.js` and `assert.js`, then the
file's `includes` in order, then the test, all one script with
`"use strict";` at the top. A `raw` test runs exactly as written.

Strict mode only, so `noStrict` is not run, and neither is a `raw` test
whose text does not start strict; `async` needs the job queue and `module`
needs modules. Resolution-phase negatives are not scored, and neither is
`intl402`, Annex B (`annexBPaths`), nor what `outOfScope` lists.

A parse-phase negative is scored against the bridge, not the evaluator:
it is assembled like any other test and handed to lemma, and it passes
when lemma refuses the script as syntax and fails when lemma answers with
a program. Nothing is evaluated either way. The parser is TypeScript's
and the bridge adds few early errors of its own, so most of these fail;
the table carries that number, and a refusal the bridge loses shows as a
pass that moved.

The exclusions live here, where they are enforced: pulling a feature into
scope is deleting its line and moving the ratchet. A test the runner does
not leave out is pass or fail, and nothing records why. -/

namespace Tarski.Test262

open System (FilePath)

/-- Why a test was counted but not run. No plan produces `budget`: the
overall budget ran out before the test's turn. -/
inductive NotRunReason where
  | noStrict | raw | async | module | budget
deriving Repr, BEq, Inhabited

/-- Every not-run reason, in the order the rows are written. -/
def NotRunReason.all : Array NotRunReason := #[.noStrict, .raw, .async, .module, .budget]

def NotRunReason.name : NotRunReason → String
  | .noStrict => "noStrict" | .raw => "raw" | .async => "async"
  | .module => "module" | .budget => "budget"

/-- Why a test is outside the table entirely. -/
inductive SkipReason where
  | intl402 | resolutionNegative | annexB | outOfScope
deriving Repr, BEq, Inhabited

/-- Every skip reason, in the order the rows are written. -/
def SkipReason.all : Array SkipReason := #[.resolutionNegative, .intl402, .annexB, .outOfScope]

def SkipReason.name : SkipReason → String
  | .intl402 => "intl402" | .resolutionNegative => "resolution-negative"
  | .annexB => "annex-b" | .outOfScope => "out-of-scope"

/-- Where test262 tests Annex B, which tarski does not implement: the annex
is normative but optional when the host is not a web browser (its
preamble), and tarski is not one. `test/annexB/` is the annex's own tree.
The five directories are the legacy `Object.prototype` accessors, which
the main body of ECMA-262 carries as Normative Optional clauses (20.1.3.8
`Object.prototype.__proto__` and 20.1.3.9 the four `__defineGetter__`
accessors); at the pin they are the only Annex B tests outside the tree.
A path rule rather than the `features` tag: the `__proto__` tag also marks
`{ __proto__: x }` in an object literal, which is core (13.2.5.6). -/
def annexBPaths : Array String := #[
  "test/annexB/",
  "test/built-ins/Object/prototype/__proto__/",
  "test/built-ins/Object/prototype/__defineGetter__/",
  "test/built-ins/Object/prototype/__defineSetter__/",
  "test/built-ins/Object/prototype/__lookupGetter__/",
  "test/built-ins/Object/prototype/__lookupSetter__/"]

/-- Whether `relPath` (relative to the test262 root, `/`-separated) is under
one of `annexBPaths`. -/
def isAnnexB (relPath : String) : Bool := annexBPaths.any fun path => relPath.startsWith path

/-- One thing the runner leaves out, and why in a line. -/
structure Exclusion where
  key : String
  reason : String
deriving Repr, BEq, Inhabited

/-- Whole directories outside the model. A directory is listed only when
nothing under it passes, so a rule here never hides a pass. -/
def outOfScopePaths : Array Exclusion := #[
  ⟨"test/built-ins/eval/", "`eval` needs a parser at run time, and the evaluator has none"⟩,
  ⟨"test/built-ins/Date/", "`Date` is not in the realm"⟩,
  ⟨"test/built-ins/RegExp/", "regular expressions are not modeled"⟩,
  ⟨"test/built-ins/RegExpStringIteratorPrototype/", "regular expressions are not modeled"⟩,
  ⟨"test/built-ins/Proxy/", "`Proxy` is not modeled: every object here is ordinary"⟩,
  ⟨"test/built-ins/Reflect/", "the `Reflect` namespace is not in the realm"⟩,
  ⟨"test/built-ins/Map/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/MapIteratorPrototype/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/Set/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/SetIteratorPrototype/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/WeakMap/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/WeakSet/", "the keyed collections are not in the realm"⟩,
  ⟨"test/built-ins/WeakRef/", "there is no garbage collector to observe"⟩,
  ⟨"test/built-ins/FinalizationRegistry/", "there is no garbage collector to observe"⟩,
  ⟨"test/built-ins/Promise/", "promises need the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/BigInt/", "BigInt is not a value of the model"⟩,
  ⟨"test/language/literals/bigint/", "BigInt is not a value of the model"⟩,
  ⟨"test/built-ins/TypedArray/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/TypedArrayConstructors/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/Uint8Array/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/ArrayBuffer/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/SharedArrayBuffer/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/DataView/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/Atomics/", "typed arrays and their buffers are not modeled"⟩,
  ⟨"test/built-ins/GeneratorFunction/", "generators are not modeled"⟩,
  ⟨"test/built-ins/GeneratorPrototype/", "generators are not modeled"⟩,
  ⟨"test/language/expressions/generators/", "generators are not modeled"⟩,
  ⟨"test/language/statements/generators/", "generators are not modeled"⟩,
  ⟨"test/language/expressions/yield/", "generators are not modeled"⟩,
  ⟨"test/built-ins/AsyncGeneratorFunction/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/AsyncGeneratorPrototype/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/AsyncIteratorPrototype/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/AsyncFromSyncIteratorPrototype/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/language/expressions/async-generator/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/language/statements/async-generator/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/Array/fromAsync/", "async needs the job queue, which is not modeled"⟩,
  ⟨"test/built-ins/DisposableStack/", "explicit resource management is not modeled"⟩,
  ⟨"test/built-ins/AsyncDisposableStack/", "explicit resource management is not modeled"⟩,
  ⟨"test/built-ins/SuppressedError/", "explicit resource management is not modeled"⟩,
  ⟨"test/language/statements/await-using/", "explicit resource management is not modeled"⟩]

/-- `features` tags that put a test outside the model wherever it sits. A
tag is listed only when no test carrying it passes, in `test/language` or
`test/built-ins`. That is why `Reflect`, `Reflect.construct`,
`async-functions`, and `explicit-resource-management` are not here, though
directories of theirs are paths above. `Float16Array` is not here either:
the tag also marks `Math.f16round`, which needs no typed array. -/
def outOfScopeFeatures : Array Exclusion := #[
  ⟨"Proxy", "`Proxy` is not modeled: every object here is ordinary"⟩,
  ⟨"generators", "generators are not modeled"⟩,
  ⟨"async-iteration", "async needs the job queue, which is not modeled"⟩,
  ⟨"Array.fromAsync", "async needs the job queue, which is not modeled"⟩,
  ⟨"Promise", "promises need the job queue, which is not modeled"⟩,
  ⟨"BigInt", "BigInt is not a value of the model"⟩,
  ⟨"TypedArray", "typed arrays and their buffers are not modeled"⟩,
  ⟨"ArrayBuffer", "typed arrays and their buffers are not modeled"⟩,
  ⟨"SharedArrayBuffer", "typed arrays and their buffers are not modeled"⟩,
  ⟨"resizable-arraybuffer", "typed arrays and their buffers are not modeled"⟩,
  ⟨"DataView", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Atomics", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Float32Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Float64Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Int8Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Int16Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Int32Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Uint8Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Uint8ClampedArray", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Uint16Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Uint32Array", "typed arrays and their buffers are not modeled"⟩,
  ⟨"Map", "the keyed collections are not in the realm"⟩,
  ⟨"Set", "the keyed collections are not in the realm"⟩,
  ⟨"WeakMap", "the keyed collections are not in the realm"⟩,
  ⟨"WeakSet", "the keyed collections are not in the realm"⟩,
  ⟨"WeakRef", "there is no garbage collector to observe"⟩,
  ⟨"FinalizationRegistry", "there is no garbage collector to observe"⟩,
  ⟨"regexp-dotall", "regular expressions are not modeled"⟩,
  ⟨"regexp-duplicate-named-groups", "regular expressions are not modeled"⟩,
  ⟨"regexp-lookbehind", "regular expressions are not modeled"⟩,
  ⟨"regexp-match-indices", "regular expressions are not modeled"⟩,
  ⟨"regexp-modifiers", "regular expressions are not modeled"⟩,
  ⟨"regexp-named-groups", "regular expressions are not modeled"⟩,
  ⟨"regexp-unicode-property-escapes", "regular expressions are not modeled"⟩,
  ⟨"regexp-v-flag", "regular expressions are not modeled"⟩,
  ⟨"RegExp.escape", "regular expressions are not modeled"⟩,
  ⟨"String.prototype.matchAll", "`matchAll` builds a regular expression, and those are not modeled"⟩,
  ⟨"cross-realm", "there is one realm: `$262.createRealm` is a host hook the decoder refuses"⟩,
  ⟨"json-parse-with-source", "a stage-3 proposal, not in ECMA-262"⟩,
  ⟨"nonextensible-applies-to-private", "a stage-3 proposal, not in ECMA-262"⟩]

/-- Harness files that put a test outside the model, whatever it is tagged
with. Checked before the includes are read, so none of these has to parse. -/
def outOfScopeIncludes : Array Exclusion := #[
  ⟨"nativeFunctionMatcher.js", "the matcher is a regular expression over source text the evaluator does not keep"⟩,
  ⟨"regExpUtils.js", "regular expressions are not modeled"⟩,
  ⟨"testTypedArray.js", "typed arrays and their buffers are not modeled"⟩,
  ⟨"detachArrayBuffer.js", "typed arrays and their buffers are not modeled"⟩,
  ⟨"resizableArrayBufferUtils.js", "typed arrays and their buffers are not modeled"⟩]

/-- The first exclusion that covers the test at `relPath` whose front
matter is `front`: a path it is under, then a feature it is tagged with,
then a harness file it includes. -/
def outOfScope? (relPath : String) (front : FrontMatter) : Option Exclusion :=
  (outOfScopePaths.find? fun e => relPath.startsWith e.key)
  <|> (outOfScopeFeatures.find? fun e => front.features.contains e.key)
  <|> (outOfScopeIncludes.find? fun e => front.includes.contains e.key)

/-- What the runner does with one test. `negative` is the phase and class
a negative test must fail with: `parse`, settled by lemma's answer, or
`runtime`, settled by the evaluator's. -/
inductive Plan where
  | run (source : String) (negative : Option Negative)
  | notRun (reason : NotRunReason)
  | skip (reason : SkipReason)
deriving Repr, BEq, Inhabited

/-- The two preludes every non-`raw` test gets, in this order. -/
def preludes : List String := ["sta.js", "assert.js"]

/-- Leading white space, line comments, and block comments. -/
partial def skipTrivia : List Char → List Char
  | c :: rest => if jsSpace c then skipTrivia rest else
    match c, rest with
    | '/', '/' :: body =>
      -- `//[^\n]*\n`: a line comment counts only with its newline.
      match body.dropWhile (· != '\n') with
      | '\n' :: after => skipTrivia after
      | _ => c :: rest
    | '/', '*' :: body => closeBlock body (c :: rest)
    | _, _ => c :: rest
  | [] => []
where
  /-- After `/*`: past the first `*/`, or `start` when there is none. -/
  closeBlock : List Char → List Char → List Char
    | '*' :: '/' :: after, _ => skipTrivia after
    | _ :: more, start => closeBlock more start
    | [], start => start

/-- Whether the text's first token is a `"use strict"` directive. -/
def startsStrict (source : String) : Bool :=
  let cs := skipTrivia source.toList
  let after (directive : String) : Option (List Char) :=
    if (String.ofList cs).startsWith directive then some (cs.drop directive.length) else none
  match after "\"use strict\"" <|> after "'use strict'" with
  | some rest => (rest.dropWhile jsSpace).head? == some ';'
  | none => false

/-- The test at `relPath` (relative to the test262 root, `/`-separated),
whose text is `source`. `readHarness` reads one file of the checkout's
`harness/`, none when it is not there; a missing include is the error. -/
def planTest (relPath source : String) (readHarness : String → IO (Option String)) :
    IO (Except String Plan) := do
  -- A test can be several of these at once; the first explains it best.
  if relPath.startsWith "test/intl402/" then return .ok (.skip .intl402)
  if isAnnexB relPath then return .ok (.skip .annexB)
  let front := parseFrontMatter source
  let negative := front.negative
  if let some { phase := "resolution", .. } := negative then
    return .ok (.skip .resolutionNegative)
  if (outOfScope? relPath front).isSome then return .ok (.skip .outOfScope)
  if front.flags.contains "module" then return .ok (.notRun .module)
  if front.flags.contains "raw" then
    -- No harness and no modification: a raw test not already strict cannot run here.
    if !startsStrict source then return .ok (.notRun .raw)
    return .ok (.run source negative)
  if front.flags.contains "noStrict" then return .ok (.notRun .noStrict)
  if front.flags.contains "async" then return .ok (.notRun .async)
  -- `onlyStrict` and the unflagged default are the same run here.
  let mut parts := #["\"use strict\";"]
  for name in preludes ++ front.includes.toList do
    match ← readHarness name with
    | some text => parts := parts.push text
    | none => return .error s!"no harness file {name}"
  return .ok (.run ("\n".intercalate (parts.push source).toList) negative)

/-- A `.js` file that is a test rather than a module fixture. -/
def isTest (name : String) : Bool :=
  name.endsWith ".js" && !name.endsWith "_FIXTURE.js"

/-- A slice as `path.relative` spells it: no empty or `.` components. -/
def normalizeSlice (slice : String) : String :=
  "/".intercalate ((slice.splitOn "/").filter fun c => c != "" && c != ".")

/-- Every test under each slice, sorted, as `/`-separated paths relative to
the test262 root. A slice is a directory or a single file; one that is
neither is an error. -/
def listTests (root : FilePath) (slices : Array String) : IO (Array String) := do
  let mut out := #[]
  for slice in slices do
    let rel := normalizeSlice slice
    let absolute := root / rel
    if ← absolute.isDir then
      let prefix_ := s!"{absolute}/"
      for p in ← absolute.walkDir do
        if ← p.isDir then continue
        let some name := p.fileName | continue
        if isTest name then
          out := out.push s!"{rel}/{(toString p).drop prefix_.length}"
    else if ← absolute.pathExists then
      if isTest (absolute.fileName.getD "") then out := out.push rel
    else
      throw (IO.userError s!"no slice {slice} in {root}")
  return out.qsort (· < ·)

/-- A test's directory: its path less the last component, `.` at the root. -/
def directoryOf (relPath : String) : String :=
  match (relPath.splitOn "/").dropLast with
  | [] => "."
  | parts => "/".intercalate parts

end Tarski.Test262

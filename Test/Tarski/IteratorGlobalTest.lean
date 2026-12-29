import Tarski.Eval
import Tarski.Format

/-! `Iterator`, the global: its constructor, `Iterator.prototype.constructor`,
and `Iterator.from` (27.1.3).

`Iterator.prototype` *is* `%IteratorPrototype%`, the object every
iterator in the realm already inherits from, so naming it changes no
iterator: what this file pins is the name, the abstract constructor, and
the one static method.

The constructor is **abstract** (27.1.3.1.1): a plain call and a `new` on
`Iterator` itself both refuse, and only a `new` whose NewTarget is
something else — a subclass — allocates. `constructor` on the prototype
is an **accessor** whose setter is SetterThatIgnoresPrototypeProperties,
the same shape `@@toStringTag` has there
(`Test/Tarski/ArrayIteratorTest.lean`).

`Iterator.from` answers its argument's own iterator when that iterator
already inherits from `Iterator.prototype`, and otherwise a **wrapper**
whose `next` and `return` forward to it. The wrapper reads the
underlying `next` once, when it is made, and `return` anew each time. -/

open Tarski

/-- What the binary would print, so a case reads as its own stdout. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

private def num (x : Float) : Expr := .numLit x

/-- `const <n> = <e>;` -/
private def «let» (n : String) (e : Expr) : Stmt :=
  .varDecl .«const» [{ target := n, init := some e }]

/-- `let <n> = <e>;`, for a binding a case assigns to. -/
private def letMut (n : String) (e : Expr) : Stmt :=
  .varDecl .«let» [{ target := n, init := some e }]

private def iter : Expr := .ident "Iterator"

/-- `Iterator.prototype`. -/
private def iterProto : Expr := .member iter "prototype"

/-- `Object.getPrototypeOf(<e>)`. -/
private def protoOf (e : Expr) : Expr :=
  .call (.member (.ident "Object") "getPrototypeOf") [e]

/-- `Object.getOwnPropertyDescriptor(<o>, "<k>")`. -/
private def descOf (o : Expr) (k : String) : Expr :=
  .call (.member (.ident "Object") "getOwnPropertyDescriptor") [o, .strLit k]

/-- `<e>.join()`. -/
private def joined (e : Expr) : Expr := .call (.member e "join") []

/-- `Iterator.from(<e>)`. -/
private def «from» (e : Expr) : Expr := .call (.member iter "from") [e]

/-- `{ value: <v>, done: <d> }`. -/
private def result (v d : Expr) : Expr := .objectLit [.init "value" v, .init "done" d]

/-! ## The constructor -/

-- A function named `Iterator` of length 0, an ordinary function object.
#guard outcome
    [ .exprStmt (joined (.arrayLit
        [ .unary .typeof iter, .member iter "name", .member iter "length",
          .binary .strictEq (protoOf iter) (.member (.ident "Function") "prototype") ])) ]
  == "function,Iterator,0,true"

-- `Iterator.prototype` is the object an array iterator's prototype
-- inherits from, and the property has no attribute at all.
#guard outcome
    [ .exprStmt (.binary .strictEq iterProto
        (protoOf (protoOf (.call (.member (.arrayLit []) "values") [])))) ]
  == "true"
#guard outcome
    [ «let» "d" (descOf iter "prototype"),
      .exprStmt (joined (.arrayLit
        [ .member (.ident "d") "writable", .member (.ident "d") "enumerable",
          .member (.ident "d") "configurable" ])) ]
  == "false,false,false"

-- Abstract: neither a call nor a direct `new`.
#guard outcome [.exprStmt (.call iter [])]
  == "uncaught: TypeError: Constructor Iterator requires 'new'"
#guard outcome [.exprStmt (.new iter [])]
  == "uncaught: TypeError: Abstract class Iterator not directly constructable"

-- A subclass constructs, and its instances are the subclass's.
#guard outcome
    [ .classDecl "C" { name := some "C", superClass := some iter, elements := [] },
      «let» "c" (.new (.ident "C") []),
      .exprStmt (joined (.arrayLit
        [ .binary .instanceof (.ident "c") iter,
          .binary .instanceof (.ident "c") (.ident "C"),
          .binary .strictEq (protoOf (.ident "c")) (.member (.ident "C") "prototype"),
          .binary .strictEq (protoOf (.member (.ident "C") "prototype")) iterProto ])) ]
  == "true,true,true,true"

-- A subclass instance is iterable through the inherited `@@iterator`.
#guard outcome
    [ .classDecl "C" { name := some "C", superClass := some iter, elements := [] },
      «let» "c" (.new (.ident "C") []),
      .exprStmt (.binary .strictEq
        (.call (.index (.ident "c") (.member (.ident "Symbol") "iterator")) [])
        (.ident "c")) ]
  == "true"

/-! ## `Iterator.prototype.constructor` -/

#guard outcome [.exprStmt (.binary .strictEq (.member iterProto "constructor") iter)]
  == "true"
-- The descriptor: an accessor, not enumerable, configurable.
#guard outcome
    [ «let» "d" (descOf iterProto "constructor"),
      .exprStmt (joined (.arrayLit
        [ .unary .typeof (.member (.ident "d") "get"),
          .unary .typeof (.member (.ident "d") "set"),
          .member (.ident "d") "enumerable",
          .member (.ident "d") "configurable",
          .member (.member (.ident "d") "get") "name",
          .member (.member (.ident "d") "set") "name",
          .member (.member (.ident "d") "set") "length",
          .binary .strictEq (.call (.member (.member (.ident "d") "get") "call") []) iter ])) ]
  == "function,function,false,true,get constructor,set constructor,1,true"
-- The setter off an object, and on the home object, refuses.
#guard outcome
    [ .exprStmt (.call (.member (.member (descOf iterProto "constructor") "set") "call")
        [.undefLit, .strLit "x"]) ]
  == "uncaught: TypeError: Cannot set properties of undefined (setting 'constructor')"
#guard outcome [.exprStmt (.assign (.member iterProto "constructor") (.strLit "x"))]
  == "uncaught: TypeError: Cannot assign to read only property 'constructor' of object '#<Object>'"
-- A receiver with no own `constructor` gets one *defined*, enumerable
-- and all, and the home's stays.
#guard outcome
    [ «let» "o" (.call (.member (.ident "Object") "create") [iterProto]),
      .exprStmt (.assign (.member (.ident "o") "constructor") (.strLit "Mine")),
      «let» "d" (descOf (.ident "o") "constructor"),
      .exprStmt (joined (.arrayLit
        [ .member (.ident "d") "value", .member (.ident "d") "writable",
          .member (.ident "d") "enumerable", .member (.ident "d") "configurable",
          .binary .strictEq (.member iterProto "constructor") iter ])) ]
  == "Mine,true,true,true,true"
-- A receiver with its own takes an ordinary write.
#guard outcome
    [ «let» "o" (.objectLit [.init "constructor" (.strLit "a")]),
      .exprStmt (.call (.member (.member (descOf iterProto "constructor") "set") "call")
        [.ident "o", .strLit "b"]),
      .exprStmt (.member (.ident "o") "constructor") ]
  == "b"

/-! ## `Iterator.from` -/

#guard outcome
    [ .exprStmt (joined (.arrayLit
        [ .unary .typeof (.member iter "from"), .member (.member iter "from") "name",
          .member (.member iter "from") "length" ])) ]
  == "function,from,1"

-- An iterator that already inherits from `Iterator.prototype` is
-- answered as it is; an iterable is asked for its iterator first.
#guard outcome
    [ «let» "it" (.call (.member (.arrayLit [num 1.0]) "values") []),
      .exprStmt (.binary .strictEq («from» (.ident "it")) (.ident "it")) ]
  == "true"
#guard outcome
    [ «let» "it" («from» (.arrayLit [num 7.0, num 8.0])),
      .exprStmt (joined (.arrayLit
        [ .binary .instanceof (.ident "it") iter,
          .member (.call (.member (.ident "it") "next") []) "value",
          .member (.call (.member (.ident "it") "next") []) "value",
          .member (.call (.member (.ident "it") "next") []) "done" ])) ]
  == "true,7,8,true"

-- A string primitive is iterated; any other primitive is refused.
#guard outcome
    [ .exprStmt (.member (.call (.member («from» (.strLit "ab")) "next") []) "value") ]
  == "a"
#guard outcome [.exprStmt («from» (num 5.0))]
  == "uncaught: TypeError: Iterator.from called on non-object"
#guard outcome [.exprStmt («from» .undefLit)]
  == "uncaught: TypeError: Iterator.from called on non-object"

-- An `@@iterator` that is not callable, and one answering a primitive.
#guard outcome
    [ .exprStmt («from» (.objectLit
        [.init (.computed (.member (.ident "Symbol") "iterator")) (num 1.0)])) ]
  == "uncaught: TypeError: not a function"
#guard outcome
    [ .exprStmt («from» (.objectLit
        [.init (.computed (.member (.ident "Symbol") "iterator"))
          (.arrow [] (.expr (num 1.0)))])) ]
  == "uncaught: TypeError: Result of the Symbol.iterator method is not an object"

/-- `{ next() { return r; } }` over a `r` the case declares: an iterator
with no `@@iterator` and no link to `Iterator.prototype`. -/
private def bare : Expr :=
  .objectLit [.method .method "next" [] [.returnStmt (some (.ident "r"))]]

-- An object with no `@@iterator` is taken as the iterator itself, and
-- wrapped: the wrapper is a new object two links below `Iterator.prototype`
-- whose `next` forwards, answering the very result object it was given.
#guard outcome
    [ «let» "r" (result (num 1.0) (.boolLit false)),
      «let» "o" bare,
      «let» "w" («from» (.ident "o")),
      .exprStmt (joined (.arrayLit
        [ .binary .strictEq (.ident "w") (.ident "o"),
          .binary .instanceof (.ident "w") iter,
          .binary .strictEq (protoOf (protoOf (.ident "w"))) iterProto,
          .binary .strictEq (.call (.member (.ident "w") "next") []) (.ident "r"),
          .member (.member (protoOf (.ident "w")) "next") "name",
          .member (.member (protoOf (.ident "w")) "return") "name",
          .member (.member (protoOf (.ident "w")) "next") "length",
          .member (.member (protoOf (.ident "w")) "return") "length" ])) ]
  == "false,true,true,true,next,return,0,0"

-- The wrapper's prototype is one object, shared.
#guard outcome
    [ «let» "r" (.objectLit []),
      .exprStmt (.binary .strictEq (protoOf («from» bare)) (protoOf («from» bare))) ]
  == "true"

-- `next` is read once, when the wrapper is made: replacing it afterwards
-- changes nothing.
#guard outcome
    [ «let» "r" (result (num 1.0) (.boolLit false)),
      «let» "o" bare,
      «let» "w" («from» (.ident "o")),
      .exprStmt (.assign (.member (.ident "o") "next")
        (.arrow [] (.expr (result (num 2.0) (.boolLit false))))),
      .exprStmt (.member (.call (.member (.ident "w") "next") []) "value") ]
  == "1"

-- `return` with nothing underneath answers a finished result …
#guard outcome
    [ «let» "r" (.objectLit []),
      «let» "x" (.call (.member («from» bare) "return") []),
      .exprStmt (joined (.arrayLit
        [ .binary .strictEq (.member (.ident "x") "value") .undefLit,
          .member (.ident "x") "done" ])) ]
  == "true,true"
-- … and with one, calls it on the underlying iterator and answers what
-- it answered, read anew on each call.
#guard outcome
    [ «let» "r" (.objectLit []),
      letMut "calls" (num 0.0),
      «let» "o" bare,
      «let» "w" («from» (.ident "o")),
      .exprStmt (.assign (.member (.ident "o") "return")
        (.funcExpr none []
          [ .exprStmt (.compoundAssign .add (.ident "calls") (num 1.0)),
            .returnStmt (some (.binary .strictEq .this (.ident "o"))) ])),
      «let» "x" (.call (.member (.ident "w") "return") []),
      .exprStmt (joined (.arrayLit [.ident "x", .ident "calls"])) ]
  == "true,1"

-- Both methods refuse a receiver that is not a wrapper.
#guard outcome
    [ «let» "r" (.objectLit []),
      .exprStmt (.call (.member (.member (protoOf («from» bare)) "next") "call")
        [.objectLit []]) ]
  == "uncaught: TypeError: next method called on incompatible receiver [object Object]"
#guard outcome
    [ «let» "r" (.objectLit []),
      .exprStmt (.call (.member (.member (protoOf («from» bare)) "return") "call")
        [num 1.0]) ]
  == "uncaught: TypeError: return method called on incompatible receiver 1"

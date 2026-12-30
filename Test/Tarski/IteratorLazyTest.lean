import Tarski.Eval
import Tarski.Format

/-! The lazy helpers of `Iterator.prototype` (27.1.4): `map`, `filter`,
`take`, `drop`, and `flatMap`, and the object each answers.

A lazy helper does nothing to its receiver when it is called but read
`next`: it answers an **Iterator Helper**, an object whose prototype is
`%IteratorHelperPrototype%` and whose `next` runs the receiver one
answer's worth at a time.

The specification writes each helper as a generator body, and what that
buys is a state: *not started*, *suspended at a yield*, *running*, or
*completed*. This file pins what each state does.

- `next` while running — from inside the helper's own callback — is a
  `TypeError`; `next` once completed answers a finished result forever.
- A throw out of a step completes the helper.
- `return` before the first `next` completes the helper and closes the
  receiver; `return` at a yield closes the receiver (for `flatMap`, the
  inner iterator and then the receiver); `return` once completed does
  nothing, so a receiver that ran out is never closed.
- `take` is the one helper that closes its receiver on its own: asked
  for one more than its limit, it closes and finishes. -/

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

/-- A plain parameter. -/
private def p (n : String) : Param := { target := n, default := none }

/-- `<e>.join()`. -/
private def joined (e : Expr) : Expr := .call (.member e "join") []

/-- `<it>.<m>(<args>)`. -/
private def send (it : Expr) (m : String) (args : List Expr) : Expr :=
  .call (.member it m) args

/-- `[1, 2, 3].values()`. -/
private def oneTwoThree : Expr :=
  .call (.member (.arrayLit [num 1.0, num 2.0, num 3.0]) "values") []

/-- `<it>.toArray().join()`: a helper run to its end. -/
private def drained (it : Expr) : Expr := joined (send it "toArray" [])

/-- `Object.getPrototypeOf(<e>)`. -/
private def protoOf (e : Expr) : Expr :=
  .call (.member (.ident "Object") "getPrototypeOf") [e]

/-- `v => v * 2`. -/
private def twice : Expr := .arrow [p "v"] (.expr (.binary .mul (.ident "v") (num 2.0)))

/-- `v => v > <n>`. -/
private def over (n : Float) : Expr :=
  .arrow [p "v"] (.expr (.binary .gt (.ident "v") (num n)))

/-- `log.push("<s>")`. -/
private def note (s : String) : Stmt :=
  .exprStmt (.call (.member (.ident "log") "push") [.strLit s])

/-- `const log = [];` -/
private def logEmpty : Stmt := «let» "log" (.arrayLit [])

/-- An endless iterator of ones, inheriting from `Iterator.prototype`,
whose `next` and `return` each note themselves in `log`. -/
private def endless : Expr :=
  .objectLit
    [ .proto (.member (.ident "Iterator") "prototype"),
      .method .method "next" []
        [ note "next",
          .returnStmt (some (.objectLit
            [.init "value" (num 1.0), .init "done" (.boolLit false)])) ],
      .method .method "return" [] [note "return", .returnStmt (some (.objectLit []))] ]

/-- `try { <body> } catch (e) { log.push(e.name ?? e) }`, noting a
thrown error by its `name` and a thrown string as itself. -/
private def noting (body : List Stmt) : Stmt :=
  .tryStmt body
    (some { param := some "e", body :=
      [.exprStmt (.call (.member (.ident "log") "push")
        [.logical .coalesce (.member (.ident "e") "name") (.ident "e")])] }) none

/-- `<it>.next().done`. -/
private def doneOf (it : Expr) : Expr := .member (send it "next" []) "done"

/-! ## What each answers -/

#guard outcome [.exprStmt (drained (send oneTwoThree "map" [twice]))] == "2,4,6"
#guard outcome [.exprStmt (drained (send oneTwoThree "filter" [over 1.0]))] == "2,3"
#guard outcome [.exprStmt (drained (send oneTwoThree "take" [num 2.0]))] == "1,2"
#guard outcome [.exprStmt (drained (send oneTwoThree "take" [num 0.0]))] == ""
#guard outcome [.exprStmt (drained (send oneTwoThree "take" [num 9.0]))] == "1,2,3"
#guard outcome [.exprStmt (drained (send oneTwoThree "drop" [num 1.0]))] == "2,3"
#guard outcome [.exprStmt (drained (send oneTwoThree "drop" [num 9.0]))] == ""
#guard outcome [.exprStmt (drained (send oneTwoThree "drop" [num 0.0]))] == "1,2,3"
#guard outcome
    [ .exprStmt (drained (send oneTwoThree "flatMap"
        [.arrow [p "v"] (.expr (.arrayLit [.ident "v", .binary .mul (.ident "v") (num 10.0)]))])) ]
  == "1,10,2,20,3,30"
-- They chain, each helper being an iterator.
#guard outcome
    [ .exprStmt (drained (send (send (send oneTwoThree "map" [twice]) "filter" [over 2.0])
        "take" [num 1.0])) ]
  == "4"

-- The callback is handed the value and a running index — which for
-- `filter` counts every value, kept or not.
#guard outcome
    [ .exprStmt (drained (send oneTwoThree "map"
        [.arrow [p "v", p "i"] (.expr (.binary .add
          (.binary .mul (.ident "v") (num 10.0)) (.ident "i")))])) ]
  == "10,21,32"
#guard outcome
    [ «let» "seen" (.arrayLit []),
      .exprStmt (drained (send oneTwoThree "filter"
        [.arrow [p "v", p "i"] (.block
          [ .exprStmt (.call (.member (.ident "seen") "push") [.ident "i"]),
            .returnStmt (some (.binary .gt (.ident "v") (num 2.0))) ])])),
      .exprStmt (joined (.ident "seen")) ]
  == "0,1,2"

-- The limit goes through ToNumber and is truncated; an infinite one
-- takes everything.
#guard outcome [.exprStmt (drained (send oneTwoThree "take" [.strLit "2.9"]))] == "1,2"
#guard outcome
    [.exprStmt (drained (send oneTwoThree "take" [.member (.ident "Number") "POSITIVE_INFINITY"]))]
  == "1,2,3"

-- `flatMap` flattens one level, an iterator as well as an iterable, and
-- refuses a mapper result that is a primitive — a string included.
#guard outcome
    [ .exprStmt (drained (send oneTwoThree "flatMap"
        [.arrow [p "v"] (.expr (.call (.member (.arrayLit [.ident "v"]) "values") []))])) ]
  == "1,2,3"
#guard outcome
    [ .exprStmt (.call (.member (.ident "Array") "isArray")
        [.member (send (send oneTwoThree "flatMap"
          [.arrow [] (.expr (.arrayLit [.arrayLit [num 7.0]]))]) "next" []) "value"]) ]
  == "true"
#guard outcome
    [.exprStmt (send (send oneTwoThree "flatMap" [.arrow [] (.expr (.strLit "ab"))]) "next" [])]
  == "uncaught: TypeError: Iterator.prototype.flatMap mapper result is not an object"

-- A limit is refused by its integer part: `-0.5` is 0, and a finite
-- limit past 2^53 - 1 is out of range where an infinite one is not.
#guard outcome [.exprStmt (drained (send oneTwoThree "take" [.unary .neg (num 0.5)]))] == ""
#guard outcome [.exprStmt (send oneTwoThree "drop" [num 9007199254740992.0])]
  == "uncaught: RangeError: Iterator limit must be a non-negative number"

/-! ## The helper object -/

-- One prototype for every helper, inheriting from `Iterator.prototype`,
-- with `next`, `return`, and a read-only tag.
#guard outcome
    [ «let» "h" (protoOf (send oneTwoThree "map" [twice])),
      «let» "d" (.call (.member (.ident "Object") "getOwnPropertyDescriptor")
        [.ident "h", .member (.ident "Symbol") "toStringTag"]),
      .exprStmt (joined (.arrayLit
        [ .binary .strictEq (.ident "h") (protoOf (send oneTwoThree "take" [num 1.0])),
          .binary .strictEq (.ident "h") (protoOf (send oneTwoThree "flatMap" [twice])),
          .binary .strictEq (protoOf (.ident "h")) (.member (.ident "Iterator") "prototype"),
          .member (.member (.ident "h") "next") "name",
          .member (.member (.ident "h") "next") "length",
          .member (.member (.ident "h") "return") "name",
          .member (.member (.ident "h") "return") "length",
          .member (.ident "d") "value", .member (.ident "d") "writable",
          .member (.ident "d") "enumerable", .member (.ident "d") "configurable" ])) ]
  == "true,true,true,next,0,return,0,Iterator Helper,false,false,true"
#guard outcome
    [ .exprStmt (.call (.member (.member (.member (.ident "Object") "prototype") "toString")
        "call") [send oneTwoThree "map" [twice]]) ]
  == "[object Iterator Helper]"

#guard outcome
    [ .exprStmt (joined (.arrayLit
        ((["map", "filter", "take", "drop", "flatMap"].map fun m =>
            let f : Expr := .member (.member (.ident "Iterator") "prototype") m
            [.member f "name", .member f "length"]).flatten))) ]
  == "map,1,filter,1,take,1,drop,1,flatMap,1"

-- Both methods refuse a receiver that is not a helper.
#guard outcome
    [ .exprStmt (.call (.member (.member (protoOf (send oneTwoThree "map" [twice])) "next")
        "call") [num 1.0]) ]
  == "uncaught: TypeError: next method called on incompatible receiver 1"
#guard outcome
    [ .exprStmt (.call (.member (.member (protoOf (send oneTwoThree "map" [twice])) "return")
        "call") [.objectLit []]) ]
  == "uncaught: TypeError: return method called on incompatible receiver [object Object]"

/-! ## The entry -/

-- Making a helper reads nothing but `next`: no step is taken.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "map" [twice]),
      .exprStmt (.member (.ident "log") "length") ]
  == "0"

#guard outcome
    [.exprStmt (.call (.member (.member (.member (.ident "Iterator") "prototype") "map") "call")
      [num 1.0, twice])]
  == "uncaught: TypeError: Iterator.prototype.map called on non-object"

-- A callback that is not callable, and a limit that is not a
-- non-negative number, each close the receiver first.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send endless "map" [.objectLit []])],
      noting [.exprStmt (send endless "filter" [])],
      noting [.exprStmt (send endless "flatMap" [num 1.0])],
      noting [.exprStmt (send endless "take" [.unary .neg (num 1.0)])],
      noting [.exprStmt (send endless "drop" [.member (.ident "Number") "NaN"])],
      noting [.exprStmt (send endless "take" [])],
      .exprStmt (joined (.ident "log")) ]
  == "return,TypeError,return,TypeError,return,TypeError,return,RangeError,return,RangeError,return,RangeError"
-- A limit whose conversion throws closes the receiver too.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send endless "take"
        [.objectLit [.method .method "valueOf" [] [.throwStmt (.strLit "from valueOf")]]])],
      .exprStmt (joined (.ident "log")) ]
  == "return,from valueOf"

/-! ## The states -/

-- Completed: a finished result, again and again, and no close.
#guard outcome
    [ «let» "h" (send oneTwoThree "take" [num 9.0]),
      .exprStmt (send (.ident "h") "toArray" []),
      .exprStmt (joined (.arrayLit
        [ doneOf (.ident "h"), doneOf (.ident "h"),
          .binary .strictEq (.member (send (.ident "h") "next" []) "value") .undefLit,
          .member (send (.ident "h") "return" []) "done" ])) ]
  == "true,true,true,true"

-- Running: `next` and `return` from inside the helper's own callback.
#guard outcome
    [ logEmpty,
      letMut "h" .undefLit,
      .exprStmt (.assign (.ident "h") (send oneTwoThree "map"
        [.arrow [p "v"] (.block
          [ noting [.exprStmt (send (.ident "h") "next" [])],
            noting [.exprStmt (send (.ident "h") "return" [])],
            .returnStmt (some (.ident "v")) ])])),
      «let» "r" (send (.ident "h") "next" []),
      .exprStmt (joined (.arrayLit [joined (.ident "log"), .member (.ident "r") "value"])) ]
  == "TypeError,TypeError,1"

-- A callback that throws closes the receiver and completes the helper.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "map" [.arrow [] (.block [.throwStmt (.strLit "boom")])]),
      noting [.exprStmt (send (.ident "h") "next" [])],
      .exprStmt (.call (.member (.ident "log") "push") [doneOf (.ident "h")]),
      .exprStmt (joined (.ident "log")) ]
  == "next,return,boom,true"

-- `return` before the first `next`: the receiver is closed, never
-- stepped, and the helper is completed.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "filter" [over 0.0]),
      «let» "r" (send (.ident "h") "return" []),
      .exprStmt (.call (.member (.ident "log") "push")
        [.member (.ident "r") "done", doneOf (.ident "h")]),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (joined (.ident "log")) ]
  == "return,true,true"

-- `return` at a yield closes the receiver, once.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "map" [twice]),
      .exprStmt (send (.ident "h") "next" []),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (.call (.member (.ident "log") "push") [doneOf (.ident "h")]),
      .exprStmt (joined (.ident "log")) ]
  == "next,return,true"

-- `take` closes its receiver itself when asked past its limit, and only
-- then.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "take" [num 1.0]),
      .exprStmt (send (.ident "h") "next" []),
      note "|",
      .exprStmt (.call (.member (.ident "log") "push") [doneOf (.ident "h")]),
      .exprStmt (.call (.member (.ident "log") "push") [doneOf (.ident "h")]),
      .exprStmt (joined (.ident "log")) ]
  == "next,|,return,true,true"

-- `drop` steps past its limit on the first `next`.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "drop" [num 2.0]),
      .exprStmt (send (.ident "h") "next" []),
      .exprStmt (joined (.ident "log")) ]
  == "next,next,next"

/-- An inner iterator for `flatMap` that never runs out and notes its
`return` as `inner`. -/
private def inner : Expr :=
  .objectLit
    [ .method .method "next" []
        [.returnStmt (some (.objectLit
          [.init "value" (num 5.0), .init "done" (.boolLit false)]))],
      .method .method "return" [] [note "inner", .returnStmt (some (.objectLit []))] ]

-- `flatMap`'s `return` at a yield closes the inner iterator and then the
-- receiver.
#guard outcome
    [ logEmpty,
      «let» "h" (send endless "flatMap" [.arrow [] (.expr inner)]),
      «let» "v" (.member (send (.ident "h") "next" []) "value"),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (joined (.arrayLit [.ident "v", joined (.ident "log")])) ]
  == "5,next,inner,return"

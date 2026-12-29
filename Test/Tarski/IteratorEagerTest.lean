import Tarski.Eval
import Tarski.Format

/-! The eager methods of `Iterator.prototype` (27.1.4): `toArray`,
`forEach`, `some`, `every`, `find`, and `reduce`.

Each runs its receiver to the end, or to the step that settles the
answer, in one call. They share an entry and a rule about closing.

**The entry**, in the order the specification writes it: the receiver
must be an object; then the callback must be callable, and a receiver
whose callback is not gets **closed** — its `return` called — before the
`TypeError`; only then is `next` read, once.

**Closing**: an early answer (`some`, `every`, `find`) closes the
receiver, and so does a callback that throws. A receiver that runs out,
or that throws for itself, is not closed.

Every receiver here is either an array iterator, which inherits these
methods through `Iterator.prototype`, or an object literal whose
`__proto__` is `Iterator.prototype` and whose `return` a case can count. -/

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

/-- `[1, 2, 3].values()`. -/
private def oneTwoThree : Expr :=
  .call (.member (.arrayLit [num 1.0, num 2.0, num 3.0]) "values") []

/-- `[].values()`. -/
private def none' : Expr := .call (.member (.arrayLit []) "values") []

/-- `<it>.<m>(<args>)`. -/
private def send (it : Expr) (m : String) (args : List Expr) : Expr :=
  .call (.member it m) args

/-- `v => v > <n>`. -/
private def over (n : Float) : Expr :=
  .arrow [p "v"] (.expr (.binary .gt (.ident "v") (num n)))

/-- An endless iterator of ones, inheriting from `Iterator.prototype`,
whose `return` counts into `closed`. -/
private def endless : Expr :=
  .objectLit
    [ .proto (.member (.ident "Iterator") "prototype"),
      .method .method "next" []
        [.returnStmt (some (.objectLit
          [.init "value" (num 1.0), .init "done" (.boolLit false)]))],
      .method .method "return" []
        [ .exprStmt (.compoundAssign .add (.ident "closed") (num 1.0)),
          .returnStmt (some (.objectLit [])) ] ]

/-- `let closed = 0;` -/
private def closedZero : Stmt := letMut "closed" (num 0.0)

/-- `() => { throw "boom"; }` -/
private def thrower : Expr := .arrow [] (.block [.throwStmt (.strLit "boom")])

/-- `Iterator.prototype.<m>`. -/
private def method (m : String) : Expr :=
  .member (.member (.ident "Iterator") "prototype") m

/-! ## What each answers -/

#guard outcome [.exprStmt (joined (send oneTwoThree "toArray" []))] == "1,2,3"
#guard outcome
    [ .exprStmt (.call (.member (.ident "Array") "isArray") [send none' "toArray" []]) ]
  == "true"

-- `forEach` hands each value and its index, and answers `undefined`.
#guard outcome
    [ «let» "out" (.arrayLit []),
      «let» "r" (send oneTwoThree "forEach"
        [.arrow [p "v", p "i"] (.expr (.call (.member (.ident "out") "push")
          [.binary .add (.binary .mul (.ident "v") (num 10.0)) (.ident "i")]))]),
      .exprStmt (joined (.arrayLit [joined (.ident "out"),
        .binary .strictEq (.ident "r") .undefLit])) ]
  == "10,21,32,true"

#guard outcome
    [ .exprStmt (joined (.arrayLit
        [ send oneTwoThree "some" [over 2.0], send oneTwoThree "some" [over 3.0],
          send none' "some" [over 0.0],
          send oneTwoThree "every" [over 0.0], send oneTwoThree "every" [over 1.0],
          send none' "every" [over 9.0],
          send oneTwoThree "find" [over 1.0],
          .binary .strictEq (send oneTwoThree "find" [over 3.0]) .undefLit ])) ]
  == "true,false,false,true,false,true,2,true"

-- `some` and `every` answer a Boolean whatever the callback answered.
#guard outcome
    [ .exprStmt (joined (.arrayLit
        [ send oneTwoThree "some" [.arrow [] (.expr (.strLit "yes"))],
          send oneTwoThree "every" [.arrow [] (.expr (num 0.0))] ])) ]
  == "true,false"

-- `reduce`: with an initial value the index starts at 0; without one the
-- first value is the accumulator and the index starts at 1.
#guard outcome
    [ «let» "seen" (.arrayLit []),
      «let» "f" (.arrow [p "a", p "v", p "i"] (.block
        [ .exprStmt (.call (.member (.ident "seen") "push") [.ident "i"]),
          .returnStmt (some (.binary .add (.ident "a") (.ident "v"))) ])),
      «let» "x" (send oneTwoThree "reduce" [.ident "f", num 10.0]),
      «let» "y" (send oneTwoThree "reduce" [.ident "f"]),
      .exprStmt (joined (.arrayLit [.ident "x", .ident "y", joined (.ident "seen")])) ]
  == "16,6,0,1,2,1,2"
-- An initial value that is there counts even when it is `undefined`.
#guard outcome
    [ .exprStmt (.binary .strictEq
        (send none' "reduce" [.arrow [] (.expr (num 1.0)), .undefLit]) .undefLit) ]
  == "true"
#guard outcome [.exprStmt (send none' "reduce" [.arrow [] (.expr (num 1.0))])]
  == "uncaught: TypeError: Reduce of empty iterator with no initial value"

/-! ## Names and lengths -/

#guard outcome
    [ .exprStmt (joined (.arrayLit
        ((["toArray", "forEach", "some", "every", "find", "reduce"].map fun m =>
            [.member (method m) "name", .member (method m) "length"]).flatten))) ]
  == "toArray,0,forEach,1,some,1,every,1,find,1,reduce,1"

/-! ## The entry -/

-- A receiver that is not an object.
#guard outcome [.exprStmt (.call (.member (method "some") "call") [num 1.0, over 0.0])]
  == "uncaught: TypeError: Iterator.prototype.some called on non-object"
#guard outcome [.exprStmt (.call (.member (method "toArray") "call") [.undefLit])]
  == "uncaught: TypeError: Iterator.prototype.toArray called on non-object"

-- A callback that is not callable closes the receiver first, and `next`
-- is never read.
#guard outcome
    [ closedZero,
      «let» "it" (.objectLit
        [ .proto (.member (.ident "Iterator") "prototype"),
          .method .getter "next" [] [.throwStmt (.strLit "next was read")],
          .method .method "return" []
            [ .exprStmt (.compoundAssign .add (.ident "closed") (num 1.0)),
              .returnStmt (some (.objectLit [])) ] ]),
      letMut "caught" (.strLit ""),
      .tryStmt [.exprStmt (send (.ident "it") "every" [.objectLit []])]
        (some { param := some "e", body :=
          [.exprStmt (.assign (.ident "caught") (.member (.ident "e") "name"))] }) none,
      .tryStmt [.exprStmt (send (.ident "it") "reduce" [])]
        (some { param := some "e", body :=
          [.exprStmt (.compoundAssign .add (.ident "caught") (.member (.ident "e") "name"))] }) none,
      .exprStmt (joined (.arrayLit [.ident "caught", .ident "closed"])) ]
  == "TypeErrorTypeError,2"

-- `next` is read once, before the first step.
#guard outcome
    [ letMut "reads" (num 0.0),
      letMut "n" (num 0.0),
      «let» "it" (.objectLit
        [ .proto (.member (.ident "Iterator") "prototype"),
          .method .getter "next" []
            [ .exprStmt (.compoundAssign .add (.ident "reads") (num 1.0)),
              .returnStmt (some (.arrow [] (.block
                [ .exprStmt (.compoundAssign .add (.ident "n") (num 1.0)),
                  .returnStmt (some (.objectLit
                    [ .init "value" (.ident "n"),
                      .init "done" (.binary .gt (.ident "n") (num 3.0)) ])) ]))) ] ]),
      .exprStmt (joined (.arrayLit
        [joined (send (.ident "it") "toArray" []), .ident "reads"])) ]
  == "1,2,3,1"

/-! ## Closing -/

-- An early answer closes; the answer is the method's own.
#guard outcome
    [ closedZero,
      «let» "a" (send endless "some" [over 0.0]),
      «let» "b" (send endless "every" [over 5.0]),
      «let» "c" (send endless "find" [over 0.0]),
      .exprStmt (joined (.arrayLit [.ident "a", .ident "b", .ident "c", .ident "closed"])) ]
  == "true,false,1,3"

-- A callback that throws closes the receiver, and its throw is the one
-- that escapes — even when `return` throws too.
#guard outcome
    [ closedZero,
      letMut "caught" (.strLit ""),
      .tryStmt [.exprStmt (send endless "forEach" [thrower])]
        (some { param := some "e", body := [.exprStmt (.assign (.ident "caught") (.ident "e"))] }) none,
      .tryStmt [.exprStmt (send endless "reduce" [thrower, num 0.0])]
        (some { param := some "e", body :=
          [.exprStmt (.compoundAssign .add (.ident "caught") (.ident "e"))] }) none,
      .exprStmt (joined (.arrayLit [.ident "caught", .ident "closed"])) ]
  == "boomboom,2"
#guard outcome
    [ .exprStmt (send (.objectLit
        [ .proto (.member (.ident "Iterator") "prototype"),
          .method .method "next" []
            [.returnStmt (some (.objectLit
              [.init "value" (num 1.0), .init "done" (.boolLit false)]))],
          .method .method "return" [] [.throwStmt (.strLit "from return")] ])
        "find" [thrower]) ]
  == "uncaught: boom"

-- A receiver that runs out is not closed, and neither is one whose own
-- `next` throws.
#guard outcome
    [ closedZero,
      «let» "it" (.objectLit
        [ .proto (.member (.ident "Iterator") "prototype"),
          .method .method "next" []
            [.returnStmt (some (.objectLit [.init "done" (.boolLit true)]))],
          .method .method "return" []
            [ .exprStmt (.compoundAssign .add (.ident "closed") (num 1.0)),
              .returnStmt (some (.objectLit [])) ] ]),
      .exprStmt (send (.ident "it") "some" [over 0.0]),
      .exprStmt (send (.ident "it") "toArray" []),
      .exprStmt (.ident "closed") ]
  == "0"
#guard outcome
    [ closedZero,
      letMut "caught" (.strLit ""),
      «let» "it" (.objectLit
        [ .proto (.member (.ident "Iterator") "prototype"),
          .method .method "next" [] [.throwStmt (.strLit "from next")],
          .method .method "return" []
            [ .exprStmt (.compoundAssign .add (.ident "closed") (num 1.0)),
              .returnStmt (some (.objectLit [])) ] ]),
      .tryStmt [.exprStmt (send (.ident "it") "every" [over 0.0])]
        (some { param := some "e", body := [.exprStmt (.assign (.ident "caught") (.ident "e"))] }) none,
      .exprStmt (joined (.arrayLit [.ident "caught", .ident "closed"])) ]
  == "from next,0"

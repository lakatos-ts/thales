import Tarski.Eval
import Tarski.Format

/-! `Iterator.prototype.chunks` and `Iterator.prototype.windows`, two lazy
helpers that are a proposal, not yet in ECMA-262. test262's tests at the
pinned commit are what they are written against.

`chunks(n)` answers the receiver's values `n` at a time, each chunk a
fresh array, the last one short when the values do not divide evenly.
`windows(n, undersized)` answers every run of `n` consecutive values,
each a fresh array; a receiver with fewer than `n` values answers
nothing, unless `undersized` is `"allow-partial"`, when it answers the
one short window.

Neither size is coerced: it must be a Number — a `TypeError` otherwise,
and for one that is not integral — in `[1, 2^32 - 1]`, a `RangeError`
otherwise. `undersized` must be `undefined`, `"only-full"`, or
`"allow-partial"`. Each refusal closes the receiver before `next` is
read.

Both are Iterator Helpers, so the states `Test/Tarski/IteratorLazyTest.lean`
pins hold here; what this file adds is that a helper which has answered
its short last array has seen the receiver run out, and so closes
nothing. -/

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

/-- A plain parameter. -/
private def p (n : String) : Param := { target := n, default := none }

/-- `<it>.<m>(<args>)`. -/
private def send (it : Expr) (m : String) (args : List Expr) : Expr :=
  .call (.member it m) args

/-- `[<xs>].values()`. -/
private def valuesOf (xs : List Float) : Expr :=
  .call (.member (.arrayLit (xs.map num)) "values") []

/-- `<it>.toArray().map(a => a.join("")).join()`: a helper of arrays run
to its end, each array's elements run together. -/
private def shown (it : Expr) : Expr :=
  send (send (send it "toArray" []) "map"
    [.arrow [p "a"] (.expr (send (.ident "a") "join" [.strLit ""]))]) "join" []

/-- `log.push("<s>")`. -/
private def note (s : String) : Stmt :=
  .exprStmt (.call (.member (.ident "log") "push") [.strLit s])

/-- `const log = [];` -/
private def logEmpty : Stmt := «let» "log" (.arrayLit [])

/-- An iterator of `n` ones, inheriting from `Iterator.prototype`, whose
`next` and `return` each note themselves in `log`. -/
private def ones (n : Float) : Expr :=
  .objectLit
    [ .proto (.member (.ident "Iterator") "prototype"),
      .init "left" (num n),
      .method .method "next" []
        [ note "next",
          .exprStmt (.compoundAssign .sub (.member .this "left") (num 1.0)),
          .returnStmt (some (.objectLit
            [ .init "value" (num 1.0),
              .init "done" (.binary .lt (.member .this "left") (num 0.0)) ])) ],
      .method .method "return" [] [note "return", .returnStmt (some (.objectLit []))] ]

/-- `try { <body> } catch (e) { log.push(e.name ?? e) }`. -/
private def noting (body : List Stmt) : Stmt :=
  .tryStmt body
    (some { param := some "e", body :=
      [.exprStmt (.call (.member (.ident "log") "push")
        [.logical .coalesce (.member (.ident "e") "name") (.ident "e")])] }) none

private def five : Expr := valuesOf [1.0, 2.0, 3.0, 4.0, 5.0]

/-! ## `chunks` -/

#guard outcome [.exprStmt (shown (send five "chunks" [num 2.0]))] == "12,34,5"
#guard outcome [.exprStmt (shown (send five "chunks" [num 5.0]))] == "12345"
#guard outcome [.exprStmt (shown (send five "chunks" [num 9.0]))] == "12345"
#guard outcome [.exprStmt (shown (send five "chunks" [num 1.0]))] == "1,2,3,4,5"
#guard outcome [.exprStmt (shown (send (valuesOf []) "chunks" [num 2.0]))] == ""

-- Each chunk is an array of its own.
#guard outcome
    [ «let» "h" (send five "chunks" [num 2.0]),
      «let» "a" (.member (send (.ident "h") "next" []) "value"),
      «let» "b" (.member (send (.ident "h") "next" []) "value"),
      .exprStmt (send (.arrayLit
        [ .call (.member (.ident "Array") "isArray") [.ident "a"],
          .binary .strictEq (.ident "a") (.ident "b") ]) "join" []) ]
  == "true,false"

/-! ## `windows` -/

#guard outcome [.exprStmt (shown (send five "windows" [num 2.0]))] == "12,23,34,45"
#guard outcome [.exprStmt (shown (send five "windows" [num 3.0]))] == "123,234,345"
#guard outcome [.exprStmt (shown (send five "windows" [num 1.0]))] == "1,2,3,4,5"
#guard outcome [.exprStmt (shown (send five "windows" [num 5.0]))] == "12345"
-- Fewer values than the size: nothing, unless a partial window is allowed.
#guard outcome [.exprStmt (shown (send five "windows" [num 9.0]))] == ""
#guard outcome [.exprStmt (shown (send five "windows" [num 9.0, .strLit "only-full"]))] == ""
#guard outcome [.exprStmt (shown (send five "windows" [num 9.0, .strLit "allow-partial"]))]
  == "12345"
-- With enough values, allowing a partial window changes nothing.
#guard outcome [.exprStmt (shown (send five "windows" [num 4.0, .strLit "allow-partial"]))]
  == "1234,2345"
#guard outcome
    [.exprStmt (shown (send (valuesOf []) "windows" [num 2.0, .strLit "allow-partial"]))]
  == ""

/-! ## Both are Iterator Helpers -/

#guard outcome
    [ «let» "proto" (.call (.member (.ident "Object") "getPrototypeOf")
        [send five "map" [.arrow [p "v"] (.expr (.ident "v"))]]),
      .exprStmt (send (.arrayLit
        ((["chunks", "windows"].map fun m =>
            let f : Expr := .member (.member (.ident "Iterator") "prototype") m
            [ .member f "name", .member f "length",
              .binary .strictEq (.ident "proto")
                (.call (.member (.ident "Object") "getPrototypeOf") [send five m [num 1.0]]) ]).flatten))
        "join" []) ]
  == "chunks,1,true,windows,1,true"

-- Making one steps nothing, and `return` before the first `next` closes
-- the receiver.
#guard outcome
    [ logEmpty,
      «let» "h" (send (ones 3.0) "chunks" [num 2.0]),
      note "made",
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (send (.ident "log") "join" []) ]
  == "made,return"

-- `return` at a yield closes the receiver; after the short last chunk
-- the receiver has run out, and nothing is closed.
#guard outcome
    [ logEmpty,
      «let» "h" (send (ones 3.0) "windows" [num 2.0]),
      .exprStmt (send (.ident "h") "next" []),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (send (.ident "log") "join" []) ]
  == "next,next,return"
#guard outcome
    [ logEmpty,
      «let» "h" (send (ones 3.0) "chunks" [num 2.0]),
      .exprStmt (send (.ident "h") "next" []),
      .exprStmt (send (.ident "h") "next" []),
      note "|",
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (.call (.member (.ident "log") "push")
        [.member (send (.ident "h") "next" []) "done"]),
      .exprStmt (send (.ident "log") "join" []) ]
  == "next,next,next,next,|,true"

/-! ## The entry -/

-- The size is not coerced, and each refusal closes the receiver.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send (ones 1.0) "chunks" [])],
      noting [.exprStmt (send (ones 1.0) "chunks" [.strLit "2"])],
      noting [.exprStmt (send (ones 1.0) "chunks" [num 1.5])],
      noting [.exprStmt (send (ones 1.0) "chunks" [.member (.ident "Number") "NaN"])],
      noting [.exprStmt (send (ones 1.0) "chunks" [num 0.0])],
      noting [.exprStmt (send (ones 1.0) "windows" [.unary .neg (num 1.0)])],
      noting [.exprStmt (send (ones 1.0) "windows" [num 4294967296.0])],
      .exprStmt (send (.ident "log") "join" []) ]
  == "return,TypeError,return,TypeError,return,TypeError,return,TypeError,return,RangeError,return,RangeError,return,RangeError"
#guard outcome [.exprStmt (shown (send five "chunks" [num 4294967295.0]))] == "12345"

-- `undersized` is one of two strings or `undefined`, checked after the size.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send (ones 1.0) "windows" [num 1.0, .strLit "partial"])],
      noting [.exprStmt (send (ones 1.0) "windows" [num 1.0, .nullLit])],
      noting [.exprStmt (send (ones 1.0) "windows" [num 0.0, .nullLit])],
      .exprStmt (send (.ident "log") "join" []) ]
  == "return,TypeError,return,TypeError,return,RangeError"

#guard outcome
    [ .exprStmt (.call (.member (.member (.member (.ident "Iterator") "prototype") "chunks")
        "call") [num 1.0, num 1.0]) ]
  == "uncaught: TypeError: Iterator.prototype.chunks called on non-object"

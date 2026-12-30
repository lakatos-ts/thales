import Tarski.Eval
import Tarski.Format

/-! `Iterator.prototype.includes` and `Iterator.prototype.join`, two eager
methods that are proposals, not yet in ECMA-262. test262's tests at the
pinned commit are what they are written against.

`includes(searchElement, skippedElements)` is SameValueZero against each
value after the first `skippedElements`. The count is **not coerced**: it
must be `undefined`, an integral Number, or an infinity, anything else
being a `TypeError`; a negative one and a finite one past 2^53 - 1 are a
`RangeError`. Each refusal closes the receiver before `next` is read. A
match closes the receiver; running out does not.

`join(separator)` is `Array.prototype.join` over an iterator: the
separator defaults to `","` and is otherwise converted once, before
`next` is read; `undefined` and `null` values contribute nothing; a
separator or a value whose conversion throws closes the receiver. -/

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

/-- `<e>.join()`, the array's. -/
private def joined (e : Expr) : Expr := .call (.member e "join") []

/-- `<it>.<m>(<args>)`. -/
private def send (it : Expr) (m : String) (args : List Expr) : Expr :=
  .call (.member it m) args

/-- `[<xs>].values()`. -/
private def valuesOf (xs : List Expr) : Expr := .call (.member (.arrayLit xs) "values") []

/-- `[1, 2, 3].values()`. -/
private def oneTwoThree : Expr := valuesOf [num 1.0, num 2.0, num 3.0]

/-- `log.push("<s>")`. -/
private def note (s : String) : Stmt :=
  .exprStmt (.call (.member (.ident "log") "push") [.strLit s])

/-- `const log = [];` -/
private def logEmpty : Stmt := «let» "log" (.arrayLit [])

/-- An endless iterator of `v`s, inheriting from `Iterator.prototype`,
whose `next` and `return` each note themselves in `log`. -/
private def endless (v : Expr) : Expr :=
  .objectLit
    [ .proto (.member (.ident "Iterator") "prototype"),
      .method .method "next" []
        [ note "next",
          .returnStmt (some (.objectLit [.init "value" v, .init "done" (.boolLit false)])) ],
      .method .method "return" [] [note "return", .returnStmt (some (.objectLit []))] ]

/-- `try { <body> } catch (e) { log.push(e.name ?? e) }`. -/
private def noting (body : List Stmt) : Stmt :=
  .tryStmt body
    (some { param := some "e", body :=
      [.exprStmt (.call (.member (.ident "log") "push")
        [.logical .coalesce (.member (.ident "e") "name") (.ident "e")])] }) none

private def infinity : Expr := .member (.ident "Number") "POSITIVE_INFINITY"

/-! ## `includes` -/

#guard outcome
    [ .exprStmt (joined (.arrayLit
        [ send oneTwoThree "includes" [num 2.0], send oneTwoThree "includes" [num 4.0],
          -- SameValueZero: NaN is itself and the zeros are one.
          send (valuesOf [.member (.ident "Number") "NaN"]) "includes"
            [.member (.ident "Number") "NaN"],
          send (valuesOf [num 0.0]) "includes" [.unary .neg (num 0.0)],
          send (valuesOf [.strLit "1"]) "includes" [num 1.0],
          -- The first `skippedElements` values are passed over.
          send oneTwoThree "includes" [num 1.0, num 1.0],
          send oneTwoThree "includes" [num 3.0, num 2.0],
          send oneTwoThree "includes" [num 3.0, infinity],
          send oneTwoThree "includes" [num 1.0, .undefLit],
          send oneTwoThree "includes" [num 1.0, .unary .neg (num 0.0)] ])) ]
  == "true,false,true,true,false,false,true,false,true,true"

#guard outcome
    [ «let» "f" (.member (.member (.ident "Iterator") "prototype") "includes"),
      .exprStmt (joined (.arrayLit [.member (.ident "f") "name", .member (.ident "f") "length"])) ]
  == "includes,1"

-- A match closes the receiver; the values before it were stepped.
#guard outcome
    [ logEmpty,
      «let» "r" (send (endless (num 7.0)) "includes" [num 7.0, num 1.0]),
      .exprStmt (joined (.arrayLit [.ident "r", joined (.ident "log")])) ]
  == "true,next,next,return"

-- The count is not coerced, and each refusal closes the receiver.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send (endless (num 1.0)) "includes" [num 1.0, .strLit "1"])],
      noting [.exprStmt (send (endless (num 1.0)) "includes" [num 1.0, num 1.5])],
      noting [.exprStmt (send (endless (num 1.0)) "includes"
        [num 1.0, .member (.ident "Number") "NaN"])],
      noting [.exprStmt (send (endless (num 1.0)) "includes" [num 1.0, .unary .neg (num 1.0)])],
      noting [.exprStmt (send (endless (num 1.0)) "includes" [num 1.0, .unary .neg infinity])],
      noting [.exprStmt (send (endless (num 1.0)) "includes" [num 1.0, num 9007199254740992.0])],
      .exprStmt (joined (.ident "log")) ]
  == "return,TypeError,return,TypeError,return,TypeError,return,RangeError,return,RangeError,return,RangeError"

#guard outcome
    [ .exprStmt (.call (.member (.member (.member (.ident "Iterator") "prototype") "includes")
        "call") [num 1.0, num 1.0]) ]
  == "uncaught: TypeError: Iterator.prototype.includes called on non-object"

/-! ## `join` -/

#guard outcome
    [ .exprStmt (send (.arrayLit
        [ send oneTwoThree "join" [], send oneTwoThree "join" [.strLit ""],
          send oneTwoThree "join" [.strLit " & "], send oneTwoThree "join" [.undefLit],
          send oneTwoThree "join" [.nullLit], send (valuesOf []) "join" [],
          -- `undefined` and `null` contribute nothing but their separator.
          send (valuesOf [.strLit "a", .nullLit, .strLit "b", .undefLit]) "join" [] ])
        "join" [.strLit "|"]) ]
  == "1,2,3|123|1 & 2 & 3|1,2,3|1null2null3||a,,b,"

#guard outcome
    [ «let» "f" (.member (.member (.ident "Iterator") "prototype") "join"),
      .exprStmt (joined (.arrayLit [.member (.ident "f") "name", .member (.ident "f") "length"])) ]
  == "join,1"

-- The separator is converted once, before `next` is read.
#guard outcome
    [ logEmpty,
      «let» "it" (.objectLit
        [ .method .getter "next" []
            [note "get next", .returnStmt (some (.arrow [] (.expr (.objectLit
              [.init "done" (.boolLit true)]))))] ]),
      .exprStmt (.call (.member (.member (.member (.ident "Iterator") "prototype") "join") "call")
        [ .ident "it",
          .objectLit [.method .method "toString" [] [note "toString", .returnStmt (some (.strLit "-"))]] ]),
      .exprStmt (joined (.ident "log")) ]
  == "toString,get next"

-- A separator, or a value, whose conversion throws closes the receiver.
#guard outcome
    [ logEmpty,
      «let» "bad" (.objectLit [.method .method "toString" [] [.throwStmt (.strLit "boom")]]),
      noting [.exprStmt (send (endless (num 1.0)) "join" [.ident "bad"])],
      note "|",
      noting [.exprStmt (send (endless (.ident "bad")) "join" [])],
      .exprStmt (joined (.ident "log")) ]
  == "return,boom,|,next,return,boom"

#guard outcome
    [ .exprStmt (.call (.member (.member (.member (.ident "Iterator") "prototype") "join")
        "call") [.strLit ""]) ]
  == "uncaught: TypeError: Iterator.prototype.join called on non-object"

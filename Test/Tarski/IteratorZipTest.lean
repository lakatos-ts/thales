import Tarski.Eval
import Tarski.Format

/-! `Iterator.zip` and `Iterator.zipKeyed` (27.1.3): several iterators
stepped side by side, each round answered as one array (`zip`) or one
null-prototype object under the iterables' own keys (`zipKeyed`).

`mode` says what happens when one runs out: `"shortest"` (the default)
ends there, `"longest"` goes on until all have, filling in from
`padding`, and `"strict"` demands they all end in the same round, a
`TypeError` otherwise. Neither `mode` nor the options are coerced.

Whenever the helper ends early — a round cut short, a throw, a `return`
— every iterator still open is closed, last opened first
(IteratorCloseAll). An iterator that ran out is not open. -/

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

/-- `[<xs>]`. -/
private def arr (xs : List Float) : Expr := .arrayLit (xs.map num)

/-- `Iterator.zip(<args>)`. -/
private def zip (args : List Expr) : Expr := send (.ident "Iterator") "zip" args

/-- `Iterator.zipKeyed(<args>)`. -/
private def zipKeyed (args : List Expr) : Expr := send (.ident "Iterator") "zipKeyed" args

/-- `{ mode: "<m>" }`. -/
private def mode (m : String) : Expr := .objectLit [.init "mode" (.strLit m)]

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

/-- An iterator of `n` ones that notes `close <name>` when returned. -/
private def fin (name : String) (n : Float) : Expr :=
  .objectLit
    [ .init "left" (num n),
      .method .method "next" []
        [ .exprStmt (.compoundAssign .sub (.member .this "left") (num 1.0)),
          .returnStmt (some (.objectLit
            [ .init "value" (num 1.0),
              .init "done" (.binary .lt (.member .this "left") (num 0.0)) ])) ],
      .method .method "return" [] [note s!"close {name}", .returnStmt (some (.objectLit []))] ]

/-- `try { <body> } catch (e) { log.push(e.name ?? e) }`. -/
private def noting (body : List Stmt) : Stmt :=
  .tryStmt body
    (some { param := some "e", body :=
      [.exprStmt (.call (.member (.ident "log") "push")
        [.logical .coalesce (.member (.ident "e") "name") (.ident "e")])] }) none

private def pair : Expr := .arrayLit [arr [1.0, 2.0, 3.0], arr [4.0, 5.0]]

/-! ## `zip` -/

#guard outcome [.exprStmt (shown (zip [pair]))] == "14,25"
#guard outcome [.exprStmt (shown (zip [pair, mode "shortest"]))] == "14,25"
#guard outcome [.exprStmt (shown (zip [pair, mode "longest"]))] == "14,25,3"
#guard outcome
    [ .exprStmt (shown (zip [pair, .objectLit
        [.init "mode" (.strLit "longest"), .init "padding" (arr [8.0, 9.0])]])) ]
  == "14,25,39"
-- A padding that runs short is `undefined` from there on.
#guard outcome
    [ .exprStmt (shown (zip [.arrayLit [arr [1.0], arr [4.0, 5.0]], .objectLit
        [.init "mode" (.strLit "longest"), .init "padding" (arr [8.0])]])) ]
  == "14,85"
#guard outcome
    [.exprStmt (shown (zip [.arrayLit [arr [1.0, 2.0], arr [4.0, 5.0]], mode "strict"]))]
  == "14,25"
#guard outcome [.exprStmt (shown (zip [pair, mode "strict"]))]
  == "uncaught: TypeError: Iterator.zip: iterators have different lengths"
-- No iterables: finished at once, not an endless run of empty arrays.
#guard outcome [.exprStmt (.member (send (zip [.arrayLit []]) "next" []) "done")] == "true"

-- An Iterator Helper, and functions of length 1.
#guard outcome
    [ «let» "proto" (.call (.member (.ident "Object") "getPrototypeOf")
        [send (send (arr []) "values" []) "map" [.arrow [p "v"] (.expr (.ident "v"))]]),
      .exprStmt (send (.arrayLit
        ((["zip", "zipKeyed"].map fun m =>
            let f : Expr := .member (.ident "Iterator") m
            [ .member f "name", .member f "length",
              .binary .strictEq (.ident "proto")
                (.call (.member (.ident "Object") "getPrototypeOf")
                  [send (.ident "Iterator") m [.arrayLit []]]) ]).flatten))
        "join" []) ]
  == "zip,1,true,zipKeyed,1,true"

/-! ## `zipKeyed` -/

private def keyedShown (it : Expr) : Expr :=
  send (send (send it "toArray" []) "map"
    [.arrow [p "r"] (.expr (.binary .add
      (send (.call (.member (.ident "Object") "keys") [.ident "r"]) "join" [.strLit ""])
      (.binary .add (.strLit ":") (.binary .add (.member (.ident "r") "a")
        (.binary .add (.strLit "") (.member (.ident "r") "b"))))))]) "join" []

private def keyed : Expr :=
  .objectLit [.init "a" (arr [1.0, 2.0, 3.0]), .init "b" (arr [4.0, 5.0]),
    -- An `undefined` value is no iterable at all, and gets no key.
    .init "c" .undefLit]

#guard outcome [.exprStmt (keyedShown (zipKeyed [keyed]))] == "ab:14,ab:25"
#guard outcome
    [ .exprStmt (keyedShown (zipKeyed [keyed, .objectLit
        [ .init "mode" (.strLit "longest"),
          .init "padding" (.objectLit [.init "b" (num 9.0)]) ]])) ]
  == "ab:14,ab:25,ab:39"
-- Each result is a fresh object with no prototype.
#guard outcome
    [ «let» "h" (zipKeyed [keyed]),
      «let» "x" (.member (send (.ident "h") "next" []) "value"),
      «let» "y" (.member (send (.ident "h") "next" []) "value"),
      .exprStmt (send (.arrayLit
        [ .binary .strictEq (.call (.member (.ident "Object") "getPrototypeOf") [.ident "x"])
            .nullLit,
          .binary .strictEq (.ident "x") (.ident "y") ]) "join" []) ]
  == "true,false"

/-! ## Closing -/

-- The round that finds one run out closes the others, last first.
#guard outcome
    [ logEmpty,
      .exprStmt (send (zip [.arrayLit [fin "a" 5.0, fin "b" 1.0, fin "c" 5.0]]) "toArray" []),
      .exprStmt (send (.ident "log") "join" []) ]
  == "close c,close a"

-- `longest` closes nothing: every iterator ran out.
#guard outcome
    [ logEmpty,
      .exprStmt (send (zip [.arrayLit [fin "a" 2.0, fin "b" 1.0], mode "longest"]) "toArray" []),
      .exprStmt (send (.ident "log") "join" []) ]
  == ""

-- `strict`: a later iterator running out first, and the first running
-- out before a later one, each close what is still open.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (send (zip [.arrayLit [fin "a" 2.0, fin "b" 1.0], mode "strict"])
        "toArray" [])],
      note "|",
      noting [.exprStmt (send (zip [.arrayLit [fin "a" 1.0, fin "b" 2.0, fin "c" 2.0],
        mode "strict"]) "toArray" [])],
      .exprStmt (send (.ident "log") "join" []) ]
  == "close a,TypeError,|,close c,close b,TypeError"

-- `return` closes every open iterator, before the first `next` and at a
-- yield alike.
#guard outcome
    [ logEmpty,
      .exprStmt (send (zip [.arrayLit [fin "a" 2.0, fin "b" 2.0]]) "return" []),
      note "|",
      «let» "h" (zipKeyed [.objectLit [.init "a" (fin "a" 2.0), .init "b" (fin "b" 2.0)]]),
      .exprStmt (send (.ident "h") "next" []),
      .exprStmt (send (.ident "h") "return" []),
      .exprStmt (send (.ident "log") "join" []) ]
  == "close b,close a,|,close b,close a"

/-! ## The entry -/

#guard outcome
    [ logEmpty,
      noting [.exprStmt (zip [num 1.0])],
      noting [.exprStmt (zip [.arrayLit [], num 1.0])],
      noting [.exprStmt (zip [.arrayLit [], mode "short"])],
      noting [.exprStmt (zip [.arrayLit [], .objectLit
        [.init "mode" (.strLit "longest"), .init "padding" (num 1.0)]])],
      noting [.exprStmt (zipKeyed [.strLit "ab"])],
      .exprStmt (send (.ident "log") "join" []) ]
  == "TypeError,TypeError,TypeError,TypeError,TypeError"

-- A primitive among the iterables, a string included, is refused, and
-- the iterators already opened are closed along with the input's.
#guard outcome
    [ logEmpty,
      noting [.exprStmt (zip [.arrayLit [fin "a" 1.0, fin "b" 1.0, .strLit "ab"]])],
      .exprStmt (send (.ident "log") "join" []) ]
  == "close b,close a,TypeError"

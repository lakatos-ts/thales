import Tarski.Eval
import Tarski.Format

/-! `Iterator.concat` (27.1.3.1): the iterables it is handed, one after
another, as one Iterator Helper.

Two moments, and what happens at each:

- **When it is called**, every argument is checked, left to right: it
  must be an object, and its `@@iterator` is read — once — and must be
  callable. Nothing is opened.
- **As it is stepped**, each iterable is opened only when the one before
  it has run out, by calling the method read at the start on the
  iterable it was read from.

`return` closes the inner iterator that is open and nothing else: before
the first `next` there is none, so nothing is closed; after the last has
run out there is none either. -/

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

/-- `<e>.join()`. -/
private def joined (e : Expr) : Expr := .call (.member e "join") []

/-- `Iterator.concat(<args>)`. -/
private def concat (args : List Expr) : Expr :=
  .call (.member (.ident "Iterator") "concat") args

/-- `<it>.<m>()`. -/
private def send (it : Expr) (m : String) : Expr := .call (.member it m) []

/-- `Symbol.iterator` as a computed key. -/
private def iterKey : PropKey := .computed (.member (.ident "Symbol") "iterator")

/-- `log.push("<s>")`. -/
private def note (s : String) : Stmt :=
  .exprStmt (.call (.member (.ident "log") "push") [.strLit s])

/-- `const log = [];` -/
private def logEmpty : Stmt := «let» "log" (.arrayLit [])

/-- An iterable that notes `open <name>` when asked for its iterator,
which answers `v` forever and notes `close <name>` when returned. -/
private def noisy (name : String) (v : Float) : Expr :=
  .objectLit [.method .method iterKey []
    [ note s!"open {name}",
      .returnStmt (some (.objectLit
        [ .method .method "next" []
            [.returnStmt (some (.objectLit
              [.init "value" (num v), .init "done" (.boolLit false)]))],
          .method .method "return" []
            [note s!"close {name}", .returnStmt (some (.objectLit []))] ])) ]]

/-! ## What it answers -/

#guard outcome
    [ .exprStmt (joined (send (concat
        [.arrayLit [num 1.0, num 2.0], .arrayLit [], .arrayLit [num 3.0]]) "toArray")) ]
  == "1,2,3"
#guard outcome [.exprStmt (.member (send (concat []) "next") "done")] == "true"
-- A String *object* is an iterable like any other.
#guard outcome
    [ .exprStmt (joined (send (concat
        [.call (.ident "Object") [.strLit "ab"], .arrayLit [num 1.0]]) "toArray")) ]
  == "a,b,1"

-- An Iterator Helper, and a function named `concat` of length 0.
#guard outcome
    [ «let» "f" (.member (.ident "Iterator") "concat"),
      .exprStmt (joined (.arrayLit
        [ .member (.ident "f") "name", .member (.ident "f") "length",
          .binary .strictEq
            (.call (.member (.ident "Object") "getPrototypeOf") [concat []])
            (.call (.member (.ident "Object") "getPrototypeOf")
              [.call (.member (send (.arrayLit []) "values") "map")
                [.arrow [] (.expr (num 0.0))]]) ])) ]
  == "concat,0,true"

/-! ## When it is called -/

-- A primitive, a string included, and an object with no `@@iterator`.
#guard outcome [.exprStmt (concat [.arrayLit [], .strLit "ab"])]
  == "uncaught: TypeError: ab is not iterable"
#guard outcome [.exprStmt (concat [.objectLit []])]
  == "uncaught: TypeError: [object Object] is not iterable"
#guard outcome [.exprStmt (concat [.objectLit [.init iterKey (num 1.0)]])]
  == "uncaught: TypeError: not a function"

-- Checked left to right, each `@@iterator` read once and none called.
#guard outcome
    [ logEmpty,
      «let» "a" (.objectLit [.method .getter iterKey []
        [note "read a", .returnStmt (some (.arrow [] (.expr (send (.arrayLit [num 1.0]) "values"))))]]),
      «let» "h" (concat [.ident "a", .ident "a"]),
      note "|",
      .exprStmt (send (.ident "h") "toArray"),
      .exprStmt (joined (.ident "log")) ]
  == "read a,read a,|"

/-! ## As it is stepped -/

-- Each iterable is opened when the one before it has run out.
#guard outcome
    [ logEmpty,
      «let» "h" (concat [.arrayLit [num 1.0], noisy "b" 2.0]),
      note "made",
      .exprStmt (send (.ident "h") "next"),
      note "one",
      .exprStmt (send (.ident "h") "next"),
      .exprStmt (joined (.ident "log")) ]
  == "made,one,open b"

-- `return` closes the open inner iterator, and only that one.
#guard outcome
    [ logEmpty,
      «let» "h" (concat [noisy "a" 1.0, noisy "b" 2.0]),
      .exprStmt (send (.ident "h") "next"),
      .exprStmt (send (.ident "h") "return"),
      .exprStmt (.call (.member (.ident "log") "push") [.member (send (.ident "h") "next") "done"]),
      .exprStmt (joined (.ident "log")) ]
  == "open a,close a,true"

-- Before the first `next` nothing is open, so nothing is opened or
-- closed, and the helper is finished.
#guard outcome
    [ logEmpty,
      «let» "h" (concat [noisy "a" 1.0]),
      .exprStmt (send (.ident "h") "return"),
      .exprStmt (.call (.member (.ident "log") "push") [.member (send (.ident "h") "next") "done"]),
      .exprStmt (joined (.ident "log")) ]
  == "true"

-- An `@@iterator` that answers a primitive is refused when it is opened.
#guard outcome
    [ .exprStmt (send (concat [.objectLit [.method .method iterKey []
        [.returnStmt (some (num 1.0))]]]) "next") ]
  == "uncaught: TypeError: Result of the Symbol.iterator method is not an object"

import Tarski.Eval
import Tarski.Format

/-! The comma operator.

`a, b` evaluates `a` and drops its value, then evaluates `b`, whose value
is the expression's. Neither operand is coerced, so it is not a
`BinaryOp`: an object on the left never reaches ToPrimitive. An abrupt
completion on the left means the right never runs. -/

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

/-- `let <name> = <value>;` -/
private def letVar (name : String) (value : Expr) : Stmt :=
  .varDecl .«let» [{ target := name, init := some value }]

/-- `{ valueOf: () => { throw new Error(); } }` — an object any coercion
would throw on. -/
private def poisoned : Expr :=
  .objectLit [.init "valueOf" (.arrow [] (.block [.throwStmt (.new (.ident "Error") [])]))]

/-! ## The value is the right operand's -/

-- `(1, 2);`
#guard outcome [.exprStmt (.comma (num 1.0) (num 2.0))] == "2"

-- `(1, 2, 3);` — nested on the left, as the bridge sends it.
#guard outcome [.exprStmt (.comma (.comma (num 1.0) (num 2.0)) (num 3.0))] == "3"

-- `let x = 0; (x = 1, x + 1);` — the right operand sees the left's
-- effects.
#guard outcome
    [ letVar "x" (num 0.0),
      .exprStmt (.comma (.assign (.ident "x") (num 1.0)) (.binary .add (.ident "x") (num 1.0))) ]
  == "2"

/-! ## Neither operand is coerced -/

-- `({ valueOf() { throw … } }, 1);` — the left value is dropped as it
-- is, where `+` would have run ToPrimitive on it and thrown.
#guard outcome [.exprStmt (.comma poisoned (num 1.0))] == "1"
#guard outcome [.exprStmt (.binary .add poisoned (num 1.0))] == "uncaught: Error"

-- `typeof (1, { valueOf() { throw … } });` — and the right one is
-- answered as it is.
#guard outcome [.exprStmt (.unary .typeof (.comma (num 1.0) poisoned))] == "object"

/-! ## A throw on the left -/

-- `let n = 0; try { (missing, n = 1); } catch (e) {} n;` — the right
-- operand never runs.
#guard outcome
    [ letVar "n" (num 0.0),
      .tryStmt [.exprStmt (.comma (.ident "missing") (.assign (.ident "n") (num 1.0)))]
        (some { param := none, body := [] }) none,
      .exprStmt (.ident "n") ]
  == "0"

-- `(missing, alsoMissing);` — and the error is the left one's.
#guard outcome [.exprStmt (.comma (.ident "missing") (.ident "alsoMissing"))]
  == "uncaught: ReferenceError: missing is not defined"

/-! ## In a `for` head -/

-- `let i, j; for (i = 0, j = 10; i < j; i++, j--) {} i * 100 + j;` —
-- both assignments and both updates run.
#guard outcome
    [ .varDecl .«let» [{ target := "i", init := none }, { target := "j", init := none }],
      .forStmt
        (some (.expr (.comma (.assign (.ident "i") (num 0.0)) (.assign (.ident "j") (num 10.0)))))
        (some (.binary .lt (.ident "i") (.ident "j")))
        (some (.comma (.update .inc false (.ident "i")) (.update .dec false (.ident "j"))))
        (.block []),
      .exprStmt (.binary .add (.binary .mul (.ident "i") (num 100.0)) (.ident "j")) ]
  == "505"

/-! ## Not a NamedEvaluation site -/

-- `let f = (0, function () {}); f.name;` — the function is not the
-- initializer itself, so it does not take the binding's name.
#guard outcome
    [ letVar "f" (.comma (num 0.0) (.funcExpr none [] [])),
      .exprStmt (.member (.ident "f") "name") ]
  == ""

/-! ## `arguments` is seen through it -/

-- `function g() { return (0, arguments.length); } g(1, 2);`
#guard outcome
    [ .funcDecl "g" [] [.returnStmt (some (.comma (num 0.0) (.member (.ident "arguments") "length")))],
      .exprStmt (.call (.ident "g") [num 1.0, num 2.0]) ]
  == "2"

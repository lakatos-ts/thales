import Tarski.Eval
import Tarski.Format

/-! `new.target`: the function `new` was applied to, read from inside the
function it constructed, and `undefined` in everything that was merely
called.

The binding is in the scope chain (`newTargetName`), so the cases worth
pinning are the ones where a closure could read the wrong one: a plain
function, a method, an accessor, a field initializer, and a static block
each defined *inside* a constructor must answer `undefined` rather than
the constructor's NewTarget, and an arrow must answer the constructor's.

That the syntax decodes is `Test/Tarski/DecodeTest.lean`'s. -/

open Tarski

/-- What the binary would print, so a case reads as its own stdout. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

/-- `return new.target;` -/
private def returnNewTarget : Stmt := .returnStmt (some .newTarget)

/-- `function f() { return new.target; }` -/
private def f : Stmt := .funcDecl "f" [] [returnNewTarget]

/-- `this.<name> = <e>;` -/
private def setThis (name : String) (e : Expr) : Stmt :=
  .exprStmt (.assign (.member .this name) e)

/-- `<a> === <b>` -/
private def same (a b : Expr) : Expr := .binary .strictEq a b

private def undef : Expr := .undefLit

/-! ## The issue's two cases -/

-- `f() === undefined`
#guard outcome [f, .exprStmt (same (.call (.ident "f") []) undef)] == "true"

-- `new f() === f` — a constructor that returns an object answers it, and
-- a function is one.
#guard outcome [f, .exprStmt (same (.new (.ident "f") []) (.ident "f"))] == "true"

/-! ## A constructor sees what `new` was applied to -/

/-- `class A { constructor() { this.seen = new.target; } }` -/
private def classA : Stmt :=
  .classDecl "A"
    { name := some "A", superClass := none,
      elements := [.ctor [] [setThis "seen" .newTarget]] }

/-- `class B extends A {}` -/
private def classB : Stmt :=
  .classDecl "B" { name := some "B", superClass := some (.ident "A"), elements := [] }

-- `new A().seen === A`
#guard outcome [classA, .exprStmt (same (.member (.new (.ident "A") []) "seen") (.ident "A"))]
  == "true"

-- `new B().seen === B` — `super()` passes NewTarget on, so the base
-- constructor sees the derived class.
#guard outcome
    [classA, classB, .exprStmt (same (.member (.new (.ident "B") []) "seen") (.ident "B"))]
  == "true"

/-! ## What a closure inside a constructor sees -/

/-- `function C() { <body> }` then `new C().seen`. -/
private def seenBy (body : List Stmt) : Program :=
  [.funcDecl "C" [] body, .exprStmt (.member (.new (.ident "C") []) "seen")]

/-- The same, compared with `C` itself. -/
private def seesC (body : List Stmt) : Program :=
  [.funcDecl "C" [] body,
   .exprStmt (same (.member (.new (.ident "C") []) "seen") (.ident "C"))]

-- `this.seen = (() => new.target)();` — an arrow has none of its own.
#guard outcome (seesC [setThis "seen" (.call (.arrow [] (.expr .newTarget)) [])]) == "true"

-- `this.seen = (function () { return new.target; })();` — a plain call
-- has none, whatever its closure holds.
#guard outcome (seenBy [setThis "seen" (.call (.funcExpr none [] [returnNewTarget]) [])])
  == "undefined"

-- `function g() { return new.target; } this.seen = g();`
#guard outcome (seenBy [.funcDecl "g" [] [returnNewTarget], setThis "seen" (.call (.ident "g") [])])
  == "undefined"

-- `this.seen = (() => (function () { return new.target; })())();` — and
-- an arrow does not carry the constructor's past a plain function.
#guard outcome
    (seenBy [setThis "seen"
      (.call (.arrow [] (.expr (.call (.funcExpr none [] [returnNewTarget]) []))) [])])
  == "undefined"

-- `this.seen = ({ m() { return new.target; } }).m();`
#guard outcome
    (seenBy [setThis "seen"
      (.call (.member (.objectLit [.method .method "m" [] [returnNewTarget]]) "m") [])])
  == "undefined"

-- `this.seen = ({ get p() { return new.target; } }).p;`
#guard outcome
    (seenBy [setThis "seen"
      (.member (.objectLit [.method .getter "p" [] [returnNewTarget]]) "p")])
  == "undefined"

-- `class K { x = new.target; } this.seen = new K().x;` — a field
-- initializer is a method body.
#guard outcome
    (seenBy
      [ .classDecl "K"
          { name := some "K", superClass := none,
            elements := [.field false (.«public» "x") (some .newTarget)] },
        setThis "seen" (.member (.new (.ident "K") []) "x") ])
  == "undefined"

-- `class K { static x = new.target; } this.seen = K.x;`
#guard outcome
    (seenBy
      [ .classDecl "K"
          { name := some "K", superClass := none,
            elements := [.field true (.«public» "x") (some .newTarget)] },
        setThis "seen" (.member (.ident "K") "x") ])
  == "undefined"

-- `let s = 1; class K { static { s = new.target; } } this.seen = s;`
#guard outcome
    (seenBy
      [ .varDecl .«let» [{ target := "s", init := some (.numLit 1.0) }],
        .classDecl "K"
          { name := some "K", superClass := none,
            elements := [.staticBlock [.exprStmt (.assign (.ident "s") .newTarget)]] },
        setThis "seen" (.ident "s") ])
  == "undefined"

-- `class K { m() { return new.target; } } this.seen = new K().m();`
#guard outcome
    (seenBy
      [ .classDecl "K"
          { name := some "K", superClass := none,
            elements := [.method .method false (.«public» "m") [] [returnNewTarget]] },
        setThis "seen" (.call (.member (.new (.ident "K") []) "m") []) ])
  == "undefined"

/-! ## Outside any function

An early `SyntaxError` in JavaScript, which the bridge refuses, so no
script reaches the evaluator this way. A hand-built AST can: the binding
is absent and the read answers `undefined`, as `this` does. -/

#guard outcome [.exprStmt .newTarget] == "undefined"

import Tarski.Eval
import Tarski.Format

/-! Literals the model has no value for: `Expr.unsupported`.

A regular expression literal and a BigInt literal decode rather than
refuse the document, so a program that only mentions one still runs.
test262's `temporalHelpers.js` is why: it holds a regular expression in a
top-level `const` and BigInt literals in helpers most tests never call.

What must hold is that the deferral never turns into a verdict. A BigInt
literal ends the run as unsupported when it is evaluated; a regular
expression evaluates to an opaque object, and the run ends as unsupported
at the first read or write of one of its properties. Neither is a throw,
so no `catch` takes it. -/

open Tarski

/-- What the binary would report, so a case reads as its own outcome. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error (.unsupported kind), _) => s!"unsupported: {kind}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

private def regex : Expr := .unsupported "RegularExpressionLiteral"
private def bigint : Expr := .unsupported "BigIntLiteral"

private def constVar (name : String) (value : Expr) : Stmt :=
  .varDecl .const [{ target := name, init := some value }]

/-- `try { <body> } catch (e) { "caught"; }` -/
private def tryCatch (body : Stmt) : Stmt :=
  .tryStmt [body] (some { param := some (.target (.ident "e")), body := [.exprStmt (.strLit "caught")] }) none

/-! ## A literal nothing evaluates is harmless -/

-- `function f() { return 2n; } 1;` — the literal is in a body never called.
#guard outcome [.funcDecl "f" [] [.returnStmt (some bigint)], .exprStmt (.numLit 1.0)] == "1"

-- `false ? 2n : 1;`
#guard outcome [.exprStmt (.cond (.boolLit false) bigint (.numLit 1.0))] == "1"

/-! ## A BigInt literal ends the run when evaluated -/

-- `2n;`
#guard outcome [.exprStmt bigint] == "unsupported: BigIntLiteral"

-- `try { 2n; } catch (e) { "caught"; }` — not a throw, so not caught.
#guard outcome [tryCatch (.exprStmt bigint)] == "unsupported: BigIntLiteral"

/-! ## A regular expression is an object until it is used -/

-- `const r = /x/; typeof r;`
#guard outcome [constVar "r" regex, .exprStmt (.unary .typeof (.ident "r"))] == "object"

-- `const r = /x/; r === r;`
#guard outcome [constVar "r" regex, .exprStmt (.binary .strictEq (.ident "r") (.ident "r"))] == "true"

-- `const r = /x/; r.test;` — a read ends the run.
#guard outcome [constVar "r" regex, .exprStmt (.member (.ident "r") "test")]
  == "unsupported: RegularExpressionLiteral"

-- `const r = /x/; r.lastIndex = 0;` — and so does a write.
#guard outcome [constVar "r" regex,
    .exprStmt (.assign (.member (.ident "r") "lastIndex") (.numLit 0.0))]
  == "unsupported: RegularExpressionLiteral"

-- `try { /x/.test; } catch (e) { "caught"; }` — not caught either.
#guard outcome [tryCatch (.exprStmt (.member regex "test"))]
  == "unsupported: RegularExpressionLiteral"

-- `"" + /x/;` — ToPrimitive reads `@@toPrimitive`, which is a read.
#guard outcome [.exprStmt (.binary .add (.strLit "") regex)]
  == "unsupported: RegularExpressionLiteral"

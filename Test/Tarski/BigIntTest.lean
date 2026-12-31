import Tarski.Eval
import Tarski.Format

/-! BigInt in the evaluator (#168).

The arithmetic is `Js/BigInt`'s and is pinned in
`Test/Js/BigIntTest.lean`. What this file pins is the evaluator's side:
that a literal is a value, what the operators and conversions answer and
refuse, and how a BigInt prints. -/

open Tarski

/-- What the binary would print, so a case reads as its own stdout. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

private def expr (e : Expr) : Program := [.exprStmt e]

private def big (i : Int) : Expr := .bigintLit i

/-! ## The literal -/

-- A BigInt prints with the suffix a literal has.
#guard outcome (expr (big 42)) == "42n"
#guard outcome (expr (big (2 ^ 64))) == "18446744073709551616n"
#guard outcome (expr (.unary .typeof (big 1))) == "bigint"
#guard outcome (expr (.binary .strictEq (big 1) (big 1))) == "true"
#guard outcome (expr (.binary .strictEq (big 1) (.numLit 1))) == "false"
-- `0n` is the one falsy BigInt.
#guard outcome (expr (.cond (big 0) (.strLit "t") (.strLit "f"))) == "f"
#guard outcome (expr (.cond (big (-1)) (.strLit "t") (.strLit "f"))) == "t"

/-! ## As a string and as a key -/

-- ToString has no suffix (#8), so `o[1n]` and `o["1"]` are one property.
#guard outcome (expr (.binary .add (.strLit "a") (big 1))) == "a1"
#guard outcome [
    .varDecl .const [{ target := "o", init := some (.objectLit [.init (.name "1") (.strLit "one")]) }],
    .exprStmt (.index (.ident "o") (big 1))] == "one"

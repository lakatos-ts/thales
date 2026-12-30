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

/-! ## Arithmetic, shifts, and bitwise operators -/

private def bin (op : BinaryOp) (a b : Int) : String := outcome (expr (.binary op (big a) (big b)))

#guard bin .add 2 3 == "5n" && bin .sub 2 3 == "-1n" && bin .mul (2 ^ 40) (2 ^ 40) == s!"{(2 : Int) ^ 80}n"
-- Division truncates toward zero and the remainder takes the dividend's sign.
#guard bin .div 7 2 == "3n" && bin .div (-7) 2 == "-3n" && bin .rem (-7) 2 == "-1n"
#guard bin .exponent 2 100 == "1267650600228229401496703205376n"
#guard bin .div 1 0 == "uncaught: RangeError: Division by zero"
#guard bin .rem 1 0 == "uncaught: RangeError: Division by zero"
#guard bin .exponent 2 (-1) == "uncaught: RangeError: Exponent must be non-negative"
#guard bin .shl 1 70 == "1180591620717411303424n" && bin .sar (-5) 1 == "-3n"
#guard bin .shr 1 1
  == "uncaught: TypeError: BigInts have no unsigned right shift, use >> instead"
#guard bin .bitAnd (-6) 3 == "2n" && bin .bitOr (-6) 3 == "-5n" && bin .bitXor 5 (-1) == "-6n"

#guard outcome (expr (.unary .neg (big 5))) == "-5n"
#guard outcome (expr (.unary .bitNot (big 5))) == "-6n"
#guard outcome (expr (.unary .not (big 0))) == "true"
-- Unary `+` is ToNumber, which never converts a BigInt.
#guard outcome (expr (.unary .plus (big 5)))
  == "uncaught: TypeError: Cannot convert a BigInt value to a number"

/-! ## A BigInt never mixes with a Number -/

private def mixed : String :=
  "uncaught: TypeError: Cannot mix BigInt and other types, use explicit conversions"

#guard outcome (expr (.binary .add (big 1) (.numLit 1))) == mixed
#guard outcome (expr (.binary .mul (.numLit 2) (big 1))) == mixed
-- Whatever the Number came from: a String operand of `*` is its ToNumber.
#guard outcome (expr (.binary .mul (big 1) (.strLit "2"))) == mixed
#guard outcome (expr (.binary .sub (big 1) .nullLit)) == mixed
-- `+` with a String is still concatenation.
#guard outcome (expr (.binary .add (big 1) (.strLit "2"))) == "12"
-- An object operand is converted first: its `valueOf` decides.
#guard outcome (expr (.binary .add (big 1)
    (.objectLit [.method .method (.name "valueOf") [] [.returnStmt (some (big 2))]]))) == "3n"

/-! ## Relations and `==` compare mathematical values -/

private def rel (op : BinaryOp) (l r : Expr) : String := outcome (expr (.binary op l r))

#guard rel .lt (big 1) (big 2) == "true" && rel .ge (big 1) (big 2) == "false"
#guard rel .lt (big 1) (.numLit 1.5) == "true" && rel .gt (.numLit 1.5) (big 1) == "true"
#guard rel .le (big 2) (.numLit 2) == "true" && rel .ge (.numLit 2) (big 2) == "true"
-- Exactly: 2^53 + 1 is greater than the double it would round to.
#guard rel .gt (big (2 ^ 53 + 1)) (.numLit 9007199254740992) == "true"
#guard rel .looseEq (big (2 ^ 53 + 1)) (.numLit 9007199254740992) == "false"
#guard rel .looseEq (big (2 ^ 53)) (.numLit 9007199254740992) == "true"
-- A NaN is unordered, so all four relations are false.
#guard [BinaryOp.lt, .le, .gt, .ge].all fun op => rel op (big 1) (.ident "NaN") == "false"
#guard rel .lt (big 1) (.ident "Infinity") == "true"
-- Against a String the String is read as a BigInt; one that is not is unordered.
#guard rel .lt (big 1) (.strLit "2") == "true" && rel .gt (.strLit "0x10") (big 15) == "true"
#guard rel .lt (big 1) (.strLit "1.5") == "false" && rel .ge (big 1) (.strLit "1.5") == "false"
#guard rel .looseEq (big 1) (.numLit 1) == "true" && rel .looseEq (.numLit 1) (big 1) == "true"
#guard rel .looseEq (big 1) (.strLit "1") == "true" && rel .looseEq (.strLit " 1 ") (big 1) == "true"
#guard rel .looseEq (big 1) (.strLit "1n") == "false"
#guard rel .looseEq (big 1) (.boolLit true) == "true" && rel .looseEq (big 0) (.strLit "") == "true"
#guard rel .looseEq (big 0) .nullLit == "false" && rel .looseNe (big 1) (big 2) == "true"
#guard rel .strictEq (big 1) (.numLit 1) == "false"

/-! ## `++`, `--`, and compound assignment -/

private def letVar (name : String) (value : Expr) : Stmt :=
  .varDecl .«let» [{ target := name, init := some value }]

#guard outcome [letVar "x" (big 1), .exprStmt (.update .inc true (.ident "x"))] == "2n"
-- The postfix form answers the old value, still a BigInt.
#guard outcome [letVar "x" (big 1), .exprStmt (.update .dec false (.ident "x"))] == "1n"
#guard outcome [letVar "x" (big 1), .exprStmt (.update .dec false (.ident "x")),
    .exprStmt (.ident "x")] == "0n"
#guard outcome [letVar "x" (big 2), .exprStmt (.compoundAssign .exponent (.ident "x") (big 10)),
    .exprStmt (.ident "x")] == "1024n"
#guard outcome [letVar "x" (big 2), .exprStmt (.compoundAssign .add (.ident "x") (.numLit 1))]
  == mixed

/-! ## ToNumber refuses a BigInt -/

#guard outcome (expr (.call (.member (.ident "Math") "abs") [big 1]))
  == "uncaught: TypeError: Cannot convert a BigInt value to a number"
#guard outcome (expr (.call (.ident "isNaN") [big 1]))
  == "uncaught: TypeError: Cannot convert a BigInt value to a number"

/-! ## The `BigInt` function -/

private def call (f : Expr) (args : List Expr) : Expr := .call f args
private def bigInt (args : List Expr) : Expr := call (.ident "BigInt") args
private def static (m : String) (args : List Expr) : Expr :=
  call (.member (.ident "BigInt") m) args
private def send (o : Expr) (m : String) (args : List Expr := []) : Expr :=
  call (.member o m) args

#guard outcome (expr (.unary .typeof (.ident "BigInt"))) == "function"
#guard outcome (expr (bigInt [.numLit 42])) == "42n"
#guard outcome (expr (bigInt [.numLit 1e21])) == "1000000000000000000000n"
#guard outcome (expr (bigInt [.strLit " 0x1F "])) == "31n"
#guard outcome (expr (bigInt [.strLit ""])) == "0n"
#guard outcome (expr (bigInt [.boolLit true])) == "1n"
#guard outcome (expr (bigInt [big 7])) == "7n"
#guard outcome (expr (bigInt [.numLit 1.5]))
  == "uncaught: RangeError: The number 1.5 cannot be converted to a BigInt because it is not an integer"
#guard (outcome (expr (bigInt [.ident "NaN"]))).startsWith "uncaught: RangeError"
#guard outcome (expr (bigInt [.strLit "1n"])) == "uncaught: SyntaxError: Cannot convert 1n to a BigInt"
#guard (outcome (expr (bigInt []))).startsWith "uncaught: TypeError"
#guard (outcome (expr (bigInt [.nullLit]))).startsWith "uncaught: TypeError"
-- It has a `[[Construct]]`, and all that does is refuse.
#guard outcome (expr (.new (.ident "BigInt") [.numLit 1]))
  == "uncaught: TypeError: BigInt is not a constructor"

#guard outcome (expr (static "asIntN" [.numLit 8, big 255])) == "-1n"
#guard outcome (expr (static "asUintN" [.numLit 8, big (-1)])) == "255n"
#guard outcome (expr (static "asUintN" [.numLit 64, big (-1)])) == "18446744073709551615n"
-- The width is ToIndex, read before the value is converted.
#guard outcome (expr (static "asIntN" [.numLit (-1), big 0])) == "uncaught: RangeError: Invalid index"
#guard (outcome (expr (static "asIntN" [.numLit 8, .numLit 1]))).startsWith "uncaught: TypeError"

/-! ## `BigInt.prototype` and the wrapper object -/

#guard outcome (expr (send (big 255) "toString")) == "255"
#guard outcome (expr (send (big 255) "toString" [.numLit 16])) == "ff"
#guard outcome (expr (send (big (-255)) "toString" [.numLit 2])) == "-11111111"
#guard outcome (expr (send (big 1) "toString" [.numLit 1]))
  == "uncaught: RangeError: toString() radix must be between 2 and 36"
#guard outcome (expr (send (big 5) "valueOf")) == "5n"
#guard outcome (expr (send (big 5) "toLocaleString")) == "5"
#guard outcome (expr (send (.member (.ident "BigInt") "prototype") "valueOf"))
  == "uncaught: TypeError: BigInt.prototype.valueOf requires that 'this' be a BigInt"

private def wrapped (i : Int) : Expr := call (.ident "Object") [big i]

#guard outcome (expr (.unary .typeof (wrapped 1))) == "object"
#guard outcome (expr (send (wrapped 5) "valueOf")) == "5n"
-- A wrapper converts through `valueOf`, so it is arithmetic's operand.
#guard outcome (expr (.binary .add (wrapped 1) (big 1))) == "2n"
#guard outcome (expr (.binary .looseEq (wrapped 1) (big 1))) == "true"
#guard outcome (expr (call (.member (.member (.member (.ident "Object") "prototype") "toString")
    "call") [big 1])) == "[object BigInt]"

/-! ## Where a BigInt meets the rest of the library -/

-- `Number` is the one conversion to a Number, and it rounds.
#guard outcome (expr (call (.ident "Number") [big 42])) == "42"
#guard outcome (expr (call (.ident "Number") [big (2 ^ 53 + 1)])) == "9007199254740992"
#guard outcome (expr (call (.ident "String") [big 42])) == "42"
#guard outcome (expr (call (.ident "Boolean") [big 0])) == "false"
#guard outcome (expr (call (.member (.ident "Number") "isInteger") [big 1])) == "false"
#guard outcome (expr (send (.arrayLit [big 1, big 2]) "includes" [big 2])) == "true"
#guard outcome (expr (.template ["", ""] [big 7])) == "7"
#guard outcome (expr (call (.member (.ident "JSON") "stringify") [big 1]))
  == "uncaught: TypeError: Do not know how to serialize a BigInt"
#guard outcome (expr (call (.member (.ident "JSON") "stringify") [wrapped 1]))
  == "uncaught: TypeError: Do not know how to serialize a BigInt"
-- A program may give BigInts a JSON form: `toJSON` is looked up on the primitive.
#guard outcome [
    .exprStmt (.assign (.member (.member (.ident "BigInt") "prototype") "toJSON")
      (.funcExpr none [] [.returnStmt (some (send .this "toString"))])),
    .exprStmt (call (.member (.ident "JSON") "stringify") [.arrayLit [big 12]])] == "[\"12\"]"

import Tarski.Eval
import Tarski.Format

/-! `==` and `!=`: IsLooselyEqual (7.2.13).

The table's rows call each other — a Boolean becomes a Number and the
comparison starts again, an object becomes a primitive and it starts
again — so they are pinned together. Every case is checked under both
operators: `!=` is the negation and nothing else.

What is observable beyond the answer is *which* operand is converted and
how often: an object against a primitive is ToPrimitive once under the
default hint, and two objects, or an object against `null` or
`undefined`, are answered with no conversion at all. -/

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
private def str (s : String) : Expr := .strLit s
private def nan : Expr := .binary .div (num 0.0) (num 0.0)

/-- `<pre>; l == r;` is `expected` and `<pre>; l != r;` is its negation. -/
private def looseAfter (pre : List Stmt) (l r : Expr) (expected : Bool) : Bool :=
  outcome (pre ++ [.exprStmt (.binary .looseEq l r)]) == toString expected
    && outcome (pre ++ [.exprStmt (.binary .looseNe l r)]) == toString (!expected)

/-- The same with nothing declared, and in both operand orders: the
relation is symmetric. -/
private def loose (l r : Expr) (expected : Bool) : Bool :=
  looseAfter [] l r expected && looseAfter [] r l expected

/-! ## Operands of one type compare as `===` does -/

#guard loose (num 1.0) (num 1.0) true
#guard loose (num 1.0) (num 2.0) false
#guard loose (str "a") (str "a") true
#guard loose (str "a") (str "b") false
#guard loose (.boolLit true) (.boolLit true) true
#guard loose (.boolLit true) (.boolLit false) false
#guard loose .nullLit .nullLit true
#guard loose .undefLit .undefLit true

-- `NaN == NaN` is false, and the two zeros are equal.
#guard loose nan nan false
#guard loose (num 0.0) (.unary .neg (num 0.0)) true

/-! ## `null` and `undefined` equal each other and nothing else -/

#guard loose .nullLit .undefLit true
#guard loose .nullLit (num 0.0) false
#guard loose .undefLit (num 0.0) false
#guard loose .nullLit (str "") false
#guard loose .undefLit (str "undefined") false
#guard loose .nullLit (.boolLit false) false
#guard loose .undefLit (.boolLit false) false
#guard loose .undefLit nan false

/-! ## A Number and a String compare after ToNumber of the string -/

#guard loose (str "1") (num 1.0) true
#guard loose (str "") (num 0.0) true
#guard loose (str " 12 ") (num 12.0) true
#guard loose (str "0x10") (num 16.0) true
#guard loose (str "a") (num 0.0) false
-- `"a" == NaN`: ToNumber of `"a"` is NaN, which equals nothing.
#guard loose (str "a") nan false

/-! ## A Boolean is converted with ToNumber and the comparison starts again -/

#guard loose (.boolLit true) (num 1.0) true
#guard loose (.boolLit false) (num 0.0) true
#guard loose (.boolLit true) (num 2.0) false
-- And then meets the String row: `true == "1"`, `false == ""`.
#guard loose (.boolLit true) (str "1") true
#guard loose (.boolLit false) (str "") true
#guard loose (.boolLit true) (str "true") false

/-! ## An object against a primitive is ToPrimitive, default hint, once -/

/-- `{ valueOf: function () { return <e>; } }` -/
private def valued (e : Expr) : Expr :=
  .objectLit [.init "valueOf" (.funcExpr none [] [.returnStmt (some e)])]

-- An object with a `valueOf` against a Number, on either side.
#guard loose (valued (num 6.0)) (num 6.0) true
#guard loose (valued (num 6.0)) (num 7.0) false

-- The result goes round the table again: `{ valueOf: () => "1" } == 1`,
-- `{ valueOf: () => 1 } == true`.
#guard loose (valued (str "1")) (num 1.0) true
#guard loose (valued (num 1.0)) (.boolLit true) true

-- Against a String, through `toString` when `valueOf` gives no primitive:
-- `[1, 2] == "1,2"`.
#guard loose (.arrayLit [num 1.0, num 2.0]) (str "1,2") true
#guard loose (.objectLit []) (str "[object Object]") true

-- `{ [Symbol.toPrimitive](h) { return h; } } == "default"` — the hint.
#guard loose
    (.objectLit
      [ .method .method (.computed (.member (.ident "Symbol") "toPrimitive")) ["h"]
          [.returnStmt (some (.ident "h"))] ])
    (str "default") true

/-- `let n = 0; const o = { valueOf: function () { n++; return 1; } };`
`const p = { valueOf: function () { n++; return 1; } };` -/
private def counting : List Stmt :=
  let counter : Expr :=
    .objectLit [.init "valueOf" (.funcExpr none []
      [.exprStmt (.update .inc false (.ident "n")), .returnStmt (some (num 1.0))])]
  [ .varDecl .«let» [{ target := "n", init := some (num 0.0) }],
    .varDecl .«const» [{ target := "o", init := some counter }],
    .varDecl .«const» [{ target := "p", init := some counter }] ]

/-- `<e>; n;` over `counting`: how many conversions ran. -/
private def conversions (e : Expr) : String :=
  outcome (counting ++ [.exprStmt e, .exprStmt (.ident "n")])

-- `o == 1; n;` and `1 != o; n;` — one conversion.
#guard conversions (.binary .looseEq (.ident "o") (num 1.0)) == "1"
#guard conversions (.binary .looseNe (num 1.0) (.ident "o")) == "1"

/-! ## Two objects, and an object against `null` or `undefined`, convert nothing -/

-- `o == p` is false though both would convert to 1, and `o == o` is true.
#guard looseAfter counting (.ident "o") (.ident "p") false
#guard looseAfter counting (.ident "o") (.ident "o") true
#guard conversions (.binary .looseEq (.ident "o") (.ident "p")) == "0"
#guard conversions (.binary .looseNe (.ident "o") (.ident "o")) == "0"

-- `o == null`, `undefined == o`: false, and `valueOf` is not called.
#guard looseAfter counting (.ident "o") .nullLit false
#guard looseAfter counting .undefLit (.ident "o") false
#guard conversions (.binary .looseEq (.ident "o") .nullLit) == "0"
#guard conversions (.binary .looseEq .undefLit (.ident "o")) == "0"
#guard conversions (.binary .looseNe .nullLit (.ident "o")) == "0"

/-! ## A conversion that throws -/

-- `({ valueOf: function () { throw "boom"; } }) == 1`
#guard outcome
    [.exprStmt (.binary .looseEq
      (.objectLit [.init "valueOf" (.funcExpr none [] [.throwStmt (str "boom")])]) (num 1.0))]
  == "uncaught: boom"
#guard outcome
    [.exprStmt (.binary .looseNe (num 1.0)
      (.objectLit [.init "valueOf" (.funcExpr none [] [.throwStmt (str "boom")])]))]
  == "uncaught: boom"

/-! ## A Symbol is equal only to itself -/

private def withSymbol : List Stmt :=
  [.varDecl .«const» [{ target := "s", init := some (.call (.ident "Symbol") [str "x"]) }]]

#guard looseAfter withSymbol (.ident "s") (.ident "s") true
#guard looseAfter withSymbol (.ident "s") (.call (.ident "Symbol") [str "x"]) false

-- Against a String or a Number it is `false`, not the TypeError ToNumber
-- of a Symbol would be; likewise a Boolean, `null`, and `undefined`.
#guard looseAfter withSymbol (.ident "s") (str "x") false
#guard looseAfter withSymbol (num 1.0) (.ident "s") false
#guard looseAfter withSymbol (.ident "s") (.boolLit true) false
#guard looseAfter withSymbol (.ident "s") .nullLit false
#guard looseAfter withSymbol .undefLit (.ident "s") false

-- An object against a Symbol is converted: `{ valueOf: () => s } == s`.
#guard looseAfter withSymbol (valued (.ident "s")) (.ident "s") true
#guard looseAfter withSymbol (.ident "s") (valued (.ident "s")) true
#guard looseAfter withSymbol (.objectLit []) (.ident "s") false

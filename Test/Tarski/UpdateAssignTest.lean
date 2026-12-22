import Tarski.Eval
import Tarski.Format

/-! `++`, `--`, compound assignment, and `void`; and the order a computed
reference refuses a `null` base in, for every form that takes one.

All three read a target and then write it, and what they share is the
order they do it in. The target's *reference* is computed once — so a
computed key is evaluated once, not twice — the old value is read before
the right-hand side runs, and the write goes through the same dead-zone
and `const` checks a plain assignment does.

`++` and `--` coerce with ToNumeric, so `true++` is 2 and a missing
property steps to NaN. Compound assignment does not coerce to a number
first: `+=` is `+`, so a string operand concatenates. -/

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

/-- `let x = <value>;` -/
private def letX (value : Expr) : Stmt :=
  .varDecl .«let» [{ target := "x", init := some value }]

private def x : Expr := .ident "x"

/-! ## `++` and `--` on an identifier -/

-- `let x = 1; x++;` — the postfix form answers the old value.
#guard outcome [letX (num 1.0), .exprStmt (.update .inc false (.ident "x"))] == "1"

-- `let x = 1; x++; x;` — and leaves the new one behind.
#guard outcome
    [letX (num 1.0), .exprStmt (.update .inc false (.ident "x")), .exprStmt x] == "2"

-- `let x = 1; ++x;` — the prefix form answers the new value.
#guard outcome [letX (num 1.0), .exprStmt (.update .inc true (.ident "x"))] == "2"

-- `let x = 1; x--;` and `let x = 1; --x;`
#guard outcome [letX (num 1.0), .exprStmt (.update .dec false (.ident "x"))] == "1"
#guard outcome [letX (num 1.0), .exprStmt (.update .dec true (.ident "x"))] == "0"

-- `let b = true; b++; b;` — ToNumeric first, so a boolean becomes a
-- number and then steps.
#guard outcome
    [ .varDecl .«let» [{ target := "b", init := some (.boolLit true) }],
      .exprStmt (.update .inc false (.ident "b")),
      .exprStmt (.ident "b") ]
  == "2"

-- `let x = 1; x += 0 / 0; x++;` — NaN steps to NaN.
#guard outcome
    [ letX (.binary .div (num 0.0) (num 0.0)),
      .exprStmt (.update .inc true (.ident "x")) ]
  == "NaN"

-- `Infinity++` through a binding: the arithmetic is binary64, so it does
-- not move.
#guard outcome [letX (.ident "Infinity"), .exprStmt (.update .inc true (.ident "x"))]
  == "Infinity"

/-! ## The same checks a plain assignment makes -/

-- `const c = 1; c++;`
#guard outcome
    [ .varDecl .«const» [{ target := "c", init := some (num 1.0) }],
      .exprStmt (.update .inc false (.ident "c")) ]
  == "uncaught: TypeError: Assignment to constant variable."

-- `{ x++; let x = 1; }` — a write in the dead zone throws where the read
-- would have.
#guard outcome
    [.block [.exprStmt (.update .inc false (.ident "x")), letX (num 1.0)]]
  == "uncaught: ReferenceError: Cannot access 'x' before initialization"

-- `nope++;`
#guard outcome [.exprStmt (.update .inc false (.ident "nope"))]
  == "uncaught: ReferenceError: nope is not defined"

-- `NaN++` — the global value properties are not writable.
#guard outcome [.exprStmt (.update .inc false (.ident "NaN"))]
  == "uncaught: TypeError: Assignment to constant variable."

/-! ## `++` on a property, and the reference evaluated once -/

-- `const o = { n: 1 }; o.n++; o["n"];`
#guard outcome
    [ .varDecl .«const» [{ target := "o", init := some (.objectLit [.init "n" (num 1.0)]) }],
      .exprStmt (.update .inc false (.member (.ident "o") "n")),
      .exprStmt (.index (.ident "o") (.strLit "n")) ]
  == "2"

-- `const o = {}; o.p++;` — a missing property reads `undefined`, which
-- ToNumeric makes NaN.
#guard outcome
    [ .varDecl .«const» [{ target := "o", init := some (.objectLit []) }],
      .exprStmt (.update .inc true (.member (.ident "o") "p")) ]
  == "NaN"

-- `const xs = [0, 0]; let i = 0; xs[i++] = 5; i + ":" + xs[0];` — the
-- index expression runs once, so the write lands at 0 and `i` ends at 1.
#guard outcome
    [ .varDecl .«const» [{ target := "xs", init := some (.arrayLit [num 0.0, num 0.0]) }],
      .varDecl .«let» [{ target := "i", init := some (num 0.0) }],
      .exprStmt (.assign (.index (.ident "xs") (.update .inc false (.ident "i"))) (num 5.0)),
      .exprStmt
        (.binary .add
          (.binary .add (.ident "i") (.strLit ":"))
          (.index (.ident "xs") (num 0.0))) ]
  == "1:5"

-- `const xs = [1, 1]; let i = 0; xs[i++]++; i + ":" + xs[0] + ":" + xs[1];`
-- — and an update through a computed key evaluates that key once too.
#guard outcome
    [ .varDecl .«const» [{ target := "xs", init := some (.arrayLit [num 1.0, num 1.0]) }],
      .varDecl .«let» [{ target := "i", init := some (num 0.0) }],
      .exprStmt (.update .inc false (.index (.ident "xs") (.update .inc false (.ident "i")))),
      .exprStmt
        (.binary .add
          (.binary .add
            (.binary .add
              (.binary .add (.ident "i") (.strLit ":"))
              (.index (.ident "xs") (num 0.0)))
            (.strLit ":"))
          (.index (.ident "xs") (num 1.0))) ]
  == "1:2:1"

/-! ## The compound operators -/

private def compound (op : BinaryOp) (start amount : Float) : String :=
  outcome [letX (num start), .exprStmt (.compoundAssign op (.ident "x") (num amount))]

#guard compound .add 1.0 2.0 == "3"
#guard compound .sub 1.0 1.0 == "0"
#guard compound .mul 2.0 3.0 == "6"
#guard compound .div 6.0 2.0 == "3"
#guard compound .rem 6.0 4.0 == "2"
#guard compound .exponent 2.0 10.0 == "1024"
#guard compound .shl 1.0 4.0 == "16"
#guard compound .sar (-16.0) 2.0 == "-4"
#guard compound .shr (-1.0) 28.0 == "15"
#guard compound .bitAnd 12.0 10.0 == "8"
#guard compound .bitOr 12.0 10.0 == "14"
#guard compound .bitXor 12.0 10.0 == "6"

/-! ## The shifts, the bitwise operators, and `~`

Each is the library's operator on ToNumber of what ToPrimitive answers, so
what is pinned here is the dispatch and the coercion; the arithmetic is
pinned in `Test/Js/IntegerConversionsTest.lean`. -/

private def binop (op : BinaryOp) (l r : Expr) : String := outcome [.exprStmt (.binary op l r)]

#guard binop .shl (num 1.0) (num 31.0) == "-2147483648"
#guard binop .sar (num (-5.0)) (num 1.0) == "-3"
#guard binop .shr (num (-1.0)) (num 0.0) == "4294967295"
#guard binop .bitAnd (num 5.0) (num 3.0) == "1"
#guard binop .bitOr (num 5.0) (num 3.0) == "7"
#guard binop .bitXor (num 5.0) (num 3.0) == "6"
#guard outcome [.exprStmt (.unary .bitNot (num 5.0))] == "-6"

-- `"3" << "2"`, `true | 0`, `null ^ 1`, `undefined | 0`: operands go
-- through ToNumber, and a NaN is the word 0.
#guard binop .shl (.strLit "3") (.strLit "2") == "12"
#guard binop .bitOr (.boolLit true) (num 0.0) == "1"
#guard binop .bitXor .nullLit (num 1.0) == "1"
#guard binop .bitOr .undefLit (num 0.0) == "0"
#guard outcome [.exprStmt (.unary .bitNot (.strLit "x"))] == "-1"

-- `({ valueOf() { return 6; } }) & 3`: an object operand goes through
-- ToPrimitive with the number hint first.
#guard binop .bitAnd
    (.objectLit [.init "valueOf" (.funcExpr none [] [.returnStmt (some (num 6.0))])]) (num 3.0)
  == "2"

-- `Symbol() | 0` and `~Symbol()` are TypeErrors: a symbol has no ToNumber.
#guard binop .bitOr (.call (.ident "Symbol") []) (num 0.0)
  == "uncaught: TypeError: Cannot convert a Symbol value to a number"
#guard outcome [.exprStmt (.unary .bitNot (.call (.ident "Symbol") []))]
  == "uncaught: TypeError: Cannot convert a Symbol value to a number"

-- `let s = "a"; s += 1; s;` — `+=` is `+`, so a string operand
-- concatenates rather than coercing to a number.
#guard outcome
    [ .varDecl .«let» [{ target := "s", init := some (.strLit "a") }],
      .exprStmt (.compoundAssign .add (.ident "s") (num 1.0)),
      .exprStmt (.ident "s") ]
  == "a1"

-- `let x = 1; x += (x = 2); x;` — 13.15.2's order: the left side is read
-- before the right side runs, so this is 3 and not 4.
#guard outcome
    [ letX (num 1.0),
      .exprStmt (.compoundAssign .add (.ident "x") (.assign (.ident "x") (num 2.0))),
      .exprStmt x ]
  == "3"

-- `const o = {}; o.p += 1;` — `undefined + 1` is NaN.
#guard outcome
    [ .varDecl .«const» [{ target := "o", init := some (.objectLit []) }],
      .exprStmt (.compoundAssign .add (.member (.ident "o") "p") (num 1.0)) ]
  == "NaN"

-- `const o = { n: 1 }; o.n += 2; o.n;`
#guard outcome
    [ .varDecl .«const» [{ target := "o", init := some (.objectLit [.init "n" (num 1.0)]) }],
      .exprStmt (.compoundAssign .add (.member (.ident "o") "n") (num 2.0)),
      .exprStmt (.member (.ident "o") "n") ]
  == "3"

-- `let x = 2; x **= 10; x;` — `**=` is `**`, written back.
#guard outcome
    [ letX (num 2.0),
      .exprStmt (.compoundAssign .exponent (.ident "x") (num 10.0)),
      .exprStmt x ]
  == "1024"

-- `const o = { n: 3 }; o.n **= 2; o.n;`
#guard outcome
    [ .varDecl .«const» [{ target := "o", init := some (.objectLit [.init "n" (num 3.0)]) }],
      .exprStmt (.compoundAssign .exponent (.member (.ident "o") "n") (num 2.0)),
      .exprStmt (.member (.ident "o") "n") ]
  == "9"

-- `const xs = [3, 5]; let i = 0; xs[i++] **= 2; i + ":" + xs[0] + ":" + xs[1];`
-- — on a computed member, with the key evaluated once.
#guard outcome
    [ .varDecl .«const» [{ target := "xs", init := some (.arrayLit [num 3.0, num 5.0]) }],
      .varDecl .«let» [{ target := "i", init := some (num 0.0) }],
      .exprStmt
        (.compoundAssign .exponent
          (.index (.ident "xs") (.update .inc false (.ident "i"))) (num 2.0)),
      .exprStmt
        (.binary .add
          (.binary .add
            (.binary .add
              (.binary .add (.ident "i") (.strLit ":"))
              (.index (.ident "xs") (num 0.0)))
            (.strLit ":"))
          (.index (.ident "xs") (num 1.0))) ]
  == "1:9:5"

-- `const c = 1; c += 1;` — the same `const` refusal.
#guard outcome
    [ .varDecl .«const» [{ target := "c", init := some (num 1.0) }],
      .exprStmt (.compoundAssign .add (.ident "c") (num 1.0)) ]
  == "uncaught: TypeError: Assignment to constant variable."

/-! ## A computed target whose base is `null` or `undefined`

13.15.2 reads the target before it evaluates the right side, and the
read refuses a `null` or `undefined` base (ToObject) *before* it converts
the key (ToPropertyKey). So in `base[prop] op= expr()` neither `prop`'s
`toString` nor `expr` runs, and the script sees a TypeError (#114). `++`
and `--` read their target the same way. -/

/-- `const prop = { toString: function () { n++; throw "key"; } };` —
a key whose conversion is visible twice over: it counts and it throws. -/
private def throwingKey : Stmt :=
  .varDecl .«const» [{ target := "prop", init := some (.objectLit
    [.init "toString" (.funcExpr none []
      [.exprStmt (.update .inc false (.ident "n")), .throwStmt (.strLit "key")])]) }]

/-- `const expr = function () { n++; throw "rhs"; };` -/
private def throwingRhs : Stmt :=
  .varDecl .«const» [{ target := "expr", init := some (.funcExpr none []
    [.exprStmt (.update .inc false (.ident "n")), .throwStmt (.strLit "rhs")]) }]

/-- `let n = 0; const base = <base>;` and the two above. -/
private def nullBasePrelude (base : Expr) : List Stmt :=
  [ .varDecl .«let» [{ target := "n", init := some (num 0.0) }],
    .varDecl .«const» [{ target := "base", init := some base }],
    throwingKey, throwingRhs ]

private def baseProp : Target := .index (.ident "base") (.ident "prop")

-- `base[prop] += expr();` with a `null` base, then an `undefined` one:
-- the TypeError, not the key's throw and not the right side's.
#guard outcome (nullBasePrelude .nullLit ++
    [.exprStmt (.compoundAssign .add baseProp (.call (.ident "expr") []))])
  == "uncaught: TypeError: Cannot read properties of null"
#guard outcome (nullBasePrelude .undefLit ++
    [.exprStmt (.compoundAssign .add baseProp (.call (.ident "expr") []))])
  == "uncaught: TypeError: Cannot read properties of undefined"

-- `try { base[prop] ^= expr(); } catch (e) {} n;` — and neither ran.
#guard outcome (nullBasePrelude .nullLit ++
    [ .tryStmt
        [.exprStmt (.compoundAssign .bitXor baseProp (.call (.ident "expr") []))]
        (some { param := none, body := [] }) none,
      .exprStmt (.ident "n") ])
  == "0"

-- `base[prop]++;` and `--base[prop];` — the same read, the same order.
#guard outcome (nullBasePrelude .nullLit ++ [.exprStmt (.update .inc false baseProp)])
  == "uncaught: TypeError: Cannot read properties of null"
#guard outcome (nullBasePrelude .undefLit ++ [.exprStmt (.update .dec true baseProp)])
  == "uncaught: TypeError: Cannot read properties of undefined"

-- An object base still converts its key, and the key's throw is what the
-- script sees: `const base = {}; base[prop] += expr();`.
#guard outcome (nullBasePrelude (.objectLit []) ++
    [.exprStmt (.compoundAssign .add baseProp (.call (.ident "expr") []))])
  == "uncaught: key"

/-! ### The same order for a read, a call, a `delete`, and a plain assignment

GetValue, `delete` (13.5.1.2), and PutValue all run ToObject on the base
before ToPropertyKey on the key (#121). A plain assignment differs in one
thing: the right side is evaluated first, PutValue being the last step. -/

/-- `try { <e>; } catch (e) {} n;` — how many of the counting pieces ran. -/
private def ranBeforeRefusal (base e : Expr) : String :=
  outcome (nullBasePrelude base ++
    [ .tryStmt [.exprStmt e] (some { param := none, body := [] }) none,
      .exprStmt (.ident "n") ])

private def baseRead : Expr := .index (.ident "base") (.ident "prop")
private def baseCall : Expr := .call baseRead []
private def baseDelete : Expr := .delete baseRead

-- `base[prop];`, `base[prop]();`, `delete base[prop];` — the TypeError,
-- not the key's throw, for a `null` base and for an `undefined` one.
#guard [baseRead, baseCall, baseDelete].map
    (fun e => outcome (nullBasePrelude .nullLit ++ [.exprStmt e]))
  == List.replicate 3 "uncaught: TypeError: Cannot read properties of null"
#guard [baseRead, baseCall, baseDelete].map
    (fun e => outcome (nullBasePrelude .undefLit ++ [.exprStmt e]))
  == List.replicate 3 "uncaught: TypeError: Cannot read properties of undefined"

-- And the key's `toString` was never called.
#guard [baseRead, baseCall, baseDelete].map (ranBeforeRefusal .nullLit)
  == List.replicate 3 "0"
#guard [baseRead, baseCall, baseDelete].map (ranBeforeRefusal .undefLit)
  == List.replicate 3 "0"

-- `base[prop] = 1;` — a write is refused as a write.
#guard outcome (nullBasePrelude .nullLit ++ [.exprStmt (.assign baseProp (num 1.0))])
  == "uncaught: TypeError: Cannot set properties of null"
#guard outcome (nullBasePrelude .undefLit ++ [.exprStmt (.assign baseProp (num 1.0))])
  == "uncaught: TypeError: Cannot set properties of undefined"
#guard ranBeforeRefusal .nullLit (.assign baseProp (num 1.0)) == "0"
#guard ranBeforeRefusal .undefLit (.assign baseProp (num 1.0)) == "0"

-- `base[prop] = n++;` — the right side *is* evaluated before the refusal:
-- it is the one piece that ran.
#guard outcome (nullBasePrelude .nullLit ++
    [.exprStmt (.assign baseProp (.update .inc false (.ident "n")))])
  == "uncaught: TypeError: Cannot set properties of null"
#guard ranBeforeRefusal .nullLit (.assign baseProp (.update .inc false (.ident "n"))) == "1"
#guard ranBeforeRefusal .undefLit (.assign baseProp (.update .inc false (.ident "n"))) == "1"

-- `base[prop] = expr();` — so a right side that throws wins over it.
#guard outcome (nullBasePrelude .nullLit ++
    [.exprStmt (.assign baseProp (.call (.ident "expr") []))])
  == "uncaught: rhs"

-- An object base still converts its key, and the key's throw is what the
-- script sees.
#guard [baseRead, baseCall, baseDelete, .assign baseProp (num 1.0)].map
    (fun e => outcome (nullBasePrelude (.objectLit []) ++ [.exprStmt e]))
  == List.replicate 4 "uncaught: key"

/-- `let n = 0; const o = { p: 1 }; const k = { toString: function () {
n++; return "p"; } };` — a key that counts its conversions. -/
private def countingKey : List Stmt :=
  [ .varDecl .«let» [{ target := "n", init := some (num 0.0) }],
    .varDecl .«const» [{ target := "o", init := some (.objectLit [.init "p" (num 1.0)]) }],
    .varDecl .«const» [{ target := "k", init := some (.objectLit
      [.init "toString" (.funcExpr none []
        [ .exprStmt (.update .inc false (.ident "n")),
          .returnStmt (some (.strLit "p")) ])]) }] ]

-- `o[k] += 2; n;` — one conversion serves the read and the write.
#guard outcome (countingKey ++
    [ .exprStmt (.compoundAssign .add (.index (.ident "o") (.ident "k")) (num 2.0)),
      .exprStmt (.ident "n") ])
  == "1"

-- `o[k] += 2; o.p;` — and both went to the same property.
#guard outcome (countingKey ++
    [ .exprStmt (.compoundAssign .add (.index (.ident "o") (.ident "k")) (num 2.0)),
      .exprStmt (.member (.ident "o") "p") ])
  == "3"

/-- `<e>; n;` over `countingKey`. -/
private def conversions (e : Expr) : String :=
  outcome (countingKey ++ [.exprStmt e, .exprStmt (.ident "n")])

private def oK : Expr := .index (.ident "o") (.ident "k")

-- `o[k]; n;`, `delete o[k]; n;`, `o[k] = 2; n;` — one conversion each.
#guard conversions oK == "1"
#guard conversions (.delete oK) == "1"
#guard conversions (.assign (.index (.ident "o") (.ident "k")) (num 2.0)) == "1"

-- `o[k] = 2; o.p;` — and the write landed on the property the key names.
#guard outcome (countingKey ++
    [ .exprStmt (.assign (.index (.ident "o") (.ident "k")) (num 2.0)),
      .exprStmt (.member (.ident "o") "p") ])
  == "2"

-- `try { o[k](); } catch (e) {} n;` — a call converts it once as well,
-- before finding that `o.p` is not a function.
#guard outcome (countingKey ++
    [ .tryStmt [.exprStmt (.call oK [])] (some { param := none, body := [] }) none,
      .exprStmt (.ident "n") ])
  == "1"

-- `o[k]++; n;` — likewise for an update.
#guard outcome (countingKey ++
    [ .exprStmt (.update .inc false (.index (.ident "o") (.ident "k"))),
      .exprStmt (.ident "n") ])
  == "1"

/-! ## `void` and the empty statement -/

-- `void 0 === undefined;`
#guard outcome
    [.exprStmt (.binary .strictEq (.unary .void (num 0.0)) .undefLit)] == "true"

-- `let n = 0; void n++; n;` — the operand is evaluated, and its value
-- dropped.
#guard outcome
    [ .varDecl .«let» [{ target := "n", init := some (num 0.0) }],
      .exprStmt (.unary .void (.update .inc false (.ident "n"))),
      .exprStmt (.ident "n") ]
  == "1"

-- `void {};` — the value is never coerced, so an object with no
-- `valueOf` does not throw where `+{}` would.
#guard outcome [.exprStmt (.unary .void (.objectLit []))] == "undefined"

-- `1; ;` — and the empty statement completes empty.
#guard outcome [.exprStmt (num 1.0), .empty] == "1"

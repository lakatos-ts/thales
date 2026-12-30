import Tarski.Eval
import Tarski.Format

/-! `Symbol.dispose` and `Iterator.prototype[@@dispose]` (27.1.4.14).

`Symbol.dispose` is the fourteenth well-known symbol, a value like the
other thirteen. Explicit resource management — `using`, and the
`DisposableStack` family — is not modeled, so the one thing here that
reads it is the method an iterator inherits under it: call the
receiver's `return`, if it has one, and answer `undefined`. -/

open Tarski

/-- What the binary would print, so a case reads as its own stdout. -/
private def outcome (p : Program) : String :=
  match runScript p with
  | none => "<diverges>"
  | some (.error (.throw v), h) => s!"uncaught: {describeThrown h v}"
  | some (.error _, _) => "<abrupt>"
  | some (.ok none, _) => "<empty>"
  | some (.ok (some v), _) => formatValue v

/-- `const <n> = <e>;` -/
private def «let» (n : String) (e : Expr) : Stmt :=
  .varDecl .«const» [{ target := n, init := some e }]

/-- `Symbol.dispose`. -/
private def disposeSym : Expr := .member (.ident "Symbol") "dispose"

/-- `<it>[Symbol.dispose]()`. -/
private def dispose (it : Expr) : Expr := .call (.index it disposeSym) []

/-- `Iterator.prototype[Symbol.dispose]`. -/
private def method : Expr := .index (.member (.ident "Iterator") "prototype") disposeSym

/-- An object inheriting from `Iterator.prototype` with these members. -/
private def iter (members : List PropDef) : Expr :=
  .objectLit (.proto (.member (.ident "Iterator") "prototype") :: members)

/-! ## The symbol -/

#guard outcome
    [ .exprStmt (.call (.member (.arrayLit
        [ .unary .typeof disposeSym, .member disposeSym "description",
          .binary .strictEq disposeSym disposeSym,
          .binary .strictEq disposeSym (.member (.ident "Symbol") "iterator") ]) "join") []) ]
  == "symbol,Symbol.dispose,true,false"
#guard outcome [.exprStmt (.assign (.member (.ident "Symbol") "dispose") (.numLit 1.0))]
  == "uncaught: TypeError: Cannot assign to read only property 'dispose' of object '#<Object>'"

/-! ## The method -/

#guard outcome
    [ .exprStmt (.call (.member (.arrayLit
        [.member method "name", .member method "length"]) "join") []) ]
  == "[Symbol.dispose],0"

-- It calls `return`, on the receiver and with no arguments, and answers
-- `undefined` whatever `return` answered.
#guard outcome
    [ «let» "log" (.arrayLit []),
      «let» "it" (iter [.method .method "return" []
        [ .exprStmt (.call (.member (.ident "log") "push")
            [ .binary .strictEq .this (.ident "it"),
              .member (.ident "arguments") "length" ]),
          .returnStmt (some (.numLit 7.0)) ]]),
      .exprStmt (.call (.member (.ident "log") "push") [dispose (.ident "it")]),
      .exprStmt (.call (.member (.ident "log") "join") []) ]
  == "true,0,"

-- No `return` is nothing to do; a `return` that is not callable, or
-- that throws, is that failure.
#guard outcome [.exprStmt (dispose (iter []))] == "undefined"
#guard outcome [.exprStmt (dispose (iter [.init "return" (.numLit 1.0)]))]
  == "uncaught: TypeError: not a function"
#guard outcome
    [.exprStmt (dispose (iter [.method .method "return" [] [.throwStmt (.strLit "boom")]]))]
  == "uncaught: boom"

-- Every built-in iterator inherits it.
#guard outcome
    [ .exprStmt (.binary .strictEq
        (.index (.call (.member (.arrayLit []) "values") []) disposeSym) method) ]
  == "true"

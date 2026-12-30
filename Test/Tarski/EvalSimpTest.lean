import Tarski.Simp

/-! A closed, loop-free program reduces to its result under `simp`.

This is the shape every `@ensures` proof over the evaluator will take:
the recursive equations are theorems, so `simp` runs the program
symbolically until nothing is left but binary64 arithmetic, and the
arithmetic is closed by `decide` against the library's own definitions.
Nothing here is an unfolding of `evalWhile` — that one is `rw`'s, and
`Test/Tarski/WhileUnfoldTest.lean` is where it happens.

`decide` cannot do this job on its own: a `partial_fixpoint` definition
has equations, not a reduction behaviour, so the kernel does not compute
it. The `#eval` below is the other half — the compiled evaluator agrees
with the proved one. -/

open Tarski

/-- `let x = 3; const y = x * 2.5; y === 7.5 ? 1 : 0` -/
private def program : Program :=
  [ .varDecl .«let» [{ target := "x", init := some (.numLit 3.0) }],
    .varDecl .«const» [{ target := "y", init := some (.binary .mul (.ident "x") (.numLit 2.5)) }],
    .exprStmt (.cond (.binary .strictEq (.ident "y") (.numLit 7.5))
      (.numLit 1.0) (.numLit 0.0)) ]

@[local simp] private theorem three_times_two_and_a_half : (3.0 * 2.5 : Float) = 7.5 := by decide
@[local simp] private theorem seven_and_a_half_self : ((7.5 : Float) == 7.5) = true := by decide

set_option maxRecDepth 4000 in
example : runProgram program = some (.ok (some (.prim (.num 1.0)))) := by
  simp [tarski_eval, program]

/-- info: some (Except.ok (some (Tarski.Value.prim (Js.JsVal.num 1.000000)))) -/
#guard_msgs in
#eval repr (runProgram program)

/-- `let x = 3; (x = 4, x)` — the comma operator is an arm of `evalExpr`
like any other, so it reduces without an unfolding of its own. -/
private def commaProgram : Program :=
  [ .varDecl .«let» [{ target := "x", init := some (.numLit 3.0) }],
    .exprStmt (.comma (.assign (.ident "x") (.numLit 4.0)) (.ident "x")) ]

set_option maxRecDepth 4000 in
example : runProgram commaProgram = some (.ok (some (.prim (.num 4.0)))) := by
  simp [tarski_eval, commaProgram]

/-- `1 == true ? (null != undefined ? 0 : 1) : 0` — loose equality is in
the set: the comparison reduces to the library's ToNumber and `===`. -/
private def looseProgram : Program :=
  [ .exprStmt (.cond (.binary .looseEq (.numLit 1.0) (.boolLit true))
      (.cond (.binary .looseNe .nullLit .undefLit) (.numLit 0.0) (.numLit 1.0))
      (.numLit 0.0)) ]

@[local simp] private theorem one_self : ((1.0 : Float) == 1.0) = true := by decide

set_option maxRecDepth 4000 in
example : runProgram looseProgram = some (.ok (some (.prim (.num 1.0)))) := by
  simp [tarski_eval, looseProgram]

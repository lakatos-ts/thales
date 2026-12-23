// Copyright (C) 2026 the lakatos authors. All rights reserved.
/*---
description: |
    A parse-phase negative that parses: lemma answers with a program,
    which is the fail. Nothing is evaluated, so `$DONOTEVALUATE` never
    throws.
negative:
  phase: parse
  type: SyntaxError
---*/

$DONOTEVALUATE();

var accepted;

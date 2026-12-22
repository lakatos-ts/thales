# test262 results

The evaluator run against test262 at `419d3e0a2273ba01a3bfcbec423f2801425b8e93`, over `test/language`, `test/built-ins`, with a 10-second per-test timeout. Written by `sh scripts/test262-full.sh`; not edited by hand.

## By directory

| directory                              | tests |  pass | fail | unsupported | timeout | harness-error | not-run |
| -------------------------------------- | ----: | ----: | ---: | ----------: | ------: | ------------: | ------: |
| test/built-ins/AbstractModuleSource    |     8 |     0 |    0 |           0 |       0 |             0 |       8 |
| test/built-ins/AggregateError          |    24 |    20 |    3 |           1 |       0 |             0 |       0 |
| test/built-ins/Array                   |  2858 |  2732 |   74 |          18 |       0 |             0 |      34 |
| test/built-ins/ArrayIteratorPrototype  |    17 |     9 |    0 |           0 |       0 |             0 |       8 |
| test/built-ins/AsyncFunction           |    17 |     1 |    0 |          16 |       0 |             0 |       0 |
| test/built-ins/Boolean                 |    50 |    43 |    5 |           2 |       0 |             0 |       0 |
| test/built-ins/Error                   |    82 |    50 |   30 |           2 |       0 |             0 |       0 |
| test/built-ins/Function                |   426 |   159 |   47 |         132 |       0 |             0 |      88 |
| test/built-ins/Infinity                |     6 |     2 |    2 |           0 |       0 |             0 |       2 |
| test/built-ins/Iterator                |   619 |     4 |  441 |         174 |       0 |             0 |       0 |
| test/built-ins/JSON                    |   119 |   116 |    2 |           1 |       0 |             0 |       0 |
| test/built-ins/Math                    |   326 |   158 |  167 |           1 |       0 |             0 |       0 |
| test/built-ins/NaN                     |     6 |     2 |    2 |           0 |       0 |             0 |       2 |
| test/built-ins/NativeErrors            |    88 |    76 |   12 |           0 |       0 |             0 |       0 |
| test/built-ins/Number                  |   337 |   329 |    6 |           2 |       0 |             0 |       0 |
| test/built-ins/Object                  |  3280 |  2955 |  279 |          35 |       0 |             0 |      11 |
| test/built-ins/ShadowRealm             |    61 |     0 |   57 |           0 |       0 |             0 |       4 |
| test/built-ins/String                  |  1195 |   940 |  123 |         129 |       0 |             0 |       3 |
| test/built-ins/StringIteratorPrototype |     7 |     7 |    0 |           0 |       0 |             0 |       0 |
| test/built-ins/Symbol                  |    79 |    68 |    7 |           2 |       0 |             0 |       2 |
| test/built-ins/Temporal                |  4431 |     0 | 2280 |        2151 |       0 |             0 |       0 |
| test/built-ins/ThrowTypeError          |    13 |    10 |    3 |           0 |       0 |             0 |       0 |
| test/built-ins/decodeURI               |    55 |     0 |   27 |          28 |       0 |             0 |       0 |
| test/built-ins/decodeURIComponent      |    56 |     0 |   28 |          28 |       0 |             0 |       0 |
| test/built-ins/encodeURI               |    31 |     0 |   20 |          11 |       0 |             0 |       0 |
| test/built-ins/encodeURIComponent      |    31 |     0 |   20 |          11 |       0 |             0 |       0 |
| test/built-ins/global                  |    29 |    14 |   14 |           1 |       0 |             0 |       0 |
| test/built-ins/isFinite                |    15 |    13 |    2 |           0 |       0 |             0 |       0 |
| test/built-ins/isNaN                   |    15 |    13 |    2 |           0 |       0 |             0 |       0 |
| test/built-ins/parseFloat              |    54 |    51 |    2 |           1 |       0 |             0 |       0 |
| test/built-ins/parseInt                |    55 |    52 |    2 |           1 |       0 |             0 |       0 |
| test/built-ins/undefined               |     8 |     1 |    4 |           0 |       0 |             0 |       3 |
| test/language/arguments-object         |   147 |    88 |    2 |           0 |       0 |             0 |      57 |
| test/language/asi                      |    67 |    65 |    0 |           2 |       0 |             0 |       0 |
| test/language/block-scope              |    43 |    43 |    0 |           0 |       0 |             0 |       0 |
| test/language/comments                 |    27 |    12 |    6 |           3 |       0 |             0 |       6 |
| test/language/computed-property-names  |    48 |    16 |    0 |          32 |       0 |             0 |       0 |
| test/language/destructuring            |    17 |    15 |    0 |           2 |       0 |             0 |       0 |
| test/language/directive-prologue       |    51 |     0 |    0 |           0 |       0 |             0 |      51 |
| test/language/eval-code                |   344 |     5 |   64 |          52 |       0 |             0 |     223 |
| test/language/expressions              |  5483 |  3092 |  174 |        1160 |       0 |             3 |    1054 |
| test/language/function-code            |   217 |    93 |    6 |           9 |       0 |             0 |     109 |
| test/language/future-reserved-words    |    29 |    22 |    0 |           0 |       0 |             0 |       7 |
| test/language/global-code              |    28 |     5 |    6 |          12 |       0 |             0 |       5 |
| test/language/identifier-resolution    |    13 |     4 |    4 |           0 |       0 |             0 |       5 |
| test/language/identifiers              |   152 |   136 |    0 |           0 |       0 |            16 |       0 |
| test/language/import                   |   115 |     0 |    0 |           0 |       0 |             0 |     115 |
| test/language/line-terminators         |    24 |    15 |    7 |           2 |       0 |             0 |       0 |
| test/language/literals                 |   193 |   134 |   28 |          26 |       0 |             0 |       5 |
| test/language/module-code              |   380 |     1 |    0 |           0 |       0 |             0 |     379 |
| test/language/punctuators              |     1 |     0 |    0 |           1 |       0 |             0 |       0 |
| test/language/reserved-words           |    14 |    14 |    0 |           0 |       0 |             0 |       0 |
| test/language/rest-parameters          |    10 |    10 |    0 |           0 |       0 |             0 |       0 |
| test/language/source-text              |     1 |     1 |    0 |           0 |       0 |             0 |       0 |
| test/language/statementList            |    80 |    28 |   40 |          12 |       0 |             0 |       0 |
| test/language/statements               |  3898 |  2702 |  250 |         396 |       0 |             3 |     547 |
| test/language/types                    |    99 |    74 |    7 |           9 |       0 |             0 |       9 |
| test/language/white-space              |    61 |    20 |   16 |          25 |       0 |             0 |       0 |
| total                                  | 25940 | 14420 | 4271 |        4490 |       0 |            22 |    2737 |

## Not run and skipped

| kind                | tests | where             |
| ------------------- | ----: | ----------------- |
| noStrict            |  1377 | not-run column    |
| raw                 |     5 | not-run column    |
| async               |   791 | not-run column    |
| module              |   564 | not-run column    |
| budget              |     0 | not-run column    |
| parse-negative      |  4646 | outside the table |
| resolution-negative |    34 | outside the table |
| intl402             |     0 | outside the table |
| annex-b             |    69 | outside the table |
| out-of-scope        | 16851 | outside the table |

## Unsupported

| kind                           | tests |
| ------------------------------ | ----: |
| RegularExpressionLiteral       |  1640 |
| BigIntLiteral                  |   707 |
| ComputedPropertyName           |   354 |
| BinaryExpression ,             |   344 |
| Function constructor           |   193 |
| FunctionDeclaration generator  |   122 |
| AssignmentExpression >>>=      |   112 |
| BinaryExpression ==            |    77 |
| MetaProperty                   |    73 |
| ImportKeyword                  |    72 |
| BinaryExpression !=            |    64 |
| FunctionExpression generator   |    59 |
| MethodDefinition generator     |    43 |
| BinaryExpression <<            |    41 |
| BinaryExpression >>>           |    38 |
| FunctionDeclaration async      |    38 |
| AssignmentExpression \|=       |    32 |
| BinaryExpression &             |    32 |
| AssignmentExpression &=        |    31 |
| AssignmentExpression <<=       |    31 |
| AssignmentExpression >>=       |    31 |
| AssignmentExpression ^=        |    31 |
| BinaryExpression >>            |    31 |
| MethodDefinition numeric key   |    29 |
| ArrowFunctionExpression async  |    23 |
| AssignmentExpression &&=       |    22 |
| AssignmentExpression ??=       |    22 |
| AssignmentExpression \|\|=     |    22 |
| BinaryExpression ^             |    22 |
| BinaryExpression \|            |    22 |
| LogicalExpression ??           |    22 |
| FunctionExpression async       |    17 |
| MethodDefinition async         |    15 |
| UnaryExpression ~              |    15 |
| Decorator                      |    14 |
| $262.evalScript                |    12 |
| PropertyAccessExpression       |    11 |
| AssignmentExpression **=       |     5 |
| CallExpression                 |     4 |
| ElementAccessExpression        |     4 |
| PropertyDefinition numeric key |     4 |
| Property generator             |     3 |
| AccessorKeyword                |     2 |
| AssignmentExpression target    |     1 |
| DebuggerStatement              |     1 |
| Property async                 |     1 |
| WithStatement                  |     1 |

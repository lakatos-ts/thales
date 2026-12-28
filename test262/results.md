# test262 results

The evaluator run against test262 at `419d3e0a2273ba01a3bfcbec423f2801425b8e93`, over `test/language`, `test/built-ins`, with a 10-second per-test timeout. Written by `sh scripts/test262-full.sh`; not edited by hand.

## By directory

| directory                              | tests |  pass | fail | unsupported | timeout | harness-error | not-run |
| -------------------------------------- | ----: | ----: | ---: | ----------: | ------: | ------------: | ------: |
| test/built-ins/AbstractModuleSource    |     8 |     0 |    0 |           0 |       0 |             0 |       8 |
| test/built-ins/AggregateError          |    24 |    20 |    3 |           1 |       0 |             0 |       0 |
| test/built-ins/Array                   |  2858 |  2743 |   74 |           7 |       0 |             0 |      34 |
| test/built-ins/ArrayIteratorPrototype  |    17 |     9 |    0 |           0 |       0 |             0 |       8 |
| test/built-ins/AsyncFunction           |    17 |     1 |    0 |          16 |       0 |             0 |       0 |
| test/built-ins/Boolean                 |    50 |    44 |    5 |           1 |       0 |             0 |       0 |
| test/built-ins/Error                   |    82 |    50 |   30 |           2 |       0 |             0 |       0 |
| test/built-ins/Function                |   426 |   162 |   50 |         126 |       0 |             0 |      88 |
| test/built-ins/Infinity                |     6 |     2 |    2 |           0 |       0 |             0 |       2 |
| test/built-ins/Iterator                |   619 |     4 |  441 |         174 |       0 |             0 |       0 |
| test/built-ins/JSON                    |   119 |   116 |    2 |           1 |       0 |             0 |       0 |
| test/built-ins/Math                    |   326 |   158 |  167 |           1 |       0 |             0 |       0 |
| test/built-ins/NaN                     |     6 |     2 |    2 |           0 |       0 |             0 |       2 |
| test/built-ins/NativeErrors            |    88 |    76 |   12 |           0 |       0 |             0 |       0 |
| test/built-ins/Number                  |   337 |   331 |    6 |           0 |       0 |             0 |       0 |
| test/built-ins/Object                  |  3280 |  2978 |  277 |          14 |       0 |             0 |      11 |
| test/built-ins/ShadowRealm             |    61 |     0 |   57 |           0 |       0 |             0 |       4 |
| test/built-ins/String                  |  1195 |   970 |  122 |         100 |       0 |             0 |       3 |
| test/built-ins/StringIteratorPrototype |     7 |     7 |    0 |           0 |       0 |             0 |       0 |
| test/built-ins/Symbol                  |    79 |    69 |    8 |           0 |       0 |             0 |       2 |
| test/built-ins/Temporal                |  4431 |     0 | 2280 |        2151 |       0 |             0 |       0 |
| test/built-ins/ThrowTypeError          |    13 |    10 |    3 |           0 |       0 |             0 |       0 |
| test/built-ins/decodeURI               |    55 |     0 |   55 |           0 |       0 |             0 |       0 |
| test/built-ins/decodeURIComponent      |    56 |     0 |   56 |           0 |       0 |             0 |       0 |
| test/built-ins/encodeURI               |    31 |     0 |   31 |           0 |       0 |             0 |       0 |
| test/built-ins/encodeURIComponent      |    31 |     0 |   31 |           0 |       0 |             0 |       0 |
| test/built-ins/global                  |    29 |    14 |   14 |           1 |       0 |             0 |       0 |
| test/built-ins/isFinite                |    15 |    14 |    1 |           0 |       0 |             0 |       0 |
| test/built-ins/isNaN                   |    15 |    14 |    1 |           0 |       0 |             0 |       0 |
| test/built-ins/parseFloat              |    54 |    52 |    2 |           0 |       0 |             0 |       0 |
| test/built-ins/parseInt                |    55 |    53 |    2 |           0 |       0 |             0 |       0 |
| test/built-ins/undefined               |     8 |     1 |    4 |           0 |       0 |             0 |       3 |
| test/language/arguments-object         |   148 |    88 |    3 |           0 |       0 |             0 |      57 |
| test/language/asi                      |   102 |   101 |    1 |           0 |       0 |             0 |       0 |
| test/language/block-scope              |   109 |    43 |   66 |           0 |       0 |             0 |       0 |
| test/language/comments                 |    52 |    21 |    8 |           1 |       0 |             0 |      22 |
| test/language/computed-property-names  |    48 |    16 |    0 |          32 |       0 |             0 |       0 |
| test/language/destructuring            |    17 |    15 |    0 |           2 |       0 |             0 |       0 |
| test/language/directive-prologue       |    62 |     0 |    3 |           0 |       0 |             0 |      59 |
| test/language/eval-code                |   344 |     8 |  113 |           0 |       0 |             0 |     223 |
| test/language/export                   |     3 |     0 |    0 |           0 |       0 |             0 |       3 |
| test/language/expressions              |  7022 |  4287 | 1157 |         450 |       0 |             3 |    1125 |
| test/language/function-code            |   217 |    94 |    6 |           8 |       0 |             0 |     109 |
| test/language/future-reserved-words    |    55 |    30 |   18 |           0 |       0 |             0 |       7 |
| test/language/global-code              |    42 |    14 |   11 |          12 |       0 |             0 |       5 |
| test/language/identifier-resolution    |    14 |     5 |    4 |           0 |       0 |             0 |       5 |
| test/language/identifiers              |   268 |   251 |    1 |           0 |       0 |            16 |       0 |
| test/language/import                   |   125 |     6 |    0 |           0 |       0 |             0 |     119 |
| test/language/keywords                 |    25 |    25 |    0 |           0 |       0 |             0 |       0 |
| test/language/line-terminators         |    41 |    32 |    9 |           0 |       0 |             0 |       0 |
| test/language/literals                 |   338 |   238 |   60 |          26 |       0 |             0 |      14 |
| test/language/module-code              |   531 |     1 |    0 |           0 |       0 |             0 |     530 |
| test/language/punctuators              |    11 |    10 |    1 |           0 |       0 |             0 |       0 |
| test/language/reserved-words           |    27 |    26 |    0 |           0 |       0 |             0 |       1 |
| test/language/rest-parameters          |    11 |    10 |    1 |           0 |       0 |             0 |       0 |
| test/language/source-text              |     1 |     1 |    0 |           0 |       0 |             0 |       0 |
| test/language/statementList            |    80 |    32 |   40 |           8 |       0 |             0 |       0 |
| test/language/statements               |  4901 |  3037 | 1002 |         273 |       0 |             3 |     586 |
| test/language/types                    |   110 |    90 |   11 |           0 |       0 |             0 |       9 |
| test/language/white-space              |    67 |    26 |   16 |          25 |       0 |             0 |       0 |
| total                                  | 29169 | 16407 | 6269 |        3432 |       0 |            22 |    3039 |

## Not run and skipped

| kind                | tests | where             |
| ------------------- | ----: | ----------------- |
| noStrict            |  1479 | not-run column    |
| raw                 |    23 | not-run column    |
| async               |   791 | not-run column    |
| module              |   746 | not-run column    |
| budget              |     0 | not-run column    |
| resolution-negative |    34 | outside the table |
| intl402             |     0 | outside the table |
| annex-b             |    69 | outside the table |
| out-of-scope        | 18268 | outside the table |

## Unsupported

| kind                           | tests |
| ------------------------------ | ----: |
| RegularExpressionLiteral       |  1640 |
| BigIntLiteral                  |   707 |
| ComputedPropertyName           |   363 |
| Function constructor           |   193 |
| FunctionDeclaration generator  |   122 |
| ImportKeyword                  |    73 |
| FunctionExpression generator   |    59 |
| MetaProperty                   |    52 |
| MethodDefinition generator     |    43 |
| FunctionDeclaration async      |    38 |
| MethodDefinition numeric key   |    29 |
| ArrowFunctionExpression async  |    23 |
| FunctionExpression async       |    17 |
| MethodDefinition async         |    15 |
| Decorator                      |    14 |
| $262.evalScript                |    12 |
| PropertyAccessExpression       |    11 |
| CallExpression                 |     4 |
| ElementAccessExpression        |     4 |
| PropertyDefinition numeric key |     4 |
| Property generator             |     3 |
| AccessorKeyword                |     2 |
| AssignmentExpression target    |     1 |
| DebuggerStatement              |     1 |
| Property async                 |     1 |
| WithStatement                  |     1 |

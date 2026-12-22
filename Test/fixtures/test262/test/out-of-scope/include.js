// Copyright (C) 2026 the lakatos authors. All rights reserved.
/*---
description: |
    A test that includes a harness file the runner leaves out. The file is
    not in this tree: the test is skipped before its includes are read.
includes: [nativeFunctionMatcher.js]
---*/

assertNativeFunction(Object);

// Copyright (C) 2026 the lakatos authors. All rights reserved.
/*---
description: A test tagged with a feature the runner leaves out.
features: [Symbol.iterator, Proxy]
---*/

assert.sameValue(typeof Proxy, "function");

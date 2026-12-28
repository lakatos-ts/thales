# Domain Docs

How the engineering skills should consume this repo's domain documentation when exploring the codebase.

## Before exploring, read these

- **`CONTEXT.md`** at the repo root.
- **`docs/adr/`** — the two ADRs there describe a removed compiler and are historical; a new ADR that touches the area you're about to work in is worth reading.

If any of these files don't exist, **proceed silently**. Don't flag their absence; don't suggest creating them upfront. The `/domain-modeling` skill (reached via `/grill-with-docs` and `/improve-codebase-architecture`) creates them lazily when terms or decisions actually get resolved.

## File structure

Single-context repo:

```
/
├── CONTEXT.md
├── docs/adr/
│   ├── 0001-split-v0.6-prelude-from-indexing.md
│   └── 0002-resequence-0.7-as-completeness-release.md
├── Thales/
├── ThalesDsl/
├── ThalesEmit/
├── Js/
└── Tarski/
```

## Use the glossary's vocabulary

When your output names a domain concept (in an issue title, a refactor proposal, a hypothesis, a test name), use the term as defined in `CONTEXT.md`. Don't drift to synonyms the glossary explicitly avoids.

If the concept you need isn't in the glossary yet, that's a signal — either you're inventing language the project doesn't use (reconsider) or there's a real gap (note it for `/domain-modeling`).

## Flag ADR conflicts

ADR-0001 and ADR-0002 are historical (see `CONTEXT.md`), so contradicting them needs no flag. If your output contradicts a later ADR, surface it explicitly rather than silently overriding:

> _Contradicts ADR-0003 (…) — but worth reopening because…_

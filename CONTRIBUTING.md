# Contributing to E5X

E5X is a fresh implementation of ECMAScript for XML (ECMA-357), written from scratch with a formal verification layer backed by [Dafny](https://dafny.org/). It is not a fork of any existing project.

## Repository layout

```
packages/
  babel-plugin/   @e5x/babel-plugin — Babel 7+8 transform for E4X literals
  runtime/        @e5x/runtime — DOM-backed XML/XMLList, FontoXPath integration
dafny/            Formal specification (Dafny 4.x)
oracle/           Dafny-compiled JS oracle (conformance test sidecar; build artifact)
scripts/          Dafny pipeline and tooling scripts
DESIGN.md         Normative reference policy + XDM-over-DOM data model rationale
IMPLEMENTATION.md Phase status and proof gap tracker
```

## Prerequisites

- Node.js ≥ 22.18.0
- Dafny 4.x for the formal verification layer (see `dafny/BUILD.md`)

## Development

```sh
# Install workspace dependencies
npm ci

# Run the full Dafny gate (verify 132+ checks, build oracle, smoke test)
npm run build:dafny

# Run all package tests and lint
npm test
npm run lint
```

## Dafny

The `dafny/` directory contains the formal specification. All `.dfy` files must verify with 0 errors before any PR is merged. See `dafny/BUILD.md` for the full resolver order and environment variables.

## License

MIT. All code in this repository is original work.

# Development guide
This document describes the local development flow for this repository, including the Dafny verification/build stage and Babel plugin validation lanes.

## Prerequisites
- Node.js `^22.18.0 || >=24.11.0`
- npm (matching your Node install)
- Dafny 4.x (required for `build:dafny`)

## Install dependencies
```sh
npm ci
```

## Dafny pipeline (must be clean before downstream build/test stages)
Run the full Dafny gate:
```sh
npm run build:dafny
```

This runs:
1. `toolchain:check` — resolves Dafny command and validates major version.
2. `dafny:verify` — verifies all Dafny modules and fails on warnings/errors.
3. `dafny:build:js` — compiles Dafny modules to `generated/dafny/e4x-core.js`.
4. `dafny:smoke` — smoke-loads the generated artifact in Node.

## Main development commands
- Lint:
  ```sh
  npm run lint
  ```
- Test (Babel 7 lane):
  ```sh
  npm run test:babel7
  ```
- Test (Babel 8 lane):
  ```sh
  npm run test:babel8
  ```
- Full phase-1 local pipeline (Dafny + lint + both Babel lanes):
  ```sh
  npm run ci:phase1
  ```

## Dafny command resolution
Build scripts resolve Dafny in this order:
1. `DAFNY_BIN` (explicit path to `dafny`)
2. `DAFNY_TOOL_CMD` (full command prefix, e.g. `dotnet tool run dafny`)
3. `dafny` on PATH
4. `%USERPROFILE%\dafny\Dafny.exe` (Windows: standard user-local zip-release location)
5. `dotnet tool run dafny` (requires `dotnet tool restore` first)

If no resolver works, scripts fail with setup guidance.

Optional override:
- `DAFNY_EXPECTED_MAJOR` (default `4`)
- `DAFNY_SOLVER_PATH` (path to `z3` executable when Dafny cannot locate Z3 automatically, e.g. `dotnet tool` installs)

## Generated artifacts
- Dafny-generated JS output lives under `generated/dafny/`.
- Treat generated output as build artifact (do not manually edit generated files).

## CI notes
- CI runs a dedicated `dafny` job first.
- Lint and test jobs depend on that job and consume the `generated/dafny` artifact.

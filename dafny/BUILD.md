# Dafny build pipeline
This repository treats Dafny as a gated build stage before the JavaScript checks.

## Pipeline stages
1. `toolchain:check`
   - Resolves the Dafny command without hardcoded install paths.
   - Validates Dafny major version (default expected major: 4).
2. `dafny:verify`
   - Verifies every file in `dafnyFilesForVerify` (`scripts/dafny-utils.mjs`).
   - Fails on any verification warning or error.
   - The recorded result is the Dafny checkpoint in `IMPLEMENTATION.md`.
3. `dafny:build:js`
   - Compiles the prototype modules to `oracle/e4x-core.js`.
   - Compiles `dafny/E4xMutations.dfy` to `oracle/node-model.js`.
   - Both files are gitignored.
4. `dafny:smoke`
   - Loads the generated JS with Node to ensure the artifact is consumable.

## Commands
- Full Dafny gate:
  - `npm run build:dafny`
- JavaScript checks, after a Dafny change:
  - `npm test`
  - `npm run oracle:conformance`
  - `npm run traceability:check`

There is no `ci:phase1` script. Phase 6, the query annex, is deferred and is not part of this gate.

## Dafny command resolution
Resolution order for the Dafny executable:
1. `DAFNY_BIN` (explicit executable path)
2. `DAFNY_TOOL_CMD` (full command prefix, e.g. `dotnet tool run dafny`)
3. `dafny` on PATH
4. `%USERPROFILE%\dafny\Dafny.exe` (Windows: standard user-local zip-release location)
5. `dotnet tool run dafny` (requires `dotnet tool restore` first)

If no resolver works, the scripts fail with setup instructions.

## Optional environment variables
- `DAFNY_EXPECTED_MAJOR`
  - Default: `4`
  - Change only if intentionally validating against a different major version.
- `DAFNY_SOLVER_PATH`
  - Optional path to a `z3` executable.
  - Use this when Dafny cannot auto-locate Z3 (common with `dotnet tool run dafny` installs).
  - Example (PowerShell):
    - `$env:DAFNY_SOLVER_PATH = "C:\\path\\to\\z3.exe"`

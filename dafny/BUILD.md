# Dafny build pipeline

The Dafny pipeline, the `npm` commands, and the resolver order live in [DEVELOPMENT.md](../DEVELOPMENT.md).

That page covers:

- `npm run build:dafny` (`toolchain:check`, `dafny:verify`, `dafny:build:js`, `dafny:smoke`)
- `npm test`, `npm run oracle:conformance`, and `npm run traceability:check`
- `DAFNY_BIN`, `DAFNY_TOOL_CMD`, `dafny` on `PATH`, `%USERPROFILE%\dafny\Dafny.exe`, and `dotnet tool run dafny`
- `DAFNY_EXPECTED_MAJOR` and `DAFNY_SOLVER_PATH`

The recorded verify result is the Dafny checkpoint in [IMPLEMENTATION.md](../IMPLEMENTATION.md).

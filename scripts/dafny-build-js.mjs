/**
 * dafny-build-js.mjs
 *
 * Builds two Dafny oracle files, then patches each with a CommonJS
 * module.exports so they can be require()'d from conformance tests.
 *
* Oracle 1 — oracle/e4x-core.js
 *   Source: Types + Core + Prototype + E4XListPrototype + Serialise
 *   Exports: { _dafny, E4XTypes, E4XSettings, E4XInfoset, E4XXmlNames, E4XXmlParse, E4XToXml, E4XScope, E4XNames, E4XCore, E4XPrototype, E4XListPrototype, E4XSerialise, E4XConstruct, E4XInternal, E4XConvert, E4XLexical, E4XInitialiser, E4XIdentifiers, E4XAccessors, E4XStatements, E4XHeap, E4XHeapOps, E4XHeapMut }
 *   Used by: nodeKind, children, elements, text, Get, HasProperty, list, serialise tests
 *
 * Oracle 2 — oracle/node-model.js
 *   Source: E4xMutations.dfy (which imports Xdm.dfy)
 *   Exports: { _dafny, Xdm, E4xMutations }
 *   Used by: AddNamespaceBinding, DeleteChild, InsertChild, ReplaceChild tests
 */

import { appendFileSync } from 'node:fs';
import {
  oracleDir,
  compiledOutputFile,
  dafnyFilesForBuild,
  runDafny,
  printResult,
  fail,
  withOptionalSolverPath,
  ensureOracleDir
} from './dafny-utils.mjs';
import path from 'node:path';

ensureOracleDir();

// ── Oracle 1: e4x-core.js (read-only prototype) ────────────────────────────

const prototypeOracleFile = path.join(oracleDir, 'e4x-core.js');

const prototypeArgs = withOptionalSolverPath([
  'build', '--target', 'js',
  ...dafnyFilesForBuild.prototype,
  '--output', prototypeOracleFile
]);

process.stdout.write(
  `\n[1/2] Building prototype oracle (Types + Core + Prototype)\n`
);

{
  const { invocation, result } = runDafny(prototypeArgs);
  process.stdout.write(
    `  ${invocation.executable} ${[...invocation.prefixArgs, ...prototypeArgs].join(' ')}\n`
  );
  printResult(result);
  if (result.status !== 0) fail('Dafny prototype oracle build failed.');

  // Patch with CommonJS exports so oracle/test/*.test.js can require() it
  appendFileSync(prototypeOracleFile,
    `\n// E5X CommonJS exports — appended by scripts/dafny-build-js.mjs\n` +
    `if (typeof module !== 'undefined') {\n` +
    `  module.exports = {\n` +
    `    _dafny, E4XTypes, E4XSettings, E4XInfoset, E4XXmlNames, E4XXmlParse, E4XToXml, E4XScope, E4XNames, E4XCore, E4XPrototype,\n` +
    `    E4XListPrototype, E4XSerialise, E4XConstruct, E4XInternal, E4XConvert,\n` +
    `    E4XLexical, E4XInitialiser, E4XIdentifiers, E4XAccessors, E4XStatements,\n` +
    `    E4XHeap, E4XHeapOps, E4XHeapMut\n` +
    `  };\n` +
    `}\n`
  );
  process.stdout.write(`  → ${prototypeOracleFile}\n`);
}

// ── Oracle 2: node-model.js (mutable XDM + mutations) ─────────────────────

const mutationsArgs = withOptionalSolverPath([
  'build', '--target', 'js',
  ...dafnyFilesForBuild.mutations,
  '--output', compiledOutputFile
]);

process.stdout.write(
  `\n[2/2] Building mutations oracle (Xdm + E4xMutations)\n`
);

{
  const { invocation, result } = runDafny(mutationsArgs);
  process.stdout.write(
    `  ${invocation.executable} ${[...invocation.prefixArgs, ...mutationsArgs].join(' ')}\n`
  );
  printResult(result);
  if (result.status !== 0) fail('Dafny mutations oracle build failed.');

  appendFileSync(compiledOutputFile,
    `\n// E5X CommonJS exports — appended by scripts/dafny-build-js.mjs\n` +
    `if (typeof module !== 'undefined') {\n` +
    `  module.exports = { _dafny, Xdm, E4xMutations };\n` +
    `}\n`
  );
  process.stdout.write(`  → ${compiledOutputFile}\n`);
}

process.stdout.write('\nDafny oracle build complete.\n');

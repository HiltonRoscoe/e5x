/**
 * dafny-build-js.mjs
 *
 * Builds the compiled Dafny oracle (oracle/e4x-core.js), then appends CommonJS
 * module.exports so conformance tests can require() it.
 */

import { appendFileSync } from 'node:fs';
import {
  prototypeOracleFile,
  dafnyFilesForBuild,
  runDafny,
  printResult,
  fail,
  withOptionalSolverPath,
  ensureOracleDir
} from './dafny-utils.mjs';

ensureOracleDir();

const prototypeArgs = withOptionalSolverPath([
  'build', '--target', 'js',
  ...dafnyFilesForBuild.prototype,
  '--output', prototypeOracleFile
]);

process.stdout.write(
  '\nBuilding E4X oracle (oracle/e4x-core.js)\n'
);

const { invocation, result } = runDafny(prototypeArgs);
process.stdout.write(
  `  ${invocation.executable} ${[...invocation.prefixArgs, ...prototypeArgs].join(' ')}\n`
);
printResult(result);
if (result.status !== 0) fail('Dafny oracle build failed.');

// Patch with CommonJS exports so oracle/test/*.test.js can require() it
appendFileSync(prototypeOracleFile,
  '\n// E5X CommonJS exports — appended by scripts/dafny-build-js.mjs\n' +
  'if (typeof module !== \'undefined\') {\n' +
  '  module.exports = {\n' +
  '    _dafny, E4XTypes, E4XSettings, E4XInfoset, E4XXmlNames, E4XXmlParse, E4XToXml, E4XScope, E4XNames, E4XCore, E4XPrototype,\n' +
  '    E4XListPrototype, E4XSerialise, E4XConstruct, E4XInternal, E4XConvert,\n' +
  '    E4XLexical, E4XInitialiser, E4XIdentifiers, E4XAccessors, E4XStatements,\n' +
  '    E4XHeap, E4XHeapOps, E4XHeapMut, E4XHeapSetName\n' +
  '  };\n' +
  '}\n'
);
process.stdout.write(`  → ${prototypeOracleFile}\n`);
process.stdout.write('\nDafny oracle build complete.\n');

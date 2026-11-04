import {
  dafnyFilesForBuild,
  compiledOutputFile,
  runDafny,
  printResult,
  fail,
  withOptionalSolverPath,
  ensureOracleDir
} from './dafny-utils.mjs';

ensureOracleDir();

const args = withOptionalSolverPath([
  'build',
  '--target', 'js',
  ...dafnyFilesForBuild,
  '--output', compiledOutputFile
]);

const { invocation, result } = runDafny(args);

process.stdout.write(
  `Running Dafny build: ${invocation.executable} ${[...invocation.prefixArgs, ...args].join(' ')}\n`
);

printResult(result);

if (result.status !== 0) {
  fail('Dafny build failed.');
}

process.stdout.write(`Dafny JavaScript output written to: ${compiledOutputFile}\n`);

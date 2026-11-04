import {
  dafnyFilesForVerify,
  runDafny,
  printResult,
  fail,
  resolveSolverPath,
  withOptionalSolverPath
} from './dafny-utils.mjs';

const solverPath = resolveSolverPath();
const args = withOptionalSolverPath(['verify', ...dafnyFilesForVerify]);
const { invocation, result } = runDafny(args);
if (solverPath) {
  process.stdout.write(`Using Z3 solver path: ${solverPath}\n`);
}

process.stdout.write(
  `Running Dafny verification: ${invocation.executable} ${[...invocation.prefixArgs, ...args].join(' ')}\n`
);
printResult(result);

if (result.status !== 0) {
  fail('Dafny verification failed.');
}

const combinedOutput = `${result.stdout}\n${result.stderr}`;
if (/\bwarning\b/i.test(combinedOutput)) {
  fail('Dafny verification emitted warnings. Warnings are treated as errors in this pipeline.');
}

process.stdout.write('Dafny verification succeeded with no warnings.\n');

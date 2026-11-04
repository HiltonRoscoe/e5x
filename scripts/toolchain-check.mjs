import { resolveDafnyInvocation, runDafny, printResult, fail } from './dafny-utils.mjs';

const expectedMajor = Number(process.env.DAFNY_EXPECTED_MAJOR ?? 4);

const resolved = resolveDafnyInvocation();
process.stdout.write(
  `Using Dafny invocation: ${resolved.executable} ${resolved.prefixArgs.join(' ')}\n`
);

const { result } = runDafny(['--version']);
printResult(result);

if (result.status !== 0) {
  fail('Dafny is installed but failed to run --version.');
}

const versionText = `${result.stdout}\n${result.stderr}`;
const match = versionText.match(/(\d+)\.(\d+)\.(\d+)/);
if (!match) {
  fail('Unable to parse Dafny version output.');
}

const major = Number(match[1]);
if (major !== expectedMajor) {
  fail(
    `Unsupported Dafny major version ${major}. Expected ${expectedMajor}. Set DAFNY_EXPECTED_MAJOR to override if intentionally using a different major.`
  );
}

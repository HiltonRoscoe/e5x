import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
export const repoRoot = path.resolve(__dirname, '..');

// ---------------------------------------------------------------------------
// Dafny file lists
// ---------------------------------------------------------------------------

// All Dafny files verified in CI.
// Group 1 — read-only E4X prototype (immutable datatype model)
// Group 2 — XMLList prototype (flatMap aggregation)
// Group 3 — Serialisation (ToXMLString)
// Group 4 — Lemmas (single-node + XMLList proofs)
// Group 5 — Phase 3 id store (Heap, HeapOps, HeapMut)
export const dafnyFilesForVerify = [
  path.join(repoRoot, 'dafny', 'Types.dfy'),
  path.join(repoRoot, 'dafny', 'Settings.dfy'),
  path.join(repoRoot, 'dafny', 'Infoset.dfy'),
  path.join(repoRoot, 'dafny', 'XmlNames.dfy'),
  path.join(repoRoot, 'dafny', 'XmlParse.dfy'),
  path.join(repoRoot, 'dafny', 'ToXml.dfy'),
  path.join(repoRoot, 'dafny', 'Scope.dfy'),
  path.join(repoRoot, 'dafny', 'Names.dfy'),
  path.join(repoRoot, 'dafny', 'Core.dfy'),
  path.join(repoRoot, 'dafny', 'Prototype.dfy'),
  path.join(repoRoot, 'dafny', 'E4XListPrototype.dfy'),
  path.join(repoRoot, 'dafny', 'Serialise.dfy'),
  path.join(repoRoot, 'dafny', 'Construct.dfy'),
  path.join(repoRoot, 'dafny', 'Internal.dfy'),
  path.join(repoRoot, 'dafny', 'Convert.dfy'),
  path.join(repoRoot, 'dafny', 'Lexical.dfy'),
  path.join(repoRoot, 'dafny', 'Initialiser.dfy'),
  path.join(repoRoot, 'dafny', 'Identifiers.dfy'),
  path.join(repoRoot, 'dafny', 'Accessors.dfy'),
  path.join(repoRoot, 'dafny', 'Statements.dfy'),
  path.join(repoRoot, 'dafny', 'Heap.dfy'),
  path.join(repoRoot, 'dafny', 'HeapOps.dfy'),
  path.join(repoRoot, 'dafny', 'HeapMut.dfy'),
  path.join(repoRoot, 'dafny', 'HeapSetName.dfy'),
  path.join(repoRoot, 'dafny', 'Lemmas.dfy'),
  path.join(repoRoot, 'dafny', 'ListLemmas.dfy')
];

// Build target for the compiled oracle (oracle/e4x-core.js)
export const dafnyFilesForBuild = {
  prototype: [
    path.join(repoRoot, 'dafny', 'Types.dfy'),
    path.join(repoRoot, 'dafny', 'Settings.dfy'),
    path.join(repoRoot, 'dafny', 'Infoset.dfy'),
    path.join(repoRoot, 'dafny', 'XmlNames.dfy'),
    path.join(repoRoot, 'dafny', 'XmlParse.dfy'),
    path.join(repoRoot, 'dafny', 'ToXml.dfy'),
    path.join(repoRoot, 'dafny', 'Scope.dfy'),
    path.join(repoRoot, 'dafny', 'Names.dfy'),
    path.join(repoRoot, 'dafny', 'Core.dfy'),
    path.join(repoRoot, 'dafny', 'Prototype.dfy'),
    path.join(repoRoot, 'dafny', 'E4XListPrototype.dfy'),
    path.join(repoRoot, 'dafny', 'Serialise.dfy'),
    path.join(repoRoot, 'dafny', 'Construct.dfy'),
    path.join(repoRoot, 'dafny', 'Internal.dfy'),
    path.join(repoRoot, 'dafny', 'Convert.dfy'),
    path.join(repoRoot, 'dafny', 'Lexical.dfy'),
    path.join(repoRoot, 'dafny', 'Initialiser.dfy'),
    path.join(repoRoot, 'dafny', 'Identifiers.dfy'),
    path.join(repoRoot, 'dafny', 'Accessors.dfy'),
    path.join(repoRoot, 'dafny', 'Statements.dfy'),
    path.join(repoRoot, 'dafny', 'Heap.dfy'),
    path.join(repoRoot, 'dafny', 'HeapOps.dfy'),
    path.join(repoRoot, 'dafny', 'HeapMut.dfy'),
    path.join(repoRoot, 'dafny', 'HeapSetName.dfy')
  ]
};

// Oracle output path
export const oracleDir = path.join(repoRoot, 'oracle');
export const prototypeOracleFile = path.join(oracleDir, 'e4x-core.js');

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

function run(executable, args) {
  return spawnSync(executable, args, {
    cwd: repoRoot,
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe']
  });
}

export function printResult(result) {
  if (result.stdout) process.stdout.write(result.stdout);
  if (result.stderr) process.stderr.write(result.stderr);
  if (result.error) process.stderr.write(`${result.error.message}\n`);
}

export function fail(message, code = 1) {
  process.stderr.write(`${message}\n`);
  process.exit(code);
}

export function splitCommand(commandString) {
  const tokens = [];
  let current = '';
  let quote = null;
  for (const ch of commandString.trim()) {
    if (quote) {
      if (ch === quote) quote = null;
      else current += ch;
    } else if (ch === '"' || ch === "'") {
      quote = ch;
    } else if (/\s/.test(ch)) {
      if (current) {
        tokens.push(current);
        current = '';
      }
    } else {
      current += ch;
    }
  }
  if (current) tokens.push(current);
  return tokens;
}

export function resolveSolverPath() {
  if (process.env.DAFNY_SOLVER_PATH && process.env.DAFNY_SOLVER_PATH.trim() !== '') {
    const configured = process.env.DAFNY_SOLVER_PATH.trim();
    if (!existsSync(configured)) {
      fail(`DAFNY_SOLVER_PATH is set but does not exist: ${configured}`);
    }
    return configured;
  }
  return null;
}

export function withOptionalSolverPath(args) {
  const solverPath = resolveSolverPath();
  if (!solverPath) return args;
  return [...args, '--solver-path', solverPath];
}

export function resolveDafnyInvocation() {
  if (process.env.DAFNY_BIN && process.env.DAFNY_BIN.trim() !== '') {
    return { executable: process.env.DAFNY_BIN.trim(), prefixArgs: [] };
  }

  if (process.env.DAFNY_TOOL_CMD && process.env.DAFNY_TOOL_CMD.trim() !== '') {
    const [executable, ...prefixArgs] = splitCommand(process.env.DAFNY_TOOL_CMD);
    return { executable, prefixArgs };
  }

  const direct = run('dafny', ['--version']);
  if (direct.status === 0) {
    return { executable: 'dafny', prefixArgs: [] };
  }

  // Windows: check the standard user-local install location (%USERPROFILE%\dafny\Dafny.exe).
  // This is where the Dafny zip release unpacks by convention and where co-located Z3 lives.
  if (process.platform === 'win32' && process.env.USERPROFILE) {
    const windowsFallback = path.join(process.env.USERPROFILE, 'dafny', 'Dafny.exe');
    if (existsSync(windowsFallback)) {
      return { executable: windowsFallback, prefixArgs: [] };
    }
  }

  const dotnetTool = run('dotnet', ['tool', 'run', 'dafny', '--version']);
  if (dotnetTool.status === 0) {
    return { executable: 'dotnet', prefixArgs: ['tool', 'run', 'dafny'] };
  }

  fail(
    'Unable to locate Dafny. Set DAFNY_BIN to the dafny executable path, or install Dafny on PATH, install it as a local .NET tool (dotnet tool run dafny), or on Windows place the Dafny release at %USERPROFILE%\\dafny\\Dafny.exe.'
  );
}

export function runDafny(args) {
  const { executable, prefixArgs } = resolveDafnyInvocation();
  const result = run(executable, [...prefixArgs, ...args]);
  return { invocation: { executable, prefixArgs }, result };
}

export function ensureOracleDir() {
  if (!existsSync(oracleDir)) {
    mkdirSync(oracleDir, { recursive: true });
  }
}

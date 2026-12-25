import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { describe, it } from 'node:test';

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..', '..');
const bin = path.join(repo, 'packages', 'syntax', 'bin', 'e5x.js');

describe('e5x bin', () => {
  it('runs tea.e5x.js from the repository root', () => {
    const run = spawnSync(process.execPath, [bin, './examples/node/tea.e5x.js'], {
      cwd: repo,
      encoding: 'utf8'
    });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Tea/);
  });

  it('resolves the register hook when invoked from outside the workspace', () => {
    const target = path.join(repo, 'examples', 'node', 'tea.e5x.js');
    const run = spawnSync(process.execPath, [bin, target], {
      cwd: os.tmpdir(),
      encoding: 'utf8'
    });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Tea/);
  });

  it('prints usage when the file is missing or --help is passed', () => {
    const missing = spawnSync(process.execPath, [bin], { cwd: repo, encoding: 'utf8' });
    assert.strictEqual(missing.status, 1);
    assert.match(missing.stderr, /usage: e5x/);

    const help = spawnSync(process.execPath, [bin, '--help'], { cwd: repo, encoding: 'utf8' });
    assert.strictEqual(help.status, 0);
    assert.match(help.stderr, /usage: e5x/);
  });
});

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { describe, it } from 'node:test';

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..', '..');
const bin = path.join(repo, 'packages', 'syntax', 'bin', 'e5x.js');

describe('e5x bin', () => {
  it('runs tea.e5x.js', () => {
    const run = spawnSync(process.execPath, [bin, './examples/node/tea.e5x.js'], {
      cwd: repo,
      encoding: 'utf8'
    });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Tea/);
  });

  it('prints usage when the file is missing', () => {
    const run = spawnSync(process.execPath, [bin], { cwd: repo, encoding: 'utf8' });
    assert.strictEqual(run.status, 1);
    assert.match(run.stderr, /usage: e5x/);
  });
});

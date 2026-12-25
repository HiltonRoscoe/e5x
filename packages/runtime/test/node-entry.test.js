'use strict';

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const path = require('path');

const repo = path.resolve(__dirname, '..', '..', '..');

function runModule(source) {
  return spawnSync(process.execPath, ['--input-type=module', '-e', source], {
    cwd: repo,
    encoding: 'utf8'
  });
}

describe('@e5x/runtime/node', () => {
  it('parses a template without a manual DOM host', () => {
    const run = runModule(`
      import { xml } from '@e5x/runtime/node';
      const order = xml\`<order id="1"><item>Tea</item></order>\`;
      if (order.child('0').toString() !== 'Tea') process.exit(2);
    `);
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
  });

  it('leaves the main entry without a DOM host', () => {
    const run = runModule(`
      import { xml } from '@e5x/runtime';
      xml\`<order/>\`;
    `);
    assert.notStrictEqual(run.status, 0);
    assert.match(run.stderr, /no DOMParser/);
  });
});

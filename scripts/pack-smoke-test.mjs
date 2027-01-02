/**
 * Pack every publishable workspace into a tarball, inspect its file manifest,
 * install all packed tarballs into an isolated temporary consumer directory,
 * and verify CJS, ESM, Babel plugin, Vite plugin, register loader, and CLI usage.
 *
 * Usage:
 *   node ./scripts/pack-smoke-test.mjs [--manifest-only]
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

export const PACKAGE_SPECS = [
  {
    name: '@e5x/runtime',
    requiredFiles: [
      'package.json',
      'README.md',
      'src/index.js',
      'src/index.mjs',
      'src/index.d.ts',
      'src/node.js',
      'src/node.mjs',
      'src/node.d.ts'
    ]
  },
  {
    name: '@e5x/syntax',
    requiredFiles: [
      'package.json',
      'README.md',
      'bin/e5x.js',
      'src/index.js',
      'src/index.d.ts',
      'src/transform.js',
      'src/vite.js',
      'src/register.js',
      'src/loader.js'
    ]
  },
  {
    name: '@e5x/babel-plugin',
    requiredFiles: [
      'package.json',
      'README.md',
      'src/index.js',
      'src/index.d.ts'
    ]
  }
];

export const FORBIDDEN_PATTERNS = [
  /(^|\/)(test|tests|dafny|oracle)\//,
  /\.test\.[cm]?js$/,
  /\.dfy$/,
  /(^|\/)\.git(\/|$)/
];

/**
 * Normalize `npm pack --json` output across npm versions (npm 10/11 return an
 * array; npm 12+ returns an object keyed by package name for workspaces).
 */
export function normalizePackEntries(rawJson) {
  const parsed = typeof rawJson === 'string' ? JSON.parse(rawJson) : rawJson;
  if (Array.isArray(parsed)) return parsed;
  if (parsed && typeof parsed === 'object') {
    if (typeof parsed.name === 'string' && Array.isArray(parsed.files)) {
      return [parsed];
    }
    return Object.values(parsed);
  }
  throw new Error('Unexpected JSON structure from npm pack --json.');
}

/**
 * Validate a single `npm pack --json` entry against required and forbidden files.
 */
export function validateTarballEntry(entry, spec) {
  const errors = [];
  if (!entry || typeof entry !== 'object') {
    return [`Missing pack entry for ${spec.name}.`];
  }
  if (entry.name !== spec.name) {
    errors.push(`Pack entry name "${entry.name}" does not match expected "${spec.name}".`);
  }
  const paths = new Set((entry.files ?? []).map((f) => String(f.path).replace(/\\/g, '/')));

  for (const required of spec.requiredFiles) {
    if (!paths.has(required)) {
      errors.push(`${spec.name} tarball is missing required file "${required}".`);
    }
  }
  for (const filePath of paths) {
    for (const re of FORBIDDEN_PATTERNS) {
      if (re.test(filePath)) {
        errors.push(`${spec.name} tarball contains forbidden file "${filePath}".`);
        break;
      }
    }
  }
  return errors;
}

function runCommand(cmd, args, cwd, label) {
  const result = spawnSync(cmd, args, {
    cwd,
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe']
  });
  if (result.error) {
    throw new Error(`${label} failed to launch: ${result.error.message}`);
  }
  if (result.status !== 0) {
    const details = [result.stdout, result.stderr].filter(Boolean).join('\n').trim();
    throw new Error(`${label} failed with exit code ${result.status}:\n${details}`);
  }
  return result;
}

export function runPackSmokeTest({ rootDir = repoRoot, manifestOnly = false } = {}) {
  const tmpRoot = mkdtempSync(path.join(os.tmpdir(), 'e5x-pack-smoke-'));
  const tarballDir = path.join(tmpRoot, 'tarballs');
  const consumerDir = path.join(tmpRoot, 'consumer');
  mkdirSync(tarballDir, { recursive: true });
  mkdirSync(consumerDir, { recursive: true });

  const npmCmd = process.platform === 'win32' ? 'npm.cmd' : 'npm';

  try {
    const packed = [];
    const errors = [];

    for (const spec of PACKAGE_SPECS) {
      const res = runCommand(
        npmCmd,
        ['pack', '--workspace', spec.name, '--pack-destination', tarballDir, '--json'],
        rootDir,
        `npm pack ${spec.name}`
      );
      const entries = normalizePackEntries(res.stdout);
      const entry = entries.find((e) => e.name === spec.name) ?? entries[0];
      errors.push(...validateTarballEntry(entry, spec));

      const tgzPath = path.join(tarballDir, entry.filename);
      if (!existsSync(tgzPath)) {
        errors.push(`Expected packed tarball at ${tgzPath}, but it was not created.`);
      }
      packed.push({ name: spec.name, version: entry.version, filename: entry.filename, tgzPath });
      process.stdout.write(
        `Verified tarball manifest: ${entry.name}@${entry.version} (${entry.entryCount ?? entry.files.length} files, ${entry.size} bytes)\n`
      );
    }

    if (errors.length > 0) {
      throw new Error(`Tarball manifest validation failed:\n${errors.join('\n')}`);
    }

    if (manifestOnly) {
      return { packed, smokeTested: false };
    }

    writeFileSync(
      path.join(consumerDir, 'package.json'),
      JSON.stringify({ name: 'e5x-pack-smoke-consumer', private: true, version: '0.0.0' }, null, 2) + '\n',
      'utf8'
    );

    const installArgs = [
      'install',
      '--no-audit',
      '--no-fund',
      '--prefer-offline',
      ...packed.map((p) => p.tgzPath),
      'linkedom',
      '@babel/core'
    ];
    runCommand(npmCmd, installArgs, consumerDir, 'npm install packed tarballs');

    // 1. CJS runtime + Babel plugin smoke check
    const cjsSmoke = path.join(consumerDir, 'smoke.cjs');
    writeFileSync(
      cjsSmoke,
      [
        "const assert = require('node:assert/strict');",
        "const { XML, QName, Namespace, xml } = require('@e5x/runtime/node');",
        "const babel = require('@babel/core');",
        "const babelPlugin = require('@e5x/babel-plugin');",
        '',
        'const order = new XML(\'<order id="42"><item>Assam</item></order>\');',
        "assert.equal(order.attribute('id').toString(), '42');",
        "assert.equal(order.child('item').toString(), 'Assam');",
        "assert.equal(xml`<tea>Sencha</tea>`.toString(), 'Sencha');",
        "assert.equal(new QName('urn:t', 'item').toString(), '{urn:t}item');",
        "assert.equal(new Namespace('t', 'urn:t').uri, 'urn:t');",
        '',
        "const out = babel.transformSync('const x = <item id=\"1\">Tea</item>;', {",
        '  plugins: [babelPlugin]',
        '});',
        "assert.ok(out && out.code && out.code.includes('createElement'), 'Babel plugin should emit createElement');",
        "console.log('CJS smoke OK');"
      ].join('\n') + '\n',
      'utf8'
    );
    const cjsRes = runCommand(process.execPath, [cjsSmoke], consumerDir, 'CJS consumer smoke');
    process.stdout.write(cjsRes.stdout);

    // 2. ESM runtime + syntax API + Vite plugin smoke check
    const esmSmoke = path.join(consumerDir, 'smoke.mjs');
    writeFileSync(
      esmSmoke,
      [
        "import assert from 'node:assert/strict';",
        "import { XML, xml } from '@e5x/runtime/node';",
        "import { transform } from '@e5x/syntax';",
        "import { transform as transformDirect } from '@e5x/syntax/transform';",
        "import { e5x as e5xVite } from '@e5x/syntax/vite';",
        '',
        "assert.equal(new XML('<a/>').localName(), 'a');",
        "assert.equal(xml`<tea>Matcha</tea>`.toString(), 'Matcha');",
        "const lowered = transform('const t = <tea>Matcha</tea>;', 'sample.e5x.js');",
        "assert.ok(lowered.includes('@e5x/runtime'), 'transform should inject @e5x/runtime import');",
        "assert.equal(transformDirect('const t = <tea/>;', 'sample.e5x.js').includes('@e5x/runtime'), true);",
        "const plugin = e5xVite();",
        "assert.equal(plugin.name, '@e5x/syntax');",
        "assert.equal(typeof plugin.transform, 'function', 'Vite plugin should expose transform');",
        "console.log('ESM smoke OK');"
      ].join('\n') + '\n',
      'utf8'
    );
    const esmRes = runCommand(process.execPath, [esmSmoke], consumerDir, 'ESM consumer smoke');
    process.stdout.write(esmRes.stdout);

    // 3. Node --import @e5x/syntax/register + e5x CLI bin smoke check
    const e5xSample = path.join(consumerDir, 'sample.e5x.js');
    writeFileSync(
      e5xSample,
      [
        "import '@e5x/runtime/node';",
        'const order = <order id="7"><item>Oolong</item></order>;',
        'console.log(`${order.@id}:${order.item}`);'
      ].join('\n') + '\n',
      'utf8'
    );
    const regRes = runCommand(
      process.execPath,
      ['--import', '@e5x/syntax/register', e5xSample],
      consumerDir,
      '@e5x/syntax/register loader smoke'
    );
    if (regRes.stdout.trim() !== '7:Oolong') {
      throw new Error(`Unexpected @e5x/syntax/register output: ${JSON.stringify(regRes.stdout)}`);
    }
    process.stdout.write('Register loader smoke OK\n');

    const e5xBin = path.join(consumerDir, 'node_modules', '@e5x', 'syntax', 'bin', 'e5x.js');
    const binRes = runCommand(process.execPath, [e5xBin, e5xSample], consumerDir, 'e5x CLI bin smoke');
    if (binRes.stdout.trim() !== '7:Oolong') {
      throw new Error(`Unexpected e5x CLI output: ${JSON.stringify(binRes.stdout)}`);
    }
    process.stdout.write('CLI bin smoke OK\n');

    return { packed, smokeTested: true };
  } finally {
    rmSync(tmpRoot, { recursive: true, force: true });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const manifestOnly = process.argv.includes('--manifest-only');
  try {
    runPackSmokeTest({ rootDir: repoRoot, manifestOnly });
    process.stdout.write('Tarball pack and consumer smoke test passed.\n');
  } catch (err) {
    process.stderr.write(`::error::${err.message}\n`);
    process.exit(1);
  }
}

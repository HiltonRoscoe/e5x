import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';

import { parseReleaseTag, validateRelease } from './release-preflight.mjs';
import { PACKAGE_SPECS, normalizePackEntries, validateTarballEntry } from './pack-smoke-test.mjs';

function makeTempRepo({
  rootVersion = '0.6.0',
  runtimeVersion = '0.6.0',
  syntaxVersion = '0.6.0',
  babelVersion = '0.6.0',
  syntaxRuntimeDep = '^0.6.0',
  babelRuntimePeer = '^0.6.0',
  lockRootVersion = rootVersion,
  lockRuntimeVersion = runtimeVersion,
  lockSyntaxVersion = syntaxVersion,
  lockBabelVersion = babelVersion,
  lockSyntaxRuntimeDep = syntaxRuntimeDep,
  lockBabelRuntimePeer = babelRuntimePeer
} = {}) {
  const root = mkdtempSync(path.join(os.tmpdir(), 'e5x-release-test-'));
  for (const dir of ['packages/runtime', 'packages/syntax', 'packages/babel-plugin']) {
    mkdirSync(path.join(root, dir), { recursive: true });
  }
  writeFileSync(
    path.join(root, 'package.json'),
    JSON.stringify({ name: 'e5x', version: rootVersion, private: true }, null, 2)
  );
  writeFileSync(
    path.join(root, 'packages/runtime/package.json'),
    JSON.stringify({ name: '@e5x/runtime', version: runtimeVersion }, null, 2)
  );
  writeFileSync(
    path.join(root, 'packages/syntax/package.json'),
    JSON.stringify(
      {
        name: '@e5x/syntax',
        version: syntaxVersion,
        dependencies: { '@e5x/runtime': syntaxRuntimeDep }
      },
      null,
      2
    )
  );
  writeFileSync(
    path.join(root, 'packages/babel-plugin/package.json'),
    JSON.stringify(
      {
        name: '@e5x/babel-plugin',
        version: babelVersion,
        peerDependencies: { '@e5x/runtime': babelRuntimePeer }
      },
      null,
      2
    )
  );
  writeFileSync(
    path.join(root, 'package-lock.json'),
    JSON.stringify(
      {
        name: 'e5x',
        version: lockRootVersion,
        lockfileVersion: 3,
        packages: {
          '': { name: 'e5x', version: lockRootVersion },
          'packages/runtime': { name: '@e5x/runtime', version: lockRuntimeVersion },
          'packages/syntax': {
            name: '@e5x/syntax',
            version: lockSyntaxVersion,
            dependencies: { '@e5x/runtime': lockSyntaxRuntimeDep }
          },
          'packages/babel-plugin': {
            name: '@e5x/babel-plugin',
            version: lockBabelVersion,
            peerDependencies: { '@e5x/runtime': lockBabelRuntimePeer }
          }
        }
      },
      null,
      2
    )
  );
  return root;
}

test('parseReleaseTag accepts stable and prerelease semver tags and rejects invalid tags', () => {
  assert.deepEqual(parseReleaseTag('v0.6.0'), {
    tag: 'v0.6.0',
    version: '0.6.0',
    prerelease: null,
    distTag: 'latest'
  });
  assert.deepEqual(parseReleaseTag('v1.2.3-rc.1'), {
    tag: 'v1.2.3-rc.1',
    version: '1.2.3-rc.1',
    prerelease: 'rc.1',
    distTag: 'rc'
  });
  assert.deepEqual(parseReleaseTag('v1.2.3-0'), {
    tag: 'v1.2.3-0',
    version: '1.2.3-0',
    prerelease: '0',
    distTag: 'next'
  });

  for (const bad of ['', '0.6.0', 'release-1', 'v0.6', 'v01.2.3', 'v1.2.3+build.1']) {
    assert.throws(() => parseReleaseTag(bad), /Invalid release tag|non-empty/);
  }
});

test('validateRelease passes for aligned workspaces, tag, and lockfile', () => {
  const root = makeTempRepo();
  try {
    const res = validateRelease({ rootDir: root, tag: 'v0.6.0' });
    assert.equal(res.ok, true);
    assert.equal(res.version, '0.6.0');
    assert.equal(res.distTag, 'latest');
    assert.deepEqual(res.errors, []);

    const untagged = validateRelease({ rootDir: root });
    assert.equal(untagged.ok, true);
    assert.equal(untagged.version, '0.6.0');
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('validateRelease catches tag/version mismatch (the v0.6.0 vs 0.5.0 failure mode)', () => {
  const root = makeTempRepo({
    rootVersion: '0.5.0',
    runtimeVersion: '0.5.0',
    syntaxVersion: '0.5.0',
    babelVersion: '0.5.0',
    syntaxRuntimeDep: '^0.5.0',
    babelRuntimePeer: '^0.5.0'
  });
  try {
    const res = validateRelease({ rootDir: root, tag: 'v0.6.0' });
    assert.equal(res.ok, false);
    assert.ok(res.errors.some((e) => e.includes('Root package.json version')));
    assert.ok(res.errors.some((e) => e.includes('@e5x/runtime') && e.includes('0.5.0') && e.includes('0.6.0')));
    assert.ok(res.errors.some((e) => e.includes('@e5x/syntax dependencies["@e5x/runtime"]')));
    assert.ok(res.errors.some((e) => e.includes('@e5x/babel-plugin peerDependencies["@e5x/runtime"]')));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('validateRelease catches stale internal ranges and stale package-lock.json', () => {
  const root = makeTempRepo({
    rootVersion: '0.5.0',
    runtimeVersion: '0.6.0',
    syntaxVersion: '0.6.0',
    babelVersion: '0.6.0',
    syntaxRuntimeDep: '^0.5.0',
    babelRuntimePeer: '^0.6.0',
    lockRootVersion: '0.5.0',
    lockRuntimeVersion: '0.5.0'
  });
  try {
    const res = validateRelease({ rootDir: root, tag: 'v0.6.0' });
    assert.equal(res.ok, false);
    assert.ok(res.errors.some((e) => e.includes('Root package.json version')));
    assert.ok(res.errors.some((e) => e.includes('@e5x/syntax dependencies["@e5x/runtime"]')));
    assert.ok(res.errors.some((e) => e.includes('package-lock.json top-level version')));
    assert.ok(res.errors.some((e) => e.includes('package-lock.json entry "packages/runtime"')));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('normalizePackEntries handles both array and keyed-object npm pack JSON output', () => {
  const sample = { name: '@e5x/runtime', files: [] };
  assert.deepEqual(normalizePackEntries(JSON.stringify([sample])), [sample]);
  assert.deepEqual(normalizePackEntries(JSON.stringify({ '@e5x/runtime': sample })), [sample]);
  assert.deepEqual(normalizePackEntries(JSON.stringify(sample)), [sample]);
});

test('validateTarballEntry enforces required files and rejects test/dafny/oracle leaks', () => {
  const runtimeSpec = PACKAGE_SPECS.find((s) => s.name === '@e5x/runtime');
  const validEntry = {
    name: '@e5x/runtime',
    files: runtimeSpec.requiredFiles.map((p) => ({ path: p }))
  };
  assert.deepEqual(validateTarballEntry(validEntry, runtimeSpec), []);

  const badEntry = {
    name: '@e5x/runtime',
    files: [
      { path: 'package.json' },
      { path: 'test/leak.test.js' },
      { path: 'dafny/Core.dfy' },
      { path: 'oracle/e4x-core.js' }
    ]
  };
  const errors = validateTarballEntry(badEntry, runtimeSpec);
  assert.ok(errors.some((e) => e.includes('missing required file "README.md"')));
  assert.ok(errors.some((e) => e.includes('forbidden file "test/leak.test.js"')));
  assert.ok(errors.some((e) => e.includes('forbidden file "dafny/Core.dfy"')));
  assert.ok(errors.some((e) => e.includes('forbidden file "oracle/e4x-core.js"')));
});

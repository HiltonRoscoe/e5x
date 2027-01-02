import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';

import { bumpVersions, resolveTargetVersion } from './bump-version.mjs';
import {
  encodeNpmPurlName,
  normalizeSbomComponents,
  parseNpmPurlName,
  validateSbom
} from './generate-sbom.mjs';

function makeTempWorkspace(version = '0.5.0') {
  const root = mkdtempSync(path.join(os.tmpdir(), 'e5x-bump-test-'));
  for (const dir of ['packages/runtime', 'packages/syntax', 'packages/babel-plugin']) {
    mkdirSync(path.join(root, dir), { recursive: true });
  }
  writeFileSync(
    path.join(root, 'package.json'),
    JSON.stringify({ name: 'e5x', version, private: true }, null, 2) + '\n'
  );
  writeFileSync(
    path.join(root, 'packages/runtime/package.json'),
    JSON.stringify({ name: '@e5x/runtime', version }, null, 2) + '\n'
  );
  writeFileSync(
    path.join(root, 'packages/syntax/package.json'),
    JSON.stringify(
      {
        name: '@e5x/syntax',
        version,
        dependencies: { '@e5x/runtime': `^${version}`, acorn: '^8.19.2' }
      },
      null,
      2
    ) + '\n'
  );
  writeFileSync(
    path.join(root, 'packages/babel-plugin/package.json'),
    JSON.stringify(
      {
        name: '@e5x/babel-plugin',
        version,
        peerDependencies: { '@babel/core': '^7.23.0', '@e5x/runtime': `^${version}` }
      },
      null,
      2
    ) + '\n'
  );
  return root;
}

test('resolveTargetVersion computes patch, minor, major, and explicit versions', () => {
  assert.equal(resolveTargetVersion('0.5.0', 'patch').version, '0.5.1');
  assert.equal(resolveTargetVersion('0.5.0', 'minor').version, '0.6.0');
  assert.equal(resolveTargetVersion('0.5.0', 'major').version, '1.0.0');
  assert.equal(resolveTargetVersion('0.6.0-rc.1', 'patch').version, '0.6.0');
  assert.equal(resolveTargetVersion('0.6.0-rc.1', 'minor').version, '0.6.0');
  assert.equal(resolveTargetVersion('1.0.0-rc.1', 'major').version, '1.0.0');

  const explicit = resolveTargetVersion('0.5.0', 'v0.6.0-rc.1');
  assert.equal(explicit.version, '0.6.0-rc.1');
  assert.equal(explicit.tag, 'v0.6.0-rc.1');
  assert.equal(explicit.distTag, 'rc');

  assert.throws(() => resolveTargetVersion('0.5.0', ''), /required/);
  assert.throws(() => resolveTargetVersion('0.5.0', 'not-a-version'), /Invalid release tag/);
});

test('bumpVersions updates root, all workspace manifests, and internal @e5x/runtime ranges in lockstep', () => {
  const root = makeTempWorkspace('0.5.0');
  try {
    const dry = bumpVersions({ rootDir: root, spec: 'minor', dryRun: true, updateLockfile: false });
    assert.equal(dry.previousVersion, '0.5.0');
    assert.equal(dry.version, '0.6.0');
    assert.equal(dry.tag, 'v0.6.0');
    assert.equal(JSON.parse(readFileSync(path.join(root, 'package.json'), 'utf8')).version, '0.5.0');

    const res = bumpVersions({ rootDir: root, spec: 'minor', dryRun: false, updateLockfile: false });
    assert.equal(res.version, '0.6.0');
    assert.equal(res.distTag, 'latest');

    const rootPkg = JSON.parse(readFileSync(path.join(root, 'package.json'), 'utf8'));
    const runtimePkg = JSON.parse(readFileSync(path.join(root, 'packages/runtime/package.json'), 'utf8'));
    const syntaxPkg = JSON.parse(readFileSync(path.join(root, 'packages/syntax/package.json'), 'utf8'));
    const babelPkg = JSON.parse(readFileSync(path.join(root, 'packages/babel-plugin/package.json'), 'utf8'));

    assert.equal(rootPkg.version, '0.6.0');
    assert.equal(runtimePkg.version, '0.6.0');
    assert.equal(syntaxPkg.version, '0.6.0');
    assert.equal(syntaxPkg.dependencies['@e5x/runtime'], '^0.6.0');
    assert.equal(syntaxPkg.dependencies.acorn, '^8.19.2');
    assert.equal(babelPkg.version, '0.6.0');
    assert.equal(babelPkg.peerDependencies['@e5x/runtime'], '^0.6.0');

    assert.throws(
      () => bumpVersions({ rootDir: root, spec: '0.6.0', updateLockfile: false }),
      /already the current version/
    );
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test('encodeNpmPurlName and parseNpmPurlName round-trip scoped and unscoped npm names', () => {
  assert.equal(encodeNpmPurlName('@e5x/runtime'), '%40e5x/runtime');
  assert.equal(encodeNpmPurlName('@e5x/babel-plugin'), '%40e5x/babel-plugin');
  assert.equal(encodeNpmPurlName('acorn'), 'acorn');

  assert.equal(parseNpmPurlName('pkg:npm/%40e5x/runtime@0.6.2'), '@e5x/runtime');
  assert.equal(parseNpmPurlName('pkg:npm/%40e5x/babel-plugin@0.6.2?vcs_url=git#sub'), '@e5x/babel-plugin');
  assert.equal(parseNpmPurlName('pkg:npm/acorn@8.19.2'), 'acorn');
  assert.equal(parseNpmPurlName('pkg:pypi/requests@2.0.0'), null);
  assert.equal(parseNpmPurlName('pkg:npm/%ZZ/bad@1.0.0'), null);
});

test('normalizeSbomComponents restores scoped workspace names from npm 11 PURLs without masking unrelated mismatches', () => {
  const npm11Bom = {
    bomFormat: 'CycloneDX',
    specVersion: '1.5',
    metadata: {
      component: { name: 'e5x', version: '0.6.2', purl: 'pkg:npm/e5x@0.6.2' }
    },
    components: [
      { name: 'runtime', version: '0.6.2', purl: 'pkg:npm/%40e5x/runtime@0.6.2' },
      { name: 'syntax', version: '0.6.2', purl: 'pkg:npm/%40e5x/syntax@0.6.2' },
      { name: 'babel-plugin', version: '0.6.2', purl: 'pkg:npm/%40e5x/babel-plugin@0.6.2' },
      { name: 'acorn', version: '8.19.2', purl: 'pkg:npm/acorn@8.19.2' },
      // Unrelated name must NOT be silently overwritten to match purl
      { name: 'unrelated', version: '1.0.0', purl: 'pkg:npm/%40scope/different@1.0.0' }
    ]
  };

  // validateSbom accepts npm 11 output directly before normalization
  assert.deepEqual(
    validateSbom(npm11Bom, { expectedVersion: '0.6.2', expectedRuntimeDeps: ['@e5x/runtime', 'acorn'] }),
    []
  );

  // normalizeSbomComponents fixes the emitted component names in place
  normalizeSbomComponents(npm11Bom);
  assert.equal(npm11Bom.components[0].name, '@e5x/runtime');
  assert.equal(npm11Bom.components[1].name, '@e5x/syntax');
  assert.equal(npm11Bom.components[2].name, '@e5x/babel-plugin');
  assert.equal(npm11Bom.components[3].name, 'acorn');
  assert.equal(npm11Bom.components[4].name, 'unrelated');
});

test('validateSbom accepts valid CycloneDX 1.5 BOM and rejects wrong specVersion, missing PURLs, or missing runtime deps', () => {
  const validBom = {
    bomFormat: 'CycloneDX',
    specVersion: '1.5',
    metadata: {
      component: {
        name: 'e5x',
        version: '0.6.0',
        purl: 'pkg:npm/e5x@0.6.0'
      }
    },
    components: [
      { name: '@e5x/runtime', version: '0.6.0', purl: 'pkg:npm/%40e5x/runtime@0.6.0' },
      { name: '@e5x/syntax', version: '0.6.0', purl: 'pkg:npm/%40e5x/syntax@0.6.0' },
      { name: '@e5x/babel-plugin', version: '0.6.0', purl: 'pkg:npm/%40e5x/babel-plugin@0.6.0' },
      { name: 'acorn', version: '8.19.2', purl: 'pkg:npm/acorn@8.19.2' }
    ]
  };
  assert.deepEqual(
    validateSbom(validBom, { expectedVersion: '0.6.0', expectedRuntimeDeps: ['acorn'] }),
    []
  );

  // Also supports CycloneDX group + name representation for scoped packages
  const groupedBom = {
    ...validBom,
    components: [
      { group: '@e5x', name: 'runtime', version: '0.6.0', purl: 'pkg:npm/%40e5x/runtime@0.6.0' },
      { group: '@e5x', name: 'syntax', version: '0.6.0', purl: 'pkg:npm/%40e5x/syntax@0.6.0' },
      { group: '@e5x', name: 'babel-plugin', version: '0.6.0', purl: 'pkg:npm/%40e5x/babel-plugin@0.6.0' },
      { name: 'acorn', version: '8.19.2', purl: 'pkg:npm/acorn@8.19.2' }
    ]
  };
  assert.deepEqual(
    validateSbom(groupedBom, { expectedVersion: '0.6.0', expectedRuntimeDeps: ['acorn'] }),
    []
  );

  const wrongSpecErrors = validateSbom(
    { ...validBom, specVersion: '1.6' },
    { expectedVersion: '0.6.0', expectedRuntimeDeps: ['acorn'] }
  );
  assert.ok(wrongSpecErrors.some((e) => e.includes('Expected CycloneDX specVersion "1.5", got "1.6"')));

  const brokenBom = {
    bomFormat: 'CycloneDX',
    specVersion: '1.5',
    metadata: { component: { name: 'e5x', version: '0.5.0', purl: 'pkg:npm/e5x@0.5.0' } },
    components: [
      { name: '@e5x/runtime', version: '0.0.0-development', purl: 'pkg:npm/%40e5x/runtime@0.0.0-development' }
    ]
  };
  const errors = validateSbom(brokenBom, {
    expectedVersion: '0.6.0',
    expectedRuntimeDeps: ['acorn']
  });
  assert.ok(errors.some((e) => e.includes('root component version')));
  assert.ok(errors.some((e) => e.includes('invalid version "0.0.0-development"')));
  assert.ok(errors.some((e) => e.includes('missing workspace package "@e5x/syntax"')));
  assert.ok(errors.some((e) => e.includes('missing direct workspace runtime dependency "acorn"')));
});

/**
 * Generate and validate a CycloneDX 1.5 SBOM for the E5X monorepo using npm's
 * built-in `npm sbom` command (no third-party SBOM generator required).
 *
 * Uses `--package-lock-only --sbom-format cyclonedx` without `--omit dev`
 * because npm's arborist workspace `--omit dev` currently omits shared hoisted
 * production dependencies (`acorn`, `@babel/parser`, `@babel/helper-module-imports`)
 * that are also referenced by root devDependencies.
 *
 * Usage:
 *   node ./scripts/generate-sbom.mjs [--output path/to/e5x.cdx.json]
 */

import { spawnSync } from 'node:child_process';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { PUBLISH_WORKSPACES, repoRoot } from './release-preflight.mjs';

function readJson(filePath) {
  return JSON.parse(readFileSync(filePath, 'utf8'));
}

/**
 * Collect every direct production dependency name declared across publishable workspaces.
 */
export function collectExpectedRuntimeDeps(rootDir = repoRoot) {
  const deps = new Set();
  for (const ws of PUBLISH_WORKSPACES) {
    const pkg = readJson(path.join(rootDir, ws.dir, 'package.json'));
    for (const depName of Object.keys(pkg.dependencies ?? {})) {
      deps.add(depName);
    }
  }
  return [...deps].sort();
}

export const EXPECTED_CYCLONEDX_SPEC_VERSION = '1.5';

/**
 * Encode an npm package name for a PURL (`pkg:npm/<namespace>/<name>@<version>`),
 * encoding each segment without escaping the scope separator `/`.
 */
export function encodeNpmPurlName(pkgName) {
  return pkgName.split('/').map(encodeURIComponent).join('/');
}

/**
 * Decode the npm package name (including any `@scope/`) from an npm PURL
 * such as `pkg:npm/%40e5x/runtime@0.6.2`. Returns `null` if not an npm PURL.
 */
export function parseNpmPurlName(purl) {
  if (typeof purl !== 'string' || !purl.startsWith('pkg:npm/')) return null;
  const withoutSubpath = purl.slice('pkg:npm/'.length).split('#')[0].split('?')[0];
  const atIdx = withoutSubpath.lastIndexOf('@');
  const rawName = atIdx >= 0 ? withoutSubpath.slice(0, atIdx) : withoutSubpath;
  if (!rawName) return null;
  try {
    return rawName.split('/').map(decodeURIComponent).join('/');
  } catch {
    return null;
  }
}

function canonicalComponentName(comp) {
  const declaredName = comp.group ? `${comp.group}/${comp.name}` : comp.name;
  if (!comp.group && typeof comp.name === 'string' && !comp.name.startsWith('@')) {
    const purlName = parseNpmPurlName(comp.purl);
    if (purlName && purlName.startsWith('@')) {
      const slash = purlName.indexOf('/');
      if (slash > 0 && purlName.slice(slash + 1) === comp.name) {
        return purlName;
      }
    }
  }
  return declaredName;
}

/**
 * Normalize CycloneDX workspace component names across npm versions.
 *
 * npm 11 emits workspace components with the directory basename in `name`
 * (e.g. `runtime`) and no `group`, while `purl` contains the full scoped name
 * (`pkg:npm/%40e5x/runtime@0.6.2`). Restore the scoped `name` from `purl` so
 * emitted SBOMs always carry full `@scope/name` identifiers.
 */
export function normalizeSbomComponents(bom) {
  if (!bom || !Array.isArray(bom.components)) return bom;
  for (const comp of bom.components) {
    if (!comp || typeof comp !== 'object' || comp.group) continue;
    const canonical = canonicalComponentName(comp);
    if (canonical && canonical !== comp.name) {
      comp.name = canonical;
    }
  }
  return bom;
}

/**
 * Validate a parsed CycloneDX SBOM object against expected metadata, workspace
 * PURLs, and direct runtime dependencies.
 */
export function validateSbom(bom, { expectedVersion, expectedRuntimeDeps = [] } = {}) {
  const errors = [];
  if (!bom || typeof bom !== 'object') {
    return ['SBOM is not a JSON object.'];
  }
  if (bom.bomFormat !== 'CycloneDX') {
    errors.push(`Expected bomFormat "CycloneDX", got "${bom.bomFormat ?? '<missing>'}".`);
  }
  if (bom.specVersion !== EXPECTED_CYCLONEDX_SPEC_VERSION) {
    errors.push(
      `Expected CycloneDX specVersion "${EXPECTED_CYCLONEDX_SPEC_VERSION}", got "${bom.specVersion ?? '<missing>'}".`
    );
  }

  const rootComp = bom.metadata?.component;
  if (!rootComp) {
    errors.push('SBOM is missing metadata.component.');
  } else {
    if (rootComp.name !== 'e5x') {
      errors.push(`SBOM root component name is "${rootComp.name}", expected "e5x".`);
    }
    if (expectedVersion && rootComp.version !== expectedVersion) {
      errors.push(`SBOM root component version is "${rootComp.version}", expected "${expectedVersion}".`);
    }
    if (expectedVersion && rootComp.purl !== `pkg:npm/e5x@${expectedVersion}`) {
      errors.push(`SBOM root component purl is "${rootComp.purl}", expected "pkg:npm/e5x@${expectedVersion}".`);
    }
  }

  const components = Array.isArray(bom.components) ? bom.components : [];
  if (components.length === 0) {
    errors.push('SBOM contains no components.');
  }

  // Note: CycloneDX components across npm 11/12 may represent scoped packages via
  // `group` + `name`, full scoped `name`, or directory basename `name` with scoped `purl`.
  const byFullName = new Map();
  for (const comp of components) {
    const fullName = canonicalComponentName(comp);
    if (!byFullName.has(fullName)) byFullName.set(fullName, []);
    byFullName.get(fullName).push(comp);

    if (!comp.version || comp.version === '0.0.0-development') {
      errors.push(`SBOM component "${fullName}" has invalid version "${comp.version ?? '<missing>'}".`);
    }
    if (!comp.purl || !comp.purl.startsWith('pkg:npm/')) {
      errors.push(`SBOM component "${fullName}" is missing a valid npm purl.`);
    }
  }

  for (const ws of PUBLISH_WORKSPACES) {
    const matches = byFullName.get(ws.name) ?? [];
    if (matches.length === 0) {
      errors.push(`SBOM is missing workspace package "${ws.name}".`);
      continue;
    }
    if (expectedVersion) {
      const encodedName = encodeNpmPurlName(ws.name);
      const expectedPurl = `pkg:npm/${encodedName}@${expectedVersion}`;
      const exact = matches.find((c) => c.version === expectedVersion && c.purl === expectedPurl);
      if (!exact) {
        errors.push(
          `SBOM workspace "${ws.name}" does not have expected version "${expectedVersion}" and purl "${expectedPurl}".`
        );
      }
    }
  }

  for (const depName of expectedRuntimeDeps) {
    if (!byFullName.has(depName)) {
      errors.push(`SBOM is missing direct workspace runtime dependency "${depName}".`);
    }
  }

  return errors;
}

export function generateSbom({ rootDir = repoRoot, outputPath = null } = {}) {
  const rootPkg = readJson(path.join(rootDir, 'package.json'));
  const expectedVersion = rootPkg.version;
  if (!expectedVersion) {
    throw new Error('Root package.json is missing a "version" field (required by npm sbom).');
  }

  const npmCmd = process.platform === 'win32' ? 'npm.cmd' : 'npm';
  const res = spawnSync(
    npmCmd,
    ['sbom', '--package-lock-only', '--sbom-format', 'cyclonedx'],
    {
      cwd: rootDir,
      encoding: 'utf8',
      maxBuffer: 32 * 1024 * 1024,
      stdio: ['ignore', 'pipe', 'pipe']
    }
  );
  if (res.error) {
    throw new Error(`Failed to run npm sbom: ${res.error.message}`);
  }
  if (res.status !== 0) {
    const details = [res.stdout, res.stderr].filter(Boolean).join('\n').trim();
    throw new Error(`npm sbom exited with ${res.status}:\n${details}`);
  }

  const bom = normalizeSbomComponents(JSON.parse(res.stdout));
  const expectedRuntimeDeps = collectExpectedRuntimeDeps(rootDir);
  const errors = validateSbom(bom, { expectedVersion, expectedRuntimeDeps });
  if (errors.length > 0) {
    throw new Error(`SBOM validation failed:\n${errors.join('\n')}`);
  }

  const resolvedOutput = outputPath
    ? path.resolve(rootDir, outputPath)
    : path.join(rootDir, `e5x-v${expectedVersion}.cdx.json`);
  mkdirSync(path.dirname(resolvedOutput), { recursive: true });
  writeFileSync(resolvedOutput, JSON.stringify(bom, null, 2) + '\n', 'utf8');

  return {
    outputPath: resolvedOutput,
    version: expectedVersion,
    bomFormat: bom.bomFormat,
    specVersion: bom.specVersion,
    componentCount: bom.components.length
  };
}

function parseCliArgs(argv) {
  let outputPath = null;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if ((arg === '--output' || arg === '-o') && i + 1 < argv.length) {
      outputPath = argv[++i];
    } else if (arg.startsWith('--output=')) {
      outputPath = arg.slice('--output='.length);
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }
  return { outputPath };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const { outputPath } = parseCliArgs(process.argv.slice(2));
    const result = generateSbom({ rootDir: repoRoot, outputPath });
    process.stdout.write(
      `Generated ${result.bomFormat} ${result.specVersion} SBOM for e5x@${result.version} (${result.componentCount} components) -> ${result.outputPath}\n`
    );
  } catch (err) {
    process.stderr.write(`::error::${err.message}\n`);
    process.exit(1);
  }
}

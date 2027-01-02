/**
 * Release preflight validation for workspace packages and git tags.
 *
 * Checks:
 *   1. Release tag (when provided via --tag or RELEASE_TAG) matches strict
 *      semver `vX.Y.Z` or `vX.Y.Z-prerelease`.
 *   2. All publishable workspaces (@e5x/runtime, @e5x/syntax, @e5x/babel-plugin)
 *      share the exact release version.
 *   3. Internal @e5x/runtime ranges in @e5x/syntax (dependencies) and
 *      @e5x/babel-plugin (peerDependencies) match `^<version>`.
 *   4. package-lock.json workspace entries match the manifest versions and ranges.
 *
 * Usage:
 *   node ./scripts/release-preflight.mjs [--tag v0.6.0] [--github-output <path>]
 */

import { appendFileSync, existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

export const PUBLISH_WORKSPACES = [
  { dir: 'packages/runtime', name: '@e5x/runtime' },
  { dir: 'packages/syntax', name: '@e5x/syntax' },
  { dir: 'packages/babel-plugin', name: '@e5x/babel-plugin' }
];

// SemVer 2.0.0 core + optional prerelease (no build metadata in npm versions).
export const SEMVER_TAG_RE =
  /^v((?:0|[1-9]\d*)\.(?:0|[1-9]\d*)\.(?:0|[1-9]\d*)(?:-((?:0|[1-9]\d*|\d*[A-Za-z-][0-9A-Za-z-]*)(?:\.(?:0|[1-9]\d*|\d*[A-Za-z-][0-9A-Za-z-]*))*))?)$/;

/**
 * Parse and validate a git release tag (e.g. `v0.6.0` or `v0.6.0-rc.1`).
 * Returns `{ tag, version, prerelease, distTag }`.
 */
export function parseReleaseTag(tag) {
  if (typeof tag !== 'string' || tag.trim() === '') {
    throw new Error('Release tag must be a non-empty string.');
  }
  const match = SEMVER_TAG_RE.exec(tag.trim());
  if (!match) {
    throw new Error(
      `Invalid release tag "${tag}". Expected semver format "vX.Y.Z" or "vX.Y.Z-prerelease" (e.g. v0.6.0, v0.6.0-rc.1).`
    );
  }
  const version = match[1];
  const prerelease = match[2] ?? null;
  let distTag = 'latest';
  if (prerelease) {
    const firstId = prerelease.split('.')[0];
    distTag = /^\d+$/.test(firstId) ? 'next' : firstId;
  }
  return { tag: tag.trim(), version, prerelease, distTag };
}

function readJson(filePath) {
  return JSON.parse(readFileSync(filePath, 'utf8'));
}

/**
 * Validate workspace package versions, internal @e5x/runtime ranges,
 * optional git tag alignment, and package-lock.json consistency.
 */
export function validateRelease({ rootDir = repoRoot, tag = null } = {}) {
  const errors = [];
  const manifests = new Map();

  for (const ws of PUBLISH_WORKSPACES) {
    const pkgPath = path.join(rootDir, ws.dir, 'package.json');
    if (!existsSync(pkgPath)) {
      errors.push(`Missing workspace manifest: ${ws.dir}/package.json`);
      continue;
    }
    try {
      const pkg = readJson(pkgPath);
      manifests.set(ws.dir, pkg);
      if (pkg.name !== ws.name) {
        errors.push(`${ws.dir}/package.json has name "${pkg.name}", expected "${ws.name}".`);
      }
    } catch (err) {
      errors.push(`Failed to parse ${ws.dir}/package.json: ${err.message}`);
    }
  }

  let expectedVersion = null;
  let distTag = 'latest';

  if (tag !== null) {
    try {
      const parsed = parseReleaseTag(tag);
      expectedVersion = parsed.version;
      distTag = parsed.distTag;
    } catch (err) {
      errors.push(err.message);
    }
  } else {
    const runtimePkg = manifests.get('packages/runtime');
    if (runtimePkg && typeof runtimePkg.version === 'string') {
      try {
        const parsed = parseReleaseTag(`v${runtimePkg.version}`);
        expectedVersion = parsed.version;
        distTag = parsed.distTag;
      } catch (err) {
        errors.push(`packages/runtime/package.json has invalid version "${runtimePkg.version}": ${err.message}`);
      }
    } else {
      errors.push('packages/runtime/package.json is missing a valid "version" field.');
    }
  }

  if (expectedVersion !== null) {
    const expectedRange = `^${expectedVersion}`;

    const rootPkgPath = path.join(rootDir, 'package.json');
    if (existsSync(rootPkgPath)) {
      try {
        const rootPkg = readJson(rootPkgPath);
        if (rootPkg.version !== expectedVersion) {
          errors.push(
            `Root package.json version is "${rootPkg.version ?? '<missing>'}", expected "${expectedVersion}" (required for accurate npm sbom PURLs).`
          );
        }
      } catch (err) {
        errors.push(`Failed to parse package.json: ${err.message}`);
      }
    }

    for (const ws of PUBLISH_WORKSPACES) {
      const pkg = manifests.get(ws.dir);
      if (!pkg) continue;
      if (pkg.version !== expectedVersion) {
        const source = tag ? `release tag ${tag}` : '@e5x/runtime';
        errors.push(
          `${ws.name} (${ws.dir}/package.json) version is "${pkg.version}", expected "${expectedVersion}" to match ${source}.`
        );
      }
    }

    const syntaxPkg = manifests.get('packages/syntax');
    if (syntaxPkg) {
      const actualDep = syntaxPkg.dependencies?.['@e5x/runtime'];
      if (actualDep !== expectedRange) {
        errors.push(
          `@e5x/syntax dependencies["@e5x/runtime"] is "${actualDep ?? '<missing>'}", expected "${expectedRange}".`
        );
      }
    }

    const babelPkg = manifests.get('packages/babel-plugin');
    if (babelPkg) {
      const actualPeer = babelPkg.peerDependencies?.['@e5x/runtime'];
      if (actualPeer !== expectedRange) {
        errors.push(
          `@e5x/babel-plugin peerDependencies["@e5x/runtime"] is "${actualPeer ?? '<missing>'}", expected "${expectedRange}".`
        );
      }
    }

    const lockPath = path.join(rootDir, 'package-lock.json');
    if (existsSync(lockPath)) {
      try {
        const lock = readJson(lockPath);
        const lockPkgs = lock.packages ?? {};
        if (lock.version !== undefined && lock.version !== expectedVersion) {
          errors.push(
            `package-lock.json top-level version is "${lock.version}", expected "${expectedVersion}". Run "npm install --package-lock-only".`
          );
        }
        if (lockPkgs[''] && lockPkgs[''].version !== expectedVersion) {
          errors.push(
            `package-lock.json root entry "" has version "${lockPkgs[''].version ?? '<missing>'}", expected "${expectedVersion}". Run "npm install --package-lock-only".`
          );
        }
        for (const ws of PUBLISH_WORKSPACES) {
          const entry = lockPkgs[ws.dir];
          if (!entry) {
            errors.push(`package-lock.json is missing workspace entry "${ws.dir}".`);
            continue;
          }
          if (entry.version !== expectedVersion) {
            errors.push(
              `package-lock.json entry "${ws.dir}" has version "${entry.version}", expected "${expectedVersion}". Run "npm install --package-lock-only".`
            );
          }
        }
        const lockSyntaxDep = lockPkgs['packages/syntax']?.dependencies?.['@e5x/runtime'];
        if (lockPkgs['packages/syntax'] && lockSyntaxDep !== expectedRange) {
          errors.push(
            `package-lock.json entry "packages/syntax" dependencies["@e5x/runtime"] is "${lockSyntaxDep ?? '<missing>'}", expected "${expectedRange}".`
          );
        }
        const lockBabelPeer = lockPkgs['packages/babel-plugin']?.peerDependencies?.['@e5x/runtime'];
        if (lockPkgs['packages/babel-plugin'] && lockBabelPeer !== expectedRange) {
          errors.push(
            `package-lock.json entry "packages/babel-plugin" peerDependencies["@e5x/runtime"] is "${lockBabelPeer ?? '<missing>'}", expected "${expectedRange}".`
          );
        }
      } catch (err) {
        errors.push(`Failed to parse package-lock.json: ${err.message}`);
      }
    }
  }

  return {
    ok: errors.length === 0,
    errors,
    version: expectedVersion,
    distTag,
    packages: PUBLISH_WORKSPACES.map((ws) => ({
      name: ws.name,
      dir: ws.dir,
      version: manifests.get(ws.dir)?.version ?? null
    }))
  };
}

function parseCliArgs(argv) {
  let tag = process.env.RELEASE_TAG?.trim() || null;
  let githubOutput = process.env.GITHUB_OUTPUT?.trim() || null;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--tag' && i + 1 < argv.length) {
      tag = argv[++i];
    } else if (arg.startsWith('--tag=')) {
      tag = arg.slice('--tag='.length);
    } else if (arg === '--github-output' && i + 1 < argv.length) {
      githubOutput = argv[++i];
    } else if (arg.startsWith('--github-output=')) {
      githubOutput = arg.slice('--github-output='.length);
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }
  return { tag, githubOutput };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { tag, githubOutput } = parseCliArgs(process.argv.slice(2));
  const result = validateRelease({ rootDir: repoRoot, tag });

  if (!result.ok) {
    for (const err of result.errors) {
      process.stderr.write(`::error::${err}\n`);
    }
    process.stderr.write(`release:preflight failed with ${result.errors.length} error(s).\n`);
    process.exit(1);
  }

  if (githubOutput) {
    appendFileSync(githubOutput, `version=${result.version}\ndist_tag=${result.distTag}\n`, 'utf8');
  }

  const tagInfo = tag ? ` for tag ${tag}` : '';
  process.stdout.write(
    `release:preflight passed${tagInfo}: version=${result.version}, dist_tag=${result.distTag} (${result.packages.map((p) => `${p.name}@${p.version}`).join(', ')}).\n`
  );
}

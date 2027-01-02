/**
 * Bump all lockstep workspace package versions, root package.json version,
 * internal @e5x/runtime dependency/peerDependency ranges, and package-lock.json.
 *
 * Usage:
 *   node ./scripts/bump-version.mjs <patch|minor|major|X.Y.Z|vX.Y.Z> [--dry-run] [--no-lockfile] [--github-output <path>]
 */

import { spawnSync } from 'node:child_process';
import { appendFileSync, existsSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  PUBLISH_WORKSPACES,
  parseReleaseTag,
  repoRoot,
  validateRelease
} from './release-preflight.mjs';

const CORE_RE = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-(.+))?$/;

/**
 * Compute the next SemVer version from `currentVersion` and a bump spec
 * (`patch`, `minor`, `major`, or an explicit SemVer string with optional `v`).
 */
export function resolveTargetVersion(currentVersion, spec) {
  if (typeof spec !== 'string' || spec.trim() === '') {
    throw new Error('Version bump target is required (patch, minor, major, or explicit X.Y.Z).');
  }
  const trimmed = spec.trim();

  if (trimmed === 'patch' || trimmed === 'minor' || trimmed === 'major') {
    const match = CORE_RE.exec(String(currentVersion ?? '').trim());
    if (!match) {
      throw new Error(`Current version "${currentVersion}" is not valid SemVer.`);
    }
    let major = Number(match[1]);
    let minor = Number(match[2]);
    let patch = Number(match[3]);
    const prerelease = match[4] ?? null;

    if (trimmed === 'major') {
      if (!(prerelease && minor === 0 && patch === 0)) {
        major += 1;
        minor = 0;
        patch = 0;
      }
    } else if (trimmed === 'minor') {
      if (!(prerelease && patch === 0)) {
        minor += 1;
        patch = 0;
      }
    } else {
      if (!prerelease) {
        patch += 1;
      }
    }
    const next = `${major}.${minor}.${patch}`;
    return parseReleaseTag(`v${next}`);
  }

  const tagInput = trimmed.startsWith('v') ? trimmed : `v${trimmed}`;
  return parseReleaseTag(tagInput);
}

function readJson(filePath) {
  return JSON.parse(readFileSync(filePath, 'utf8'));
}

function writeJson(filePath, obj) {
  writeFileSync(filePath, JSON.stringify(obj, null, 2) + '\n', 'utf8');
}

/**
 * Insert/update `"version"` right after `"name"` when preserving root package.json key order.
 */
function withUpdatedVersion(pkg, nextVersion) {
  if (Object.hasOwn(pkg, 'version')) {
    return { ...pkg, version: nextVersion };
  }
  const out = {};
  let inserted = false;
  for (const [k, v] of Object.entries(pkg)) {
    out[k] = v;
    if (k === 'name') {
      out.version = nextVersion;
      inserted = true;
    }
  }
  if (!inserted) out.version = nextVersion;
  return out;
}

/**
 * Apply a lockstep version bump to root + all publishable workspace manifests
 * and optionally refresh package-lock.json via `npm install --package-lock-only`.
 */
export function bumpVersions({
  rootDir = repoRoot,
  spec,
  dryRun = false,
  updateLockfile = true
} = {}) {
  const runtimePath = path.join(rootDir, 'packages/runtime/package.json');
  const runtimePkg = readJson(runtimePath);
  const previousVersion = runtimePkg.version;
  const target = resolveTargetVersion(previousVersion, spec);
  const nextVersion = target.version;
  const nextRange = `^${nextVersion}`;

  if (nextVersion === previousVersion) {
    throw new Error(`Target version "${nextVersion}" is already the current version.`);
  }

  const updatedFiles = [];

  // 1. Root package.json
  const rootPkgPath = path.join(rootDir, 'package.json');
  if (existsSync(rootPkgPath)) {
    const rootPkg = withUpdatedVersion(readJson(rootPkgPath), nextVersion);
    if (!dryRun) writeJson(rootPkgPath, rootPkg);
    updatedFiles.push('package.json');
  }

  // 2. Workspace package.json manifests + internal @e5x/runtime ranges
  for (const ws of PUBLISH_WORKSPACES) {
    const pkgPath = path.join(rootDir, ws.dir, 'package.json');
    const pkg = withUpdatedVersion(readJson(pkgPath), nextVersion);
    if (pkg.dependencies && Object.hasOwn(pkg.dependencies, '@e5x/runtime')) {
      pkg.dependencies = { ...pkg.dependencies, '@e5x/runtime': nextRange };
    }
    if (pkg.peerDependencies && Object.hasOwn(pkg.peerDependencies, '@e5x/runtime')) {
      pkg.peerDependencies = { ...pkg.peerDependencies, '@e5x/runtime': nextRange };
    }
    if (!dryRun) writeJson(pkgPath, pkg);
    updatedFiles.push(`${ws.dir}/package.json`);
  }

  // 3. Refresh package-lock.json
  const lockPath = path.join(rootDir, 'package-lock.json');
  if (updateLockfile && existsSync(lockPath)) {
    if (!dryRun) {
      const npmCmd = process.platform === 'win32' ? 'npm.cmd' : 'npm';
      const res = spawnSync(
        npmCmd,
        ['install', '--package-lock-only', '--ignore-scripts', '--no-audit', '--no-fund'],
        {
          cwd: rootDir,
          encoding: 'utf8',
          maxBuffer: 16 * 1024 * 1024,
          stdio: ['ignore', 'pipe', 'pipe']
        }
      );
      if (res.error) {
        throw new Error(`Failed to run npm install --package-lock-only: ${res.error.message}`);
      }
      if (res.status !== 0) {
        const details = [res.stdout, res.stderr].filter(Boolean).join('\n').trim();
        throw new Error(`npm install --package-lock-only exited with ${res.status}:\n${details}`);
      }
    }
    updatedFiles.push('package-lock.json');
  }

  if (!dryRun) {
    const check = validateRelease({ rootDir, tag: target.tag });
    if (!check.ok) {
      throw new Error(`Post-bump validation failed:\n${check.errors.join('\n')}`);
    }
  }

  return {
    previousVersion,
    version: nextVersion,
    tag: target.tag,
    distTag: target.distTag,
    dryRun,
    updatedFiles
  };
}

function parseCliArgs(argv) {
  let spec = null;
  let dryRun = false;
  let updateLockfile = true;
  let githubOutput = process.env.GITHUB_OUTPUT?.trim() || null;

  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--dry-run') {
      dryRun = true;
    } else if (arg === '--no-lockfile') {
      updateLockfile = false;
    } else if (arg === '--github-output' && i + 1 < argv.length) {
      githubOutput = argv[++i];
    } else if (arg.startsWith('--github-output=')) {
      githubOutput = arg.slice('--github-output='.length);
    } else if (arg.startsWith('-')) {
      throw new Error(`Unknown option: ${arg}`);
    } else if (spec === null) {
      spec = arg;
    } else {
      throw new Error(`Unexpected extra argument: ${arg}`);
    }
  }

  return { spec, dryRun, updateLockfile, githubOutput };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const { spec, dryRun, updateLockfile, githubOutput } = parseCliArgs(process.argv.slice(2));
    const result = bumpVersions({ rootDir: repoRoot, spec, dryRun, updateLockfile });

    if (githubOutput) {
      appendFileSync(
        githubOutput,
        `previous_version=${result.previousVersion}\nversion=${result.version}\ntag=${result.tag}\ndist_tag=${result.distTag}\n`,
        'utf8'
      );
    }

    const prefix = dryRun ? '[dry-run] ' : '';
    process.stdout.write(
      `${prefix}Bumped E5X release ${result.previousVersion} -> ${result.version} (${result.tag}, dist-tag: ${result.distTag})\n` +
      `${prefix}Updated: ${result.updatedFiles.join(', ')}\n`
    );
  } catch (err) {
    process.stderr.write(`::error::${err.message}\n`);
    process.exit(1);
  }
}

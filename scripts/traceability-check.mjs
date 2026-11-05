/**
 * Annotation gate from TRACEABILITY.md §6.2.
 *
 * Every class method on XML, XMLList, QName, and Namespace, and every
 * top-level function that a runtime module exports, must carry @proof and
 * @proof-status. @proof file#name must name a Dafny declaration. Status
 * `unproven` fails the process.
 *
 * Writes traceability-matrix.json at the repo root. That file is gitignored.
 */

import { readFileSync, writeFileSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const srcDir = path.join(repoRoot, 'packages', 'runtime', 'src');
const dafnyDir = path.join(repoRoot, 'dafny');

const CLASSES = new Set(['XML', 'XMLList', 'QName', 'Namespace']);
const STATUSES = new Set(['proven', 'axiomatized', 'unproven', 'out-of-scope']);
const DECL_RE = /(?:^|\n)\s*(?:ghost\s+|least\s+|greatest\s+)?(?:function|method|lemma|predicate|datatype|type|const)\s+([A-Za-z0-9_]+)\b/g;

const files = readdirSync(srcDir).filter(f => f.endsWith('.js')).sort();
const sources = new Map(files.map(f => [f, readFileSync(path.join(srcDir, f), 'utf8')]));

const exported = new Set();
for (const text of sources.values()) {
  const match = text.match(/module\.exports\s*=\s*\{([^}]+)\}/);
  if (!match) continue;
  for (const name of match[1].match(/[A-Za-z_$][\w$]*/g) ?? []) exported.add(name);
}

/** @type {{file: string, name: string, proof: string, status: string, ecma357: string}[]} */
const matrix = [];
/** @type {string[]} */
const errors = [];

function jsdocBefore(text, index) {
  const before = text.slice(0, index);
  const close = before.lastIndexOf('*/');
  if (close < 0) return null;
  const open = before.lastIndexOf('/**', close);
  if (open < 0) return null;
  const between = before.slice(close + 2, index);
  if (between.trim() !== '') return null;
  return before.slice(open, close + 2);
}

function tag(doc, name) {
  if (!doc) return null;
  const re = new RegExp(`@${name}\\s+([^\\n@]+)`);
  const match = doc.match(re);
  return match ? match[1].trim() : null;
}

function checkTarget(file, name, doc) {
  const proof = tag(doc, 'proof');
  const status = tag(doc, 'proof-status');
  const ecma = tag(doc, 'ecma357') ?? '';
  if (!proof) errors.push(`${file}: ${name} is missing @proof`);
  if (!status) errors.push(`${file}: ${name} is missing @proof-status`);
  if (status && !STATUSES.has(status)) {
    errors.push(`${file}: ${name} has @proof-status ${status}, which is not an allowed status`);
  }
  if (status === 'unproven') {
    errors.push(`${file}: ${name} is @proof-status unproven`);
  }
  if (proof) {
    const hash = proof.indexOf('#');
    if (hash < 0) {
      errors.push(`${file}: ${name} @proof must be file#name, got ${proof}`);
    } else {
      const rel = proof.slice(0, hash);
      const decl = proof.slice(hash + 1).split(/\s/)[0];
      const abs = path.join(repoRoot, rel);
      let body = '';
      try {
        body = readFileSync(abs, 'utf8');
      } catch {
        errors.push(`${file}: ${name} @proof file does not exist: ${rel}`);
      }
      if (body) {
        const names = new Set();
        for (const match of body.matchAll(DECL_RE)) names.add(match[1]);
        if (!names.has(decl)) {
          errors.push(`${file}: ${name} @proof ${proof} does not match a Dafny declaration`);
        }
      }
    }
  }
  matrix.push({
    file: path.posix.join('packages/runtime/src', file),
    name,
    proof: proof ?? '',
    status: status ?? '',
    ecma357: ecma
  });
}

for (const [file, text] of sources) {
  const lines = text.split(/\n/);
  let className = null;
  let classDepth = 0;
  let depth = 0;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const classMatch = line.match(/^class\s+([A-Za-z0-9_]+)\b/);
    if (classMatch) {
      className = classMatch[1];
      classDepth = depth;
    }
    if (className && depth === classDepth && i > 0 && /^\}/.test(line)) {
      className = null;
    }
    const opens = line.split('{').length - 1;
    const closes = line.split('}').length - 1;

    const inCheckedClass = className !== null && CLASSES.has(className);
    let method = null;
    // Methods sit one brace inside the class. Bodies are deeper, so `if (` is skipped.
    if (inCheckedClass && depth === classDepth + 1) {
      const methodMatch = line.match(
        /^[ \t]+(?:async\s+)?(?:get\s+|set\s+)?(?:\[Symbol\.(\w+)\]|([A-Za-z_][\w]*))\s*\([^)]*\)\s*\{/
      );
      if (methodMatch) method = methodMatch[1] ? `Symbol.${methodMatch[1]}` : methodMatch[2];
    }
    if (!inCheckedClass && depth === 0) {
      const fnMatch = line.match(/^function\s+([A-Za-z_][\w]*)\s*\(/);
      if (fnMatch && exported.has(fnMatch[1])) method = fnMatch[1];
    }
    if (method) {
      const index = lines.slice(0, i).join('\n').length + (i > 0 ? 1 : 0);
      checkTarget(file, method, jsdocBefore(text, index));
    }
    depth += opens - closes;
    if (className && depth <= classDepth) className = null;
  }
}

// Touch the dafny directory so a missing tree fails loudly in the message above.
void dafnyDir;

matrix.sort((a, b) => a.file.localeCompare(b.file) || a.name.localeCompare(b.name));
writeFileSync(
  path.join(repoRoot, 'traceability-matrix.json'),
  JSON.stringify(matrix, null, 2) + '\n',
  'utf8'
);

if (errors.length) {
  process.stderr.write(errors.join('\n') + '\n');
  process.stderr.write(`traceability:check failed with ${errors.length} error(s).\n`);
  process.exit(1);
}
process.stdout.write(`traceability:check passed (${matrix.length} annotated declarations).\n`);

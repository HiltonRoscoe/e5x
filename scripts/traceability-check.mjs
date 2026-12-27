/**
 * Annotation gate from TRACEABILITY.md §6.2.
 *
 * Every class method on XML, XMLList, QName, and Namespace (including static,
 * getter/setter, computed Symbol, and multiline signatures), and every
 * top-level function exported by a runtime module, must carry @proof and
 * @proof-status. @proof file#name must name a Dafny declaration. Status
 * `unproven` fails the process, `axiomatized` requires @proof-gap, and any
 * declared @oracle-test path must exist on disk.
 *
 * Writes traceability-matrix.json at the repo root. That file is gitignored.
 * Prints a non-failing paired-testing report. A proven declaration is paired
 * when @oracle-test names an oracle/test file that loads the compiled oracle
 * and packages/runtime. Axiomatized and out-of-scope rows are counted.
 */

import { existsSync, readFileSync, writeFileSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import * as acorn from 'acorn';

export const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
export const CLASSES = new Set(['XML', 'XMLList', 'QName', 'Namespace']);
export const STATUSES = new Set(['proven', 'axiomatized', 'unproven', 'out-of-scope']);
export const DECL_RE = /(?:^|\n)\s*(?:ghost\s+|least\s+|greatest\s+)?(?:function|method|lemma|predicate|datatype|type|const)\s+(?:\{:[^}]+\}\s+)*([A-Za-z0-9_]+)\b/g;

export function parseJs(text, file) {
  const comments = [];
  const ast = acorn.parse(text, {
    ecmaVersion: 'latest',
    sourceType: 'script',
    onComment: comments,
    allowReturnOutsideFunction: true
  });
  return { ast, comments, file };
}

export function collectExportsFromAst(ast, out) {
  for (const stmt of ast.body) {
    if (stmt.type !== 'ExpressionStatement') continue;
    const expr = stmt.expression;
    if (expr.type !== 'AssignmentExpression' || expr.operator !== '=') continue;
    const left = expr.left;
    const right = expr.right;

    // module.exports = { a, b: fn } or module.exports = fn
    if (
      left.type === 'MemberExpression' &&
      !left.computed &&
      left.object.type === 'Identifier' && left.object.name === 'module' &&
      left.property.type === 'Identifier' && left.property.name === 'exports'
    ) {
      if (right.type === 'ObjectExpression') {
        for (const prop of right.properties) {
          if (prop.type !== 'Property') continue;
          if (!prop.computed && prop.key.type === 'Identifier') out.add(prop.key.name);
          if (prop.value.type === 'Identifier') out.add(prop.value.name);
        }
      } else if (right.type === 'Identifier') {
        out.add(right.name);
      }
      continue;
    }

    // exports.foo = fn  or  module.exports.foo = fn
    if (left.type === 'MemberExpression' && !left.computed && left.property.type === 'Identifier') {
      const isExportsObj =
        (left.object.type === 'Identifier' && left.object.name === 'exports') ||
        (left.object.type === 'MemberExpression' &&
          !left.object.computed &&
          left.object.object.type === 'Identifier' && left.object.object.name === 'module' &&
          left.object.property.type === 'Identifier' && left.object.property.name === 'exports');
      if (isExportsObj) {
        out.add(left.property.name);
        if (right.type === 'Identifier') out.add(right.name);
      }
    }
  }
}

export function jsdocBeforeNode(text, comments, nodeStart) {
  let candidate = null;
  for (const c of comments) {
    if (c.end > nodeStart) break;
    candidate = c;
  }
  if (!candidate || candidate.type !== 'Block' || !candidate.value.startsWith('*')) {
    return null;
  }
  if (text.slice(candidate.end, nodeStart).trim() !== '') return null;
  return text.slice(candidate.start, candidate.end);
}

export function extractTag(doc, name) {
  if (!doc) return null;
  const re = new RegExp(`@${name}(?:[ \\t]+([^\\n@]+))?`);
  const match = doc.match(re);
  if (!match || !match[1]) return null;
  return match[1].replace(/\*\/\s*$/, '').trim();
}

export function oracleTestPath(doc) {
  const raw = extractTag(doc, 'oracle-test');
  if (!raw) return '';
  return raw.split(/\s+/)[0];
}

function methodNameOf(methodNode) {
  if (methodNode.computed) {
    const key = methodNode.key;
    if (
      key.type === 'MemberExpression' &&
      !key.computed &&
      key.object.type === 'Identifier' && key.object.name === 'Symbol' &&
      key.property.type === 'Identifier'
    ) {
      return `Symbol.${key.property.name}`;
    }
    return null;
  }
  if (methodNode.key.type === 'Identifier') return methodNode.key.name;
  if (methodNode.key.type === 'Literal') return String(methodNode.key.value);
  return null;
}

export function extractTargetsFromAst(file, text, ast, comments, exported) {
  const targets = [];
  for (const stmt of ast.body) {
    if (stmt.type === 'ClassDeclaration' && stmt.id && CLASSES.has(stmt.id.name)) {
      for (const member of stmt.body.body) {
        if (member.type !== 'MethodDefinition') continue;
        const name = methodNameOf(member);
        if (!name) continue;
        targets.push({
          file,
          name,
          doc: jsdocBeforeNode(text, comments, member.start)
        });
      }
    } else if (stmt.type === 'FunctionDeclaration' && stmt.id && exported.has(stmt.id.name)) {
      targets.push({
        file,
        name: stmt.id.name,
        doc: jsdocBeforeNode(text, comments, stmt.start)
      });
    }
  }
  return targets;
}

export function runTraceabilityCheck({
  rootDir = repoRoot,
  srcDir = path.join(rootDir, 'packages', 'runtime', 'src'),
  dafnyDir = path.join(rootDir, 'dafny'),
  writeMatrix = true
} = {}) {
  const files = readdirSync(srcDir).filter(f => f.endsWith('.js')).sort();
  const parsed = files.map(file => {
    const text = readFileSync(path.join(srcDir, file), 'utf8');
    return { file, text, ...parseJs(text, file) };
  });

  const exported = new Set();
  for (const item of parsed) {
    collectExportsFromAst(item.ast, exported);
  }

  /** @type {{file: string, name: string, proof: string, status: string, proofGap: string, ecma357: string, oracleTest: string}[]} */
  const matrix = [];
  /** @type {string[]} */
  const errors = [];
  const dafnyDeclCache = new Map();
  const pairCache = new Map();

  function dafnyDeclsFor(rel) {
    if (dafnyDeclCache.has(rel)) return dafnyDeclCache.get(rel);
    const abs = path.join(rootDir, rel);
    let names = null;
    try {
      const body = readFileSync(abs, 'utf8');
      names = new Set();
      for (const match of body.matchAll(DECL_RE)) names.add(match[1]);
    } catch {
      // Leave names as null so caller reports missing Dafny file.
    }
    dafnyDeclCache.set(rel, names);
    return names;
  }

  function fileCallsBoth(rel) {
    if (pairCache.has(rel)) return pairCache.get(rel);
    const normalized = rel.replace(/\\/g, '/');
    let paired = false;
    if (normalized.startsWith('oracle/test/')) {
      try {
        const body = readFileSync(path.join(rootDir, ...normalized.split('/')), 'utf8');
        const hasOracle = body.includes('e4x-core.js');
        const hasRuntime = body.includes('packages/runtime');
        paired = hasOracle && hasRuntime;
      } catch {
        paired = false;
      }
    }
    pairCache.set(rel, paired);
    return paired;
  }

  function checkTarget(file, name, doc) {
    const proof = extractTag(doc, 'proof');
    const status = extractTag(doc, 'proof-status');
    const proofGap = extractTag(doc, 'proof-gap') ?? '';
    const ecma = extractTag(doc, 'ecma357') ?? '';
    const oracleTest = oracleTestPath(doc);

    if (!proof) errors.push(`${file}: ${name} is missing @proof`);
    if (!status) errors.push(`${file}: ${name} is missing @proof-status`);
    if (status && !STATUSES.has(status)) {
      errors.push(`${file}: ${name} has @proof-status ${status}, which is not an allowed status`);
    }
    if (status === 'unproven') {
      errors.push(`${file}: ${name} is @proof-status unproven`);
    }
    if (status === 'axiomatized' && !proofGap) {
      errors.push(`${file}: ${name} is @proof-status axiomatized but is missing @proof-gap`);
    }
    if (oracleTest) {
      const normalized = oracleTest.replace(/\\/g, '/');
      const absTest = path.join(rootDir, ...normalized.split('/'));
      if (!existsSync(absTest)) {
        errors.push(`${file}: ${name} @oracle-test file does not exist: ${oracleTest}`);
      }
    }
    if (proof) {
      const hash = proof.indexOf('#');
      if (hash < 0) {
        errors.push(`${file}: ${name} @proof must be file#name, got ${proof}`);
      } else {
        const rel = proof.slice(0, hash);
        const decl = proof.slice(hash + 1).split(/\s/)[0];
        const names = dafnyDeclsFor(rel);
        if (names === null) {
          errors.push(`${file}: ${name} @proof file does not exist: ${rel}`);
        } else if (!names.has(decl)) {
          errors.push(`${file}: ${name} @proof ${proof} does not match a Dafny declaration`);
        }
      }
    }
    matrix.push({
      file: path.posix.join('packages/runtime/src', file),
      name,
      proof: proof ?? '',
      status: status ?? '',
      proofGap,
      ecma357: ecma,
      oracleTest
    });
  }

  for (const item of parsed) {
    const targets = extractTargetsFromAst(item.file, item.text, item.ast, item.comments, exported);
    for (const target of targets) {
      checkTarget(target.file, target.name, target.doc);
    }
  }

  if (!existsSync(dafnyDir)) {
    errors.push(`dafny directory does not exist: ${dafnyDir}`);
  }

  matrix.sort((a, b) => a.file.localeCompare(b.file) || a.name.localeCompare(b.name));
  if (writeMatrix) {
    writeFileSync(
      path.join(rootDir, 'traceability-matrix.json'),
      JSON.stringify(matrix, null, 2) + '\n',
      'utf8'
    );
  }

  const unpairedProven = [];
  let axiomatized = 0;
  let outOfScope = 0;
  let pairedProven = 0;
  for (const row of matrix) {
    if (row.status === 'axiomatized') axiomatized += 1;
    else if (row.status === 'out-of-scope') outOfScope += 1;
    else if (row.status === 'proven') {
      if (row.oracleTest && fileCallsBoth(row.oracleTest)) pairedProven += 1;
      else unpairedProven.push(row);
    }
  }

  return { matrix, errors, pairedProven, unpairedProven, axiomatized, outOfScope };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const { matrix, errors, pairedProven, unpairedProven, axiomatized, outOfScope } = runTraceabilityCheck();
  process.stdout.write(
    `paired-testing report: ${pairedProven} proven paired, ${unpairedProven.length} proven unpaired, ` +
    `${axiomatized} axiomatized, ${outOfScope} out-of-scope.\n`
  );
  process.stdout.write('axiomatized and out-of-scope are counted and are not required to pair.\n');
  for (const row of unpairedProven) {
    const where = row.oracleTest ? row.oracleTest : 'no @oracle-test';
    process.stdout.write(`unpaired proven: ${row.file} ${row.name} ${row.proof} (${where})\n`);
  }

  if (errors.length) {
    process.stderr.write(errors.join('\n') + '\n');
    process.stderr.write(`traceability:check failed with ${errors.length} error(s).\n`);
    process.exit(1);
  }
  process.stdout.write(`traceability:check passed (${matrix.length} annotated declarations).\n`);
}

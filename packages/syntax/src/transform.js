/**
 * @e5x/syntax transform
 *
 * ECMA-357 2nd Edition (December 2005), references/ECMA-357_2nd_edition_december_2005.pdf.
 *
 * Lowers `*.e5x.js` onto the proved runtime. Nothing else is rewritten.
 *
 *   §11.1.4 / §11.1.5   <order>…</order> and <>…</>  → xml / xmlList templates
 *   §11.1.1             base.@name / base.@*         → attribute / attributes
 *   §11.2.3             base..name / base..*         → descendants("name") / descendants("*")
 *                       A plain name is a proved ToXMLNameString argument.
 *                       The runtime resolves it through the walked uri.
 *                       "*" is the proved wildcard. 1.0, 0x10, and 1e2 stay
 *                       residue and throw.
 *   §11.1.2             ns::local                    → new QName
 *                       A string literal is new QName(new Namespace(s), local)
 *                       (QualString, NamespaceFromUriString). A string
 *                       variable is new QName(variable, local). A null-uri
 *                       QName, new QName(null, "x") and new QName("*"), is
 *                       new QName(new Namespace(qname), local): ToString of
 *                       that null is "null". *::local is new QName(null, local)
 *                       (QualAnyName). null, new QName(), and new QName(name)
 *                       other than "*" stay a syntax error. A bracket operand
 *                       that is not a string stays residue.
 *   §11.2.4             base.(localName == "…")      → filter({ localName })
 *                       base.(nodeKind == "…")       → filter({ kind })
 *                       base.(true) / base.(false)   → FilterTrue / FilterFalse
 *                       base.(item == "Tea")         → filter({ child, equals })
 *                       The name is a child key. [[Get]] must return one
 *                       child, and that child equals the string. The same
 *                       object is the test on a list. Any other predicate
 *                       is a syntax error. The message points at filter's
 *                       closed tests and at for...of.
 *   §11.6.3 / §11.4.1   lhs += <elem/> / <>…</>      → lhs = addXml(lhs, xml`…` / xmlList`…`)
 *                       Parentheses around the literal are unwrapped, matching
 *                       @e5x/babel-plugin. Non-XML right-hand sides, compound
 *                       expressions like `x += <a/> + <b/>`, and other compound
 *                       operators (`*=`, `-=`, …) stay ordinary JS. The
 *                       syntactic left-hand side appears on both sides of `=`,
 *                       so side-effecting base expressions should be bound first.
 *   §12.1               default xml namespace = "…"  → XML.setDefaultNamespace
 *                       A nested function that contains the statement pushes
 *                       a frame and pops it, so the outer uri returns.
 *   §12.3               for each (lhs in expr)
 *                       for each (lhs of expr)       → for (lhs of forEachValues(expr))
 *                       The sequence is Statements.dfy ForEach. An XML value
 *                       is that one node, an XMLList is its items, and any
 *                       other value throws TypeError. Children are not
 *                       enumerated. Break, continue, labels, and completion
 *                       records stay the host loop.
 *
 * A filter outside those tests is a syntax error. The message points
 * at filter's closed tests and at for...of. setName stays as written.
 * new QName("local") stays as written; the constructor walks the chain.
 * The Babel plugin is not used here. Plain .js activations the loader
 * never sees do not get a frame.
 */

const CLOSED =
  "E5X: this syntax is outside filter's closed tests (localName, nodeKind, true, false, and a child key compared with a string). Use for...of.";

const FOR_EACH =
  'E5X: for each expects (lhs in expr) or (lhs of expr).';

const QUAL =
  'E5X: :: with null, new QName(), or new QName(name) other than "*" is not rewritten. A string, *, and a QName use new QName.';

const OPERAND_KEYWORDS = new Set([
  'return', 'throw', 'case', 'else', 'do', 'typeof', 'void', 'delete',
  'await', 'yield', 'debugger'
]);

const PAREN_KEYWORDS = new Set([
  'if', 'while', 'for', 'switch', 'catch', 'with', 'function', 'class'
]);

const CONTROL_PAREN_KEYWORDS = new Set([
  'if', 'while', 'for', 'with'
]);

const IMPORT_ORDER = [
  'xml', 'xmlList', 'addXml', 'XML', 'QName', 'Namespace', 'forEachValues',
  'enterFunctionContainingDefault', 'popScopeFrame'
];

const NOT_METHODS = new Set([
  'if', 'while', 'for', 'switch', 'catch', 'with', 'function', 'each',
  'do', 'else', 'return', 'throw', 'case', 'break', 'continue', 'new',
  'typeof', 'void', 'delete', 'await', 'yield', 'class', 'try', 'finally',
  'import', 'export', 'default', 'var', 'let', 'const', 'async'
]);

/**
 * @param {string} source
 * @param {string} [filename]
 * @returns {string}
 */
export function transform(source, filename = 'e5x') {
  const ctx = { needs: new Set(), filename, source };
  const used = { value: false };
  const prepared = rewriteRegion(source, 0, source.length, used);
  if (used.value) {
    ctx.needs.add('enterFunctionContainingDefault');
    ctx.needs.add('popScopeFrame');
  }
  const { code } = scan(prepared.code, ctx, false);
  return injectImports(code, ctx.needs);
}

function skipWs(s, i, limit) {
  let j = i;
  while (j < limit && /[ \t\r\n\f]/.test(s[j])) j++;
  return j;
}

function wordAtLimit(s, i, word, limit) {
  if (i < 0 || i + word.length > limit) return false;
  if (!s.startsWith(word, i)) return false;
  if (i > 0 && isIdentPart(s[i - 1])) return false;
  const after = i + word.length;
  return after >= limit || !isIdentPart(s[after]);
}

function atBoundary(s, i) {
  return i === 0 || !isIdentPart(s[i - 1]);
}

function readIdentRange(s, i, limit) {
  if (i >= limit || !isIdentStart(s[i])) return null;
  let j = step(s, i);
  while (j < limit && isIdentPart(s[j])) j = step(s, j);
  return { text: s.slice(i, j), end: j };
}

function scanQuotedLimited(s, i, limit) {
  const q = s[i];
  let j = i + 1;
  while (j < limit) {
    if (s[j] === '\\') {
      j += 2;
      continue;
    }
    if (s[j] === q) return j + 1;
    j++;
  }
  return limit;
}

function matchBracket(s, i, limit, open, close) {
  if (i >= limit || s[i] !== open) return -1;
  let depth = 0;
  let j = i;
  while (j < limit) {
    const noise = noiseEnd(s, j, limit);
    if (noise > j) {
      j = noise;
      continue;
    }
    if (s[j] === open) depth++;
    else if (s[j] === close) {
      depth--;
      if (depth === 0) return j;
    }
    j++;
  }
  return -1;
}

function skipWholeTemplate(s, i, limit) {
  let j = i + 1;
  while (j < limit) {
    if (s[j] === '\\') {
      j += 2;
      continue;
    }
    if (s[j] === '`') return j + 1;
    if (s[j] === '$' && s[j + 1] === '{') {
      const close = matchBracket(s, j + 1, limit, '{', '}');
      if (close < 0) return limit;
      j = close + 1;
      continue;
    }
    j++;
  }
  return limit;
}

function noiseEnd(s, i, limit) {
  if (i + 1 < limit && s[i] === '/' && s[i + 1] === '/') {
    let j = i + 2;
    while (j < limit && s[j] !== '\n') j++;
    return j;
  }
  if (i + 1 < limit && s[i] === '/' && s[i + 1] === '*') {
    const close = s.indexOf('*/', i + 2);
    if (close < 0 || close >= limit) return limit;
    return close + 2;
  }
  if (s[i] === '\'' || s[i] === '"') return scanQuotedLimited(s, i, limit);
  if (s[i] === '`') return skipWholeTemplate(s, i, limit);
  return i;
}

function readNoise(s, i, limit) {
  if (i >= limit) return null;
  if ((s[i] === '/' && (s[i + 1] === '/' || s[i + 1] === '*')) ||
      s[i] === '\'' || s[i] === '"') {
    const end = noiseEnd(s, i, limit);
    if (end > i) return { text: s.slice(i, end), end };
  }
  return null;
}

function isDefaultNamespaceAt(s, i, limit) {
  if (!wordAtLimit(s, i, 'default', limit)) return false;
  let j = skipWs(s, i + 'default'.length, limit);
  if (!wordAtLimit(s, j, 'xml', limit)) return false;
  j = skipWs(s, j + 3, limit);
  if (!wordAtLimit(s, j, 'namespace', limit)) return false;
  j = skipWs(s, j + 'namespace'.length, limit);
  return s[j] === '=';
}

function sameLineBrace(s, closeParen, limit) {
  let j = closeParen + 1;
  while (j < limit && (s[j] === ' ' || s[j] === '\t' || s[j] === '\f' || s[j] === '\r')) j++;
  if (j < limit && s[j] === '{') return j;
  return -1;
}

function blockBody(s, brace, limit) {
  const end = matchBracket(s, brace, limit, '{', '}');
  if (end < 0 || end >= limit) return null;
  return { bodyOpen: brace, bodyClose: end, expr: false };
}

function scanExprEnd(s, i, limit) {
  let j = i;
  let paren = 0;
  let bracket = 0;
  let brace = 0;
  while (j < limit) {
    const noise = noiseEnd(s, j, limit);
    if (noise > j) {
      j = noise;
      continue;
    }
    const c = s[j];
    if (c === '(') paren++;
    else if (c === ')') {
      if (paren === 0) return j;
      paren--;
    } else if (c === '[') bracket++;
    else if (c === ']') {
      if (bracket === 0) return j;
      bracket--;
    } else if (c === '{') brace++;
    else if (c === '}') {
      if (brace === 0) return j;
      brace--;
    } else if (paren === 0 && bracket === 0 && brace === 0 &&
        (c === ',' || c === ';' || c === '\n')) {
      return j;
    }
    j++;
  }
  return j;
}

function matchArrowBody(s, i, limit) {
  const j = skipWs(s, i, limit);
  if (j >= limit) return null;
  if (s[j] === '{') return blockBody(s, j, limit);
  const exprEnd = scanExprEnd(s, j, limit);
  if (exprEnd < 0 || exprEnd === j) return null;
  return { expr: true, exprStart: j, exprEnd };
}

function matchFunctionKeyword(s, i, limit) {
  let j = skipWs(s, i + 'function'.length, limit);
  if (s[j] === '*') j = skipWs(s, j + 1, limit);
  if (isIdentStart(s[j])) {
    const name = readIdentRange(s, j, limit);
    if (!name) return null;
    j = skipWs(s, name.end, limit);
  }
  if (s[j] !== '(') return null;
  const close = matchBracket(s, j, limit, '(', ')');
  if (close < 0) return null;
  j = skipWs(s, close + 1, limit);
  if (s[j] !== '{') return null;
  return blockBody(s, j, limit);
}

function matchParenArrow(s, i, limit) {
  const close = matchBracket(s, i, limit, '(', ')');
  if (close < 0) return null;
  const after = skipWs(s, close + 1, limit);
  if (!s.startsWith('=>', after)) return null;
  return matchArrowBody(s, after + 2, limit);
}

function matchIdentFunc(s, i, limit) {
  const name = readIdentRange(s, i, limit);
  if (!name) return null;
  const after = skipWs(s, name.end, limit);
  if (s.startsWith('=>', after)) return matchArrowBody(s, after + 2, limit);
  if (NOT_METHODS.has(name.text) || s[after] !== '(') return null;
  const close = matchBracket(s, after, limit, '(', ')');
  if (close < 0) return null;
  const brace = sameLineBrace(s, close, limit);
  if (brace < 0) return null;
  return blockBody(s, brace, limit);
}

function matchFunctionAt(s, i, limit) {
  if (i >= limit || !atBoundary(s, i)) return null;
  let j = i;
  if (wordAtLimit(s, j, 'async', limit)) {
    const next = skipWs(s, j + 'async'.length, limit);
    if (wordAtLimit(s, next, 'function', limit) || s[next] === '(' || isIdentStart(s[next])) {
      j = next;
    }
  }
  if (wordAtLimit(s, j, 'function', limit)) return matchFunctionKeyword(s, j, limit);
  if (s[j] === '(') return matchParenArrow(s, j, limit);
  if (isIdentStart(s[j])) return matchIdentFunc(s, j, limit);
  return null;
}

function wrappedBlock(inner) {
  return '{ enterFunctionContainingDefault(); try {' + inner +
    '} finally { popScopeFrame(); } }';
}

function wrappedExpr(inner) {
  return '{ enterFunctionContainingDefault(); try { return (' + inner +
    '); } finally { popScopeFrame(); } }';
}

/**
 * A function whose body contains default xml namespace pushes
 * EnterFunctionContainingDefault and pops it on the way out. A nested
 * function is its own activation. A function that does not contain the
 * statement is left alone, so it still sees the outer uri.
 */
function rewriteRegion(s, start, end, used) {
  let out = '';
  let i = start;
  let direct = false;
  while (i < end) {
    const noise = readNoise(s, i, end);
    if (noise) {
      out += noise.text;
      i = noise.end;
      continue;
    }
    if (s[i] === '`') {
      const copied = copyTemplateRegion(s, i, end, used);
      out += copied.text;
      if (copied.direct) direct = true;
      i = copied.end;
      continue;
    }
    if ((isIdentStart(s[i]) || s[i] === '(') && atBoundary(s, i)) {
      const fn = matchFunctionAt(s, i, end);
      if (fn) {
        if (fn.expr) {
          const inner = rewriteRegion(s, fn.exprStart, fn.exprEnd, used);
          out += s.slice(i, fn.exprStart);
          if (inner.direct) {
            used.value = true;
            out += wrappedExpr(inner.code);
          } else {
            out += inner.code;
          }
          i = fn.exprEnd;
        } else {
          const inner = rewriteRegion(s, fn.bodyOpen + 1, fn.bodyClose, used);
          out += s.slice(i, fn.bodyOpen);
          if (inner.direct) {
            used.value = true;
            out += wrappedBlock(inner.code);
          } else {
            out += '{' + inner.code + '}';
          }
          i = fn.bodyClose + 1;
        }
        continue;
      }
    }
    if (isDefaultNamespaceAt(s, i, end)) direct = true;
    out += s[i];
    i++;
  }
  return { code: out, direct };
}

function copyTemplateRegion(s, i, end, used) {
  let out = '`';
  let j = i + 1;
  let direct = false;
  while (j < end) {
    if (s[j] === '\\') {
      out += s.slice(j, Math.min(j + 2, end));
      j += 2;
      continue;
    }
    if (s[j] === '`') {
      out += '`';
      return { text: out, end: j + 1, direct };
    }
    if (s[j] === '$' && s[j + 1] === '{') {
      const close = matchBracket(s, j + 1, end, '{', '}');
      if (close < 0) {
        out += s.slice(j, end);
        return { text: out, end, direct };
      }
      const inner = rewriteRegion(s, j + 2, close, used);
      if (inner.direct) direct = true;
      out += '${' + inner.code + '}';
      j = close + 1;
      continue;
    }
    out += s[j];
    j++;
  }
  return { text: out, end, direct };
}

function syntaxError(message, source, index) {
  const line = source.slice(0, index).split('\n').length;
  const err = new SyntaxError(`${message} (${line})`);
  err.line = line;
  err.index = index;
  throw err;
}

function isIdentStart(ch) {
  if (!ch) return false;
  if (/[A-Za-z_$]/.test(ch)) return true;
  const n = ch.codePointAt(0);
  return n > 127;
}

function isIdentPart(ch) {
  if (!ch) return false;
  if (/[A-Za-z0-9_$]/.test(ch)) return true;
  const n = ch.codePointAt(0);
  return n > 127;
}

function isNameStart(cp) {
  if (!cp) return false;
  const n = cp.codePointAt(0);
  return cp === ':' || (cp >= 'A' && cp <= 'Z') || cp === '_' || (cp >= 'a' && cp <= 'z') ||
    (n >= 0xC0 && n <= 0xD6) || (n >= 0xD8 && n <= 0xF6) || (n >= 0xF8 && n <= 0x2FF) ||
    (n >= 0x370 && n <= 0x37D) || (n >= 0x37F && n <= 0x1FFF) ||
    (n >= 0x200C && n <= 0x200D) || (n >= 0x2070 && n <= 0x218F) ||
    (n >= 0x2C00 && n <= 0x2FEF) || (n >= 0x3001 && n <= 0xD7FF) ||
    (n >= 0xF900 && n <= 0xFDCF) || (n >= 0xFDF0 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0xEFFFF);
}

function isNameChar(cp) {
  if (!cp) return false;
  const n = cp.codePointAt(0);
  return isNameStart(cp) || cp === '-' || cp === '.' || (cp >= '0' && cp <= '9') ||
    n === 0xB7 || (n >= 0x0300 && n <= 0x036F) || (n >= 0x203F && n <= 0x2040);
}

function step(s, i) {
  const n = s.codePointAt(i);
  return i + (n > 0xffff ? 2 : 1);
}

function isStringLiteral(text) {
  return /^'(?:\\.|[^'\\])*'$/.test(text) || /^"(?:\\.|[^"\\])*"$/.test(text);
}

function isTemplateLiteral(text) {
  if (!text.startsWith('`') || text.length < 2) return false;
  let i = 1;
  while (i < text.length) {
    if (text[i] === '\\') {
      i += 2;
      continue;
    }
    if (text[i] === '`') return i === text.length - 1;
    if (text[i] === '$' && text[i + 1] === '{') {
      let depth = 1;
      i += 2;
      while (i < text.length && depth > 0) {
        if (text[i] === '{') depth++;
        else if (text[i] === '}') depth--;
        i++;
      }
      continue;
    }
    i++;
  }
  return false;
}

function isStarLiteral(text) {
  return text === '"*"' || text === "'*'" || text === '`*`';
}

function unwrapParens(text) {
  let t = text.trim();
  while (t.startsWith('(') && t.endsWith(')')) {
    let depth = 0;
    let wraps = true;
    for (let i = 0; i < t.length; i++) {
      if (t[i] === '(') depth++;
      else if (t[i] === ')') {
        depth--;
        if (depth === 0 && i !== t.length - 1) {
          wraps = false;
          break;
        }
      }
    }
    if (!wraps || depth !== 0) break;
    t = t.slice(1, -1).trim();
  }
  return t;
}

function splitArgs(callText) {
  const open = callText.indexOf('(');
  const close = callText.lastIndexOf(')');
  const inner = callText.slice(open + 1, close);
  const args = [];
  let depth = 0;
  let quote = null;
  let cur = '';
  for (let i = 0; i < inner.length; i++) {
    const c = inner[i];
    if (quote) {
      cur += c;
      if (c === '\\' && i + 1 < inner.length) {
        cur += inner[++i];
        continue;
      }
      if (c === quote) quote = null;
      continue;
    }
    if (c === '"' || c === "'") {
      quote = c;
      cur += c;
      continue;
    }
    if (c === '(' || c === '[' || c === '{') depth++;
    else if (c === ')' || c === ']' || c === '}') depth--;
    if (c === ',' && depth === 0) {
      args.push(cur.trim());
      cur = '';
      continue;
    }
    cur += c;
  }
  if (cur.trim()) args.push(cur.trim());
  return args;
}

/**
 * §11.1.2 QualifiedIdentifier. The emitted call is the proved constructor.
 * @param {string} left
 * @param {string} local
 * @param {Set<string>} needs
 * @param {string} source
 * @param {number} index
 */
function lowerQual(left, local, needs, source, index) {
  const localLit = JSON.stringify(local);
  const trimmed = unwrapParens(left.trim());
  if (trimmed === '*') {
    needs.add('QName');
    return `new QName(null, ${localLit})`;
  }
  if (trimmed === 'null') syntaxError(QUAL, source, index);
  if (isStringLiteral(trimmed) || isTemplateLiteral(trimmed)) {
    needs.add('QName');
    needs.add('Namespace');
    return `new QName(new Namespace(${trimmed}), ${localLit})`;
  }
  if (/^new\s+QName\b/.test(trimmed)) {
    const args = splitArgs(trimmed);
    const first = args[0] ? args[0].trim() : '';
    const bareName = args.length === 1 &&
      (first === 'null' ||
        ((isStringLiteral(first) || isTemplateLiteral(first)) && !isStarLiteral(first)));
    if (args.length === 0 || bareName) syntaxError(QUAL, source, index);
    needs.add('QName');
    needs.add('Namespace');
    return `new QName(new Namespace(${left.trim()}), ${localLit})`;
  }
  needs.add('QName');
  return `new QName(${left.trim()}, ${localLit})`;
}

/**
 * §11.2.4. The objects are FilterLocalName, FilterKind, FilterTrue,
 * FilterFalse, and { child, equals } for one child key compared with a
 * string. filter() rejects a function and every other test. The emit is
 * the object, not a with statement.
 * @param {string} inner
 * @param {string} source
 * @param {number} index
 */
function lowerFilter(inner, source, index) {
  const t = inner.trim();
  if (t === 'true') return '{ true: true }';
  if (t === 'false') return '{ false: true }';
  let m = t.match(/^localName\s*==\s*(["'])([\s\S]*)\1$/);
  if (m && !m[2].includes(m[1])) return `{ localName: ${JSON.stringify(m[2])} }`;
  m = t.match(/^nodeKind\s*==\s*(["'])([\s\S]*)\1$/);
  if (m && !m[2].includes(m[1])) return `{ kind: ${JSON.stringify(m[2])} }`;
  const eq = childKeyEquals(t);
  if (eq) return `{ child: ${JSON.stringify(eq.name)}, equals: ${JSON.stringify(eq.value)} }`;
  syntaxError(CLOSED, source, index);
}

/**
 * `name == "string"`, where name is an identifier or "*".
 * Those spellings are child keys. A canonical integer and an @ name are not.
 * @param {string} text
 * @returns {{ name: string, value: string } | null}
 */
function childKeyEquals(text) {
  let i = 0;
  let name;
  if (text[0] === '*') {
    name = '*';
    i = 1;
  } else if (isIdentStart(text[0])) {
    let j = step(text, 0);
    while (j < text.length && isIdentPart(text[j])) j = step(text, j);
    name = text.slice(0, j);
    i = j;
  } else {
    return null;
  }
  while (i < text.length && /\s/.test(text[i])) i++;
  if (text[i] !== '=' || text[i + 1] !== '=' || text[i + 2] === '=') return null;
  i += 2;
  while (i < text.length && /\s/.test(text[i])) i++;
  const quote = text[i];
  if (quote !== '"' && quote !== "'") return null;
  const rest = text.slice(i + 1);
  const end = rest.indexOf(quote);
  if (end < 0 || rest.slice(end + 1).trim() !== '') return null;
  const value = rest.slice(0, end);
  if (value.includes(quote)) return null;
  return { name, value };
}

function escapeTemplateStatic(text) {
  return text.replace(/\\/g, '\\\\').replace(/`/g, '\\`').replace(/\$\{/g, '\\${');
}

function emitTemplate(tag, parts) {
  let body = '';
  for (const part of parts) {
    if (part.type === 'static') body += escapeTemplateStatic(part.text);
    else body += '${' + part.code + '}';
  }
  return tag + '`' + body + '`';
}

function injectImports(code, needs) {
  const names = IMPORT_ORDER.filter((name) => needs.has(name));
  if (names.length === 0) return code;
  const re = /import\s*\{([^}]*)\}\s*from\s*(['"])@e5x\/runtime\2/;
  const found = code.match(re);
  if (found) {
    const existing = new Set();
    for (const spec of found[1].split(',')) {
      const piece = spec.trim();
      if (!piece) continue;
      const imported = piece.split(/\s+as\s+/)[0].trim();
      existing.add(imported);
    }
    const missing = names.filter((name) => !existing.has(name));
    if (missing.length === 0) return code;
    const body = found[1].trim().replace(/,\s*$/, '');
    const joined = body ? `${body}, ${missing.join(', ')}` : missing.join(', ');
    return code.replace(re, `import { ${joined} } from ${found[2]}@e5x/runtime${found[2]}`);
  }
  const line = `import { ${names.join(', ')} } from '@e5x/runtime';\n`;
  if (code.startsWith('#!')) {
    const nl = code.indexOf('\n');
    if (nl < 0) return code + '\n' + line;
    return code.slice(0, nl + 1) + line + code.slice(nl + 1);
  }
  return line + code;
}

/**
 * Scan a slice of `s` that starts at `offset`. A syntax error reports its
 * position in the enclosing source, not in the slice.
 */
function scanSlice(s, offset, text, ctx, endOnBrace) {
  try {
    return scan(text, ctx, endOnBrace);
  } catch (err) {
    if (err instanceof SyntaxError && typeof err.line === 'number') {
      const lines = s.slice(0, offset).split('\n').length - 1;
      if (lines > 0) {
        err.line += lines;
        err.message = err.message.replace(/\(\d+\)$/, `(${err.line})`);
      }
      if (typeof err.index === 'number') err.index += offset;
    }
    throw err;
  }
}

function scan(source, ctx, endOnBrace) {
  const s = source;
  let i = 0;
  let out = '';
  let expect = 'expr';
  let afterDot = false;
  let valueStart = 0;
  let valueEnd = 0;
  let brace = 0;
  const values = [];
  const controlParens = [];
  let nextParenIsControl = false;

  function startValue() {
    valueStart = out.length;
  }

  function markValueEnd() {
    valueEnd = out.length;
  }

  function readIdent(at) {
    if (!isIdentStart(s[at])) return null;
    let j = step(s, at);
    while (j < s.length && isIdentPart(s[j])) j = step(s, j);
    return { text: s.slice(at, j), end: j };
  }

  function skipWsFrom(at) {
    let j = at;
    while (j < s.length && /[ \t]/.test(s[j])) j++;
    return j;
  }

  function wordAt(at, word) {
    if (!s.startsWith(word, at)) return false;
    return !isIdentPart(s[at + word.length]);
  }

  while (i < s.length) {
    const ch = s[i];

    if (endOnBrace && ch === '}' && brace === 0) break;

    if (ch === '\n') {
      out += ch;
      i++;
      // ASI. A newline ends a statement when the next token cannot continue
      // the expression, so `default xml namespace` can follow an import.
      if (expect === 'binop') {
        const j = skipWsAndComments(s, i);
        const c = s[j];
        const continues = c === '.' || c === '[' || c === '(' || c === ',' ||
          (c !== undefined && '+-*/%&|^<>?:=!'.includes(c));
        if (!continues) expect = 'expr';
      }
      continue;
    }
    if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\f') {
      out += ch;
      i++;
      continue;
    }

    if (ch === '/' && s[i + 1] === '/') {
      const nl = s.indexOf('\n', i);
      const end = nl < 0 ? s.length : nl;
      out += s.slice(i, end);
      i = end;
      continue;
    }
    if (ch === '/' && s[i + 1] === '*') {
      const end = s.indexOf('*/', i + 2);
      if (end < 0) syntaxError('E5X: unterminated comment.', s, i);
      out += s.slice(i, end + 2);
      i = end + 2;
      continue;
    }

    if (ch === '\'' || ch === '"') {
      const end = scanQuoted(s, i);
      if (expect === 'expr') startValue();
      out += s.slice(i, end);
      markValueEnd();
      i = end;
      expect = 'binop';
      afterDot = false;
      nextParenIsControl = false;
      continue;
    }

    if (ch === '`') {
      const copied = copyTemplate(s, i, ctx);
      if (expect === 'expr') startValue();
      out += copied.text;
      markValueEnd();
      i = copied.end;
      expect = 'binop';
      afterDot = false;
      nextParenIsControl = false;
      continue;
    }

    if (ch === '/' && expect === 'expr' && s[i + 1] !== '/' && s[i + 1] !== '*') {
      const end = scanRegex(s, i);
      startValue();
      out += s.slice(i, end);
      markValueEnd();
      i = end;
      expect = 'binop';
      nextParenIsControl = false;
      continue;
    }

    if (isIdentStart(ch) || (afterDot && isIdentStart(ch))) {
      const ident = readIdent(i);
      const word = ident.text;
      i = ident.end;

      if (afterDot) {
        out += word;
        markValueEnd();
        afterDot = false;
        expect = 'binop';
        nextParenIsControl = false;
        continue;
      }

      if (expect === 'new') {
        out += word;
        markValueEnd();
        expect = 'binop';
        nextParenIsControl = false;
        continue;
      }

      if (word === 'for') {
        const look = skipWsFrom(i);
        const gap = s.slice(i, look);
        if (/^[ \t]*$/.test(gap) && wordAt(look, 'each')) {
          const lowered = lowerForEach(s, look + 4, ctx, i - word.length);
          out += lowered.code;
          i = lowered.end;
          expect = 'expr';
          afterDot = false;
          nextParenIsControl = false;
          continue;
        }
      }

      if (word === 'default' && expect === 'expr') {
        const lowered = tryDefaultNamespace(s, i - word.length, ctx);
        if (lowered) {
          startValue();
          out += lowered.code;
          markValueEnd();
          i = lowered.end;
          expect = 'binop';
          nextParenIsControl = false;
          continue;
        }
      }

      if (expect === 'expr' && word === 'new') {
        startValue();
        out += word;
        expect = 'new';
        nextParenIsControl = false;
        continue;
      }

      if (expect === 'expr' && OPERAND_KEYWORDS.has(word)) {
        out += word;
        expect = 'expr';
        if (!(word === 'await' && nextParenIsControl)) nextParenIsControl = false;
        continue;
      }

      if (expect === 'expr' && PAREN_KEYWORDS.has(word)) {
        out += word;
        expect = 'expr';
        nextParenIsControl = CONTROL_PAREN_KEYWORDS.has(word);
        continue;
      }

      if (expect === 'binop' && (word === 'in' || word === 'instanceof' || word === 'of')) {
        out += word;
        expect = 'expr';
        nextParenIsControl = false;
        continue;
      }

      if (expect === 'expr') startValue();
      out += word;
      markValueEnd();
      expect = 'binop';
      nextParenIsControl = false;
      continue;
    }

    if (ch >= '0' && ch <= '9') {
      const end = scanNumber(s, i);
      if (expect === 'expr') startValue();
      out += s.slice(i, end);
      markValueEnd();
      i = end;
      expect = 'binop';
      afterDot = false;
      nextParenIsControl = false;
      continue;
    }

    if (ch === '.' && expect === 'expr' && s[i + 1] >= '0' && s[i + 1] <= '9') {
      const end = scanNumber(s, i);
      startValue();
      out += s.slice(i, end);
      markValueEnd();
      i = end;
      expect = 'binop';
      nextParenIsControl = false;
      continue;
    }

    if (ch === '.' && expect === 'binop') {
      nextParenIsControl = false;
      if (s[i + 1] === '.' && s[i + 2] === '.') {
        out += '...';
        i += 3;
        expect = 'expr';
        continue;
      }
      if (s[i + 1] === '.' && s[i + 2] !== '.') {
        const name = readDescendant(s, i + 2);
        if (!name) syntaxError('E5X: descendant accessor expects a name or "*".', s, i);
        out += `.descendants(${JSON.stringify(name.text)})`;
        markValueEnd();
        i = name.end;
        expect = 'binop';
        continue;
      }
      if (s[i + 1] === '@') {
        const name = readAttribute(s, i + 2);
        if (!name) syntaxError('E5X: attribute identifier expects a name or "*".', s, i);
        if (name.text === '*') out += '.attributes()';
        else out += `.attribute(${JSON.stringify(name.text)})`;
        markValueEnd();
        i = name.end;
        expect = 'binop';
        continue;
      }
      if (s[i + 1] === '(') {
        const close = matchParen(s, i + 1);
        out += `.filter(${lowerFilter(s.slice(i + 2, close - 1), ctx.source, i)})`;
        markValueEnd();
        i = close;
        expect = 'binop';
        continue;
      }
      out += '.';
      i++;
      afterDot = true;
      expect = 'expr';
      continue;
    }

    if (ch === ':' && s[i + 1] === ':' && expect === 'binop') {
      const local = readQualLocal(s, i + 2);
      if (!local) syntaxError('E5X: qualified identifier expects a local name.', s, i);
      const left = out.slice(valueStart);
      out = out.slice(0, valueStart) + lowerQual(left, local.text, ctx.needs, ctx.source, i);
      markValueEnd();
      i = local.end;
      expect = 'binop';
      nextParenIsControl = false;
      continue;
    }

    if (ch === '<' && expect === 'expr') {
      const xml = tryXml(s, i, ctx);
      if (xml) {
        startValue();
        out += xml.code;
        markValueEnd();
        i = xml.end;
        expect = 'binop';
        nextParenIsControl = false;
        continue;
      }
    }

    if (ch === '{') {
      out += '{';
      i++;
      brace++;
      expect = 'expr';
      nextParenIsControl = false;
      continue;
    }
    if (ch === '}') {
      out += '}';
      i++;
      brace--;
      expect = 'expr';
      nextParenIsControl = false;
      continue;
    }
    if (ch === '(') {
      controlParens.push(nextParenIsControl);
      nextParenIsControl = false;
      if (expect === 'binop' || expect === 'new') values.push(valueStart);
      else {
        startValue();
        values.push(valueStart);
      }
      out += '(';
      i++;
      expect = 'expr';
      continue;
    }
    if (ch === ')') {
      out += ')';
      i++;
      if (values.length) valueStart = values.pop();
      const isControl = controlParens.pop();
      nextParenIsControl = false;
      if (isControl) {
        expect = 'expr';
      } else {
        markValueEnd();
        expect = 'binop';
      }
      continue;
    }
    if (ch === '[') {
      nextParenIsControl = false;
      if (expect === 'binop') values.push(valueStart);
      else {
        startValue();
        values.push(valueStart);
      }
      out += '[';
      i++;
      expect = 'expr';
      continue;
    }
    if (ch === ']') {
      out += ']';
      i++;
      if (values.length) valueStart = values.pop();
      markValueEnd();
      expect = 'binop';
      nextParenIsControl = false;
      continue;
    }

    if (ch === '*' && expect === 'expr' && !afterDot && s[i + 1] !== '=') {
      let j = i + 1;
      while (j < s.length && /[ \t]/.test(s[j])) j++;
      if (s[j] === ':' && s[j + 1] === ':') {
        startValue();
        out += '*';
        markValueEnd();
        i += 1;
        expect = 'binop';
        afterDot = false;
        nextParenIsControl = false;
        continue;
      }
    }

    if (ch === '+' && s[i + 1] === '=' && expect === 'binop' && valueEnd > valueStart) {
      const lowered = tryPlusAssignXml(s, i, ctx);
      if (lowered) {
        const lhs = out.slice(valueStart, valueEnd);
        const gap = out.slice(valueEnd);
        out = out.slice(0, valueStart) + `${lhs}${gap}= addXml(${lhs}, ${lowered.code})`;
        markValueEnd();
        i = lowered.end;
        expect = 'binop';
        afterDot = false;
        nextParenIsControl = false;
        continue;
      }
    }

    const op = readOperator(s, i, expect);
    if (op) {
      out += op.text;
      if (op.expect === 'binop') markValueEnd();
      i += op.text.length;
      expect = op.expect;
      afterDot = false;
      nextParenIsControl = false;
      continue;
    }

    out += ch;
    i++;
    nextParenIsControl = false;
  }

  return { code: out, index: i };
}

function skipWsAndComments(s, i) {
  let j = i;
  while (j < s.length) {
    if (/[ \t\r\n\f]/.test(s[j])) {
      j++;
      continue;
    }
    if (s[j] === '/' && s[j + 1] === '/') {
      const nl = s.indexOf('\n', j + 2);
      j = nl < 0 ? s.length : nl + 1;
      continue;
    }
    if (s[j] === '/' && s[j + 1] === '*') {
      const end = s.indexOf('*/', j + 2);
      if (end < 0) return s.length;
      j = end + 2;
      continue;
    }
    break;
  }
  return j;
}

function endsPlusAssignRhs(s, i) {
  let j = i;
  let sawNewline = false;
  while (j < s.length) {
    const c = s[j];
    if (c === '\n') {
      sawNewline = true;
      j++;
      continue;
    }
    if (c === ' ' || c === '\t' || c === '\r' || c === '\f') {
      j++;
      continue;
    }
    if (c === '/' && s[j + 1] === '/') {
      const nl = s.indexOf('\n', j + 2);
      if (nl < 0) return true;
      sawNewline = true;
      j = nl + 1;
      continue;
    }
    if (c === '/' && s[j + 1] === '*') {
      const end = s.indexOf('*/', j + 2);
      if (end < 0) return false;
      if (s.slice(j + 2, end).includes('\n')) sawNewline = true;
      j = end + 2;
      continue;
    }
    break;
  }
  if (j >= s.length) return true;
  const c = s[j];
  if (';,)]}'.includes(c)) return true;
  if (c === ':' && s[j + 1] !== ':') return true;
  if (!sawNewline) return false;
  if ('.[(?`'.includes(c) || s.startsWith('::', j)) return false;
  if ('+-*/%&|^<>='.includes(c) || (c === '!' && s[j + 1] === '=')) return false;
  if (wordAtLimit(s, j, 'in', s.length) || wordAtLimit(s, j, 'instanceof', s.length)) return false;
  return true;
}

/**
 * ECMA-357 2nd Edition §11.6.3 Compound Assignment (`+=`) + §11.4.1 step 5.
 *
 * Rationale: JavaScript's native `+=` coerces XML/XMLList objects through
 * ToPrimitive/toString (dropping attributes on simple-content elements and
 * turning complex-content elements into escaped text). Lowering `lhs += <xml>`
 * and `lhs += <>…</>` (including parenthesized literals) to
 * `lhs = addXml(lhs, rhs)` routes through the proved `dafny/Internal.dfy#XmlAddition`
 * and `dafny/HeapMut.dfy` `AssignXml`/`AssignList` operations, matching
 * `@e5x/babel-plugin`.
 *
 * Deviation / subset limitation: Only standalone XML/XMLList literals on the
 * right-hand side are rewritten so ordinary JS numeric/string `+=` (which is
 * outside §11.4.1 step 5) is preserved. As in `@e5x/babel-plugin`, the syntactic
 * `lhs` expression is emitted on both sides of `=`, so a side-effecting base
 * expression is evaluated twice unless bound to a variable first.
 */
function tryPlusAssignXml(s, i, ctx) {
  let j = skipWsAndComments(s, i + 2);
  let parens = 0;
  while (j < s.length && s[j] === '(') {
    parens++;
    j = skipWsAndComments(s, j + 1);
  }
  if (j >= s.length || s[j] !== '<') return null;
  const xml = tryXml(s, j, ctx);
  if (!xml) return null;
  j = xml.end;
  for (let p = 0; p < parens; p++) {
    j = skipWsAndComments(s, j);
    if (s[j] !== ')') return null;
    j++;
  }
  if (!endsPlusAssignRhs(s, j)) return null;
  ctx.needs.add('addXml');
  return { code: xml.code, end: j };
}

function readOperator(s, i, expect) {
  const two = s.slice(i, i + 4);
  const ops = [
    '>>>=', '>>=', '<<=', '===', '!==', '>>>', '**=', '&&=', '||=', '??=',
    '==', '!=', '<=', '>=', '<<', '>>', '&&', '||', '??', '+=', '-=', '*=',
    '/=', '%=', '&=', '|=', '^=', '=>', '**', '++', '--'
  ];
  for (const op of ops) {
    if (two.startsWith(op) || s.startsWith(op, i)) {
      if (op === '++' || op === '--') {
        return { text: op, expect: expect === 'expr' ? 'expr' : 'binop' };
      }
      if (op === '=>' || op.endsWith('=')) return { text: op, expect: 'expr' };
      return { text: op, expect: 'expr' };
    }
  }
  const one = s[i];
  if ('+-*/%&|^~!?:='.includes(one) && !(one === '=' && s[i + 1] === '=')) {
    if ((one === '+' || one === '-') && expect === 'expr') return { text: one, expect: 'expr' };
    if (one === '!' || one === '~') return { text: one, expect: 'expr' };
    if (one === '=') return { text: one, expect: 'expr' };
    if (one === '?' || one === ':') return { text: one, expect: 'expr' };
    if ('+-*/%&|^<>'.includes(one)) return { text: one, expect: 'expr' };
  }
  if (one === ',') return { text: ',', expect: 'expr' };
  if (one === ';') return { text: ';', expect: 'expr' };
  return null;
}

function scanQuoted(s, i) {
  const q = s[i];
  let j = i + 1;
  while (j < s.length) {
    if (s[j] === '\\') {
      j += 2;
      continue;
    }
    if (s[j] === q) return j + 1;
    j++;
  }
  syntaxError('E5X: unterminated string.', s, i);
}

function scanRegex(s, i) {
  let j = i + 1;
  let klass = false;
  while (j < s.length) {
    if (s[j] === '\\') {
      j += 2;
      continue;
    }
    if (s[j] === '[') klass = true;
    else if (s[j] === ']') klass = false;
    else if (s[j] === '/' && !klass) {
      j++;
      while (j < s.length && /[a-z]/i.test(s[j])) j++;
      return j;
    } else if (s[j] === '\n') break;
    j++;
  }
  syntaxError('E5X: unterminated regular expression.', s, i);
}

function scanNumber(s, i) {
  let j = i;
  if (s[j] === '0' && (s[j + 1] === 'x' || s[j + 1] === 'X' || s[j + 1] === 'b' ||
      s[j + 1] === 'B' || s[j + 1] === 'o' || s[j + 1] === 'O')) {
    j += 2;
    while (j < s.length && /[0-9a-fA-F_]/.test(s[j])) j++;
    return j;
  }
  while (j < s.length && /[0-9_]/.test(s[j])) j++;
  if (s[j] === '.') {
    j++;
    while (j < s.length && /[0-9_]/.test(s[j])) j++;
  }
  if (s[j] === 'e' || s[j] === 'E') {
    j++;
    if (s[j] === '+' || s[j] === '-') j++;
    while (j < s.length && /[0-9_]/.test(s[j])) j++;
  }
  if (s[j] === 'n') j++;
  return j;
}

function copyTemplate(s, i, ctx) {
  let j = i + 1;
  let text = '`';
  while (j < s.length) {
    if (s[j] === '\\') {
      text += s[j] + (s[j + 1] || '');
      j += 2;
      continue;
    }
    if (s[j] === '`') {
      text += '`';
      return { text, end: j + 1 };
    }
    if (s[j] === '$' && s[j + 1] === '{') {
      const inner = scanSlice(s, j + 2, s.slice(j + 2), ctx, true);
      text += '${' + inner.code + '}';
      j = j + 2 + inner.index + 1;
      continue;
    }
    text += s[j];
    j++;
  }
  syntaxError('E5X: unterminated template.', s, i);
}

function readDescendant(s, i) {
  if (s[i] === '*') return { text: '*', end: i + 1 };
  if (s[i] === '@') {
    if (s[i + 1] === '*') return { text: '@*', end: i + 2 };
    const name = readXmlIdent(s, i + 1);
    if (!name) return null;
    return { text: '@' + name.text, end: name.end };
  }
  return readXmlIdent(s, i);
}

function readAttribute(s, i) {
  if (s[i] === '*') return { text: '*', end: i + 1 };
  return readXmlIdent(s, i);
}

function readXmlIdent(s, i) {
  if (!isIdentStart(s[i])) return null;
  let j = step(s, i);
  while (j < s.length && isIdentPart(s[j])) j = step(s, j);
  return { text: s.slice(i, j), end: j };
}

function readQualLocal(s, i) {
  let j = i;
  while (j < s.length && /[ \t]/.test(s[j])) j++;
  if (s[j] === '*') return { text: '*', end: j + 1 };
  return readXmlIdent(s, j);
}

/**
 * §12.3. Both spellings lower onto for-of over ForEach's value sequence.
 * The host loop's break, continue, and labels are not step 6.b.vi.
 * @param {string} s
 * @param {number} at index just after the word `each`
 * @param {{ needs: Set<string>, source: string, filename: string }} ctx
 * @param {number} errorAt
 */
function lowerForEach(s, at, ctx, errorAt) {
  let open = at;
  while (open < s.length && /[ \t\r\n\f]/.test(s[open])) open++;
  if (s[open] !== '(') syntaxError(FOR_EACH, s, errorAt);
  const header = readForEachHeader(s, open);
  const lhsStart = open + 1 + (header.lhs.length - header.lhs.trimStart().length);
  const exprStart = header.exprStart + (header.expr.length - header.expr.trimStart().length);
  const lhs = scanSlice(s, lhsStart, header.lhs.trim(), ctx, false).code.trim();
  const expr = scanSlice(s, exprStart, header.expr.trim(), ctx, false).code.trim();
  if (!lhs || !expr) syntaxError(FOR_EACH, s, errorAt);
  ctx.needs.add('forEachValues');
  return { code: `for (${lhs} of forEachValues(${expr}))`, end: header.end };
}

function keywordAt(s, i, word) {
  if (!s.startsWith(word, i)) return false;
  if (i > 0 && isIdentPart(s[i - 1])) return false;
  return !isIdentPart(s[i + word.length]);
}

function exprCanStart(last) {
  return last === '(' || last === '[' || last === '{' || last === ',' || last === '=' ||
    last === ':' || last === '?' || last === ';' || '+-*/%&|^~!<>'.includes(last);
}

/**
 * Split `for each (lhs in/of expr)` at the header keyword. Strings, comments,
 * templates, and nested brackets stay inside lhs or expr.
 * @param {string} s
 * @param {number} open index of the opening '('
 */
function readForEachHeader(s, open) {
  let i = open + 1;
  const stack = [{ paren: 1, bracket: 0, brace: 0, templateExpr: false }];
  let last = '(';
  let sepStart = -1;
  let sepEnd = -1;

  function finish(end) {
    if (sepStart < 0) syntaxError(FOR_EACH, s, open);
    return { lhs: s.slice(open + 1, sepStart), expr: s.slice(sepEnd, end - 1), exprStart: sepEnd, end };
  }

  while (i < s.length && stack.length) {
    const frame = stack[stack.length - 1];
    const c = s[i];

    if (frame.kind === 'string') {
      if (c === '\\') {
        i += 2;
        continue;
      }
      if (c === frame.quote) {
        stack.pop();
        last = ')';
      }
      i++;
      continue;
    }

    if (frame.kind === 'template') {
      if (c === '\\') {
        i += 2;
        continue;
      }
      if (c === '`') {
        stack.pop();
        last = ')';
        i++;
        continue;
      }
      if (c === '$' && s[i + 1] === '{') {
        stack.push({ kind: 'code', paren: 0, bracket: 0, brace: 1, templateExpr: true });
        last = '{';
        i += 2;
        continue;
      }
      i++;
      continue;
    }

    if (c === '/' && s[i + 1] === '/') {
      const nl = s.indexOf('\n', i);
      i = nl < 0 ? s.length : nl;
      continue;
    }
    if (c === '/' && s[i + 1] === '*') {
      const end = s.indexOf('*/', i + 2);
      if (end < 0) syntaxError('E5X: unterminated comment.', s, i);
      i = end + 2;
      continue;
    }
    if (c === '\'' || c === '"') {
      stack.push({ kind: 'string', quote: c });
      i++;
      continue;
    }
    if (c === '`') {
      stack.push({ kind: 'template' });
      i++;
      continue;
    }
    if (c === '/' && exprCanStart(last)) {
      const end = scanRegex(s, i);
      i = end;
      last = ')';
      continue;
    }

    if (c === '(') frame.paren++;
    else if (c === '[') frame.bracket++;
    else if (c === '{') frame.brace++;
    else if (c === ')') {
      frame.paren--;
      if (frame.paren === 0 && frame.bracket === 0 && frame.brace === 0 &&
          !frame.templateExpr && stack.length === 1) {
        return finish(i + 1);
      }
    } else if (c === ']') {
      if (frame.bracket > 0) frame.bracket--;
    } else if (c === '}') {
      if (frame.brace > 0) frame.brace--;
      if (frame.templateExpr && frame.brace === 0 && frame.paren === 0 && frame.bracket === 0) {
        stack.pop();
        last = ')';
        i++;
        continue;
      }
    } else if (
      stack.length === 1 && frame.paren === 1 && frame.bracket === 0 && frame.brace === 0 &&
      sepStart < 0 && last !== '.' && (keywordAt(s, i, 'in') || keywordAt(s, i, 'of'))
    ) {
      const word = keywordAt(s, i, 'in') ? 'in' : 'of';
      sepStart = i;
      sepEnd = i + word.length;
      last = '(';
      i = sepEnd;
      continue;
    }

    if (!/[ \t\r\n\f]/.test(c)) last = c;
    i++;
  }
  syntaxError(FOR_EACH, s, open);
}

function matchParen(s, i) {
  if (s[i] !== '(') syntaxError('E5X: expected "(".', s, i);
  let depth = 0;
  let quote = null;
  for (let j = i; j < s.length; j++) {
    const c = s[j];
    if (quote) {
      if (c === '\\') {
        j++;
        continue;
      }
      if (c === quote) quote = null;
      continue;
    }
    if (c === '"' || c === '\'' || c === '`') {
      quote = c;
      continue;
    }
    if (c === '(') depth++;
    else if (c === ')') {
      depth--;
      if (depth === 0) return j + 1;
    }
  }
  syntaxError('E5X: unclosed filter.', s, i);
}

/**
 * §12.1 default xml namespace = Expression → XML.setDefaultNamespace.
 * The call writes the innermost carrying frame. A function that contains
 * the statement already pushed that frame.
 */
function tryDefaultNamespace(s, at, ctx) {
  if (!s.startsWith('default', at)) return null;
  let j = at + 'default'.length;
  if (isIdentPart(s[j])) return null;
  j = skipSpaces(s, j);
  if (!wordHere(s, j, 'xml')) return null;
  j = skipSpaces(s, j + 3);
  if (!wordHere(s, j, 'namespace')) return null;
  j = skipSpaces(s, j + 'namespace'.length);
  if (s[j] !== '=') return null;
  j = skipSpaces(s, j + 1);
  const bounded = readExprSource(s, j);
  const rewritten = scanSlice(s, j, bounded.text, ctx, false);
  ctx.needs.add('XML');
  return { code: `XML.setDefaultNamespace(${rewritten.code.trim()})`, end: bounded.end };
}

function skipSpaces(s, i) {
  let j = i;
  while (j < s.length && /[ \t\r\n]/.test(s[j])) j++;
  return j;
}

function wordHere(s, i, word) {
  return s.startsWith(word, i) && !isIdentPart(s[i + word.length]);
}

function readExprSource(s, i) {
  let j = i;
  let depth = 0;
  let quote = null;
  let escaped = false;
  while (j < s.length) {
    const c = s[j];
    if (quote) {
      if (escaped) {
        escaped = false;
        j++;
        continue;
      }
      if (c === '\\') {
        escaped = true;
        j++;
        continue;
      }
      if (c === quote) quote = null;
      j++;
      continue;
    }
    if (c === '"' || c === '\'' || c === '`') {
      quote = c;
      j++;
      continue;
    }
    if (c === '/' && s[j + 1] === '/') {
      const nl = s.indexOf('\n', j);
      j = nl < 0 ? s.length : nl;
      continue;
    }
    if (c === '(' || c === '[' || c === '{') depth++;
    else if (c === ')' || c === ']' || c === '}') {
      if (depth === 0) break;
      depth--;
    } else if (depth === 0 && (c === ';' || c === '\n' || c === ',')) {
      break;
    }
    j++;
  }
  return { text: s.slice(i, j), end: j };
}

function tryXml(s, i, ctx) {
  if (s[i] !== '<') return null;
  if (s.startsWith('<>', i)) {
    const frag = parseFragment(s, i, ctx);
    ctx.needs.add('xmlList');
    return frag;
  }
  if (isNameStart(s[i + 1])) {
    const el = parseElement(s, i, ctx);
    ctx.needs.add('xml');
    return el;
  }
  return null;
}

function readXmlName(s, i) {
  if (!isNameStart(s[i])) return null;
  let j = step(s, i);
  while (j < s.length && isNameChar(s[j])) j = step(s, j);
  return { name: s.slice(i, j), end: j };
}

function parseHole(s, i, ctx) {
  if (s[i] !== '{') syntaxError('E5X: a hole starts with "{".', s, i);
  let depth = 0;
  let quote = null;
  let j = i;
  while (j < s.length) {
    const c = s[j];
    if (quote) {
      if (c === '\\') {
        j += 2;
        continue;
      }
      if (c === quote) quote = null;
      j++;
      continue;
    }
    if (c === '"' || c === '\'' || c === '`') {
      quote = c;
      j++;
      continue;
    }
    if (c === '{') depth++;
    else if (c === '}') {
      depth--;
      if (depth === 0) {
        const inner = s.slice(i + 1, j);
        const rewritten = scanSlice(s, i + 1, inner, ctx, false);
        return { code: rewritten.code.trim(), end: j + 1 };
      }
    }
    j++;
  }
  syntaxError('E5X: unclosed hole. Holes use balanced braces.', s, i);
}

function skipXmlWs(s, i) {
  let j = i;
  while (j < s.length && (s[j] === ' ' || s[j] === '\t' || s[j] === '\n' || s[j] === '\r')) j++;
  return j;
}

function scanXmlQuoted(s, i) {
  const q = s[i];
  let j = i + 1;
  while (j < s.length) {
    if (s[j] === q) return j + 1;
    j++;
  }
  syntaxError('E5X: unclosed attribute value.', s, i);
}

function scanMarkup(s, i) {
  if (s.startsWith('<!--', i)) {
    const end = s.indexOf('-->', i + 4);
    if (end < 0) syntaxError('E5X: unclosed comment in an XML literal.', s, i);
    return end + 3;
  }
  if (s.startsWith('<![CDATA[', i)) {
    const end = s.indexOf(']]>', i + 9);
    if (end < 0) syntaxError('E5X: unclosed CDATA in an XML literal.', s, i);
    return end + 3;
  }
  if (s.startsWith('<?', i)) {
    const end = s.indexOf('?>', i + 2);
    if (end < 0) syntaxError('E5X: unclosed processing instruction in an XML literal.', s, i);
    return end + 2;
  }
  return null;
}

/**
 * §11.1.4 XMLInitialiser. Holes stay `${…}` in the Phase 1 template.
 * Static text is the source between holes. An attribute hole is unquoted.
 */
function parseElement(s, i, ctx) {
  const parts = [];
  let cursor = i;
  function flush(to) {
    if (to > cursor) parts.push({ type: 'static', text: s.slice(cursor, to) });
    cursor = to;
  }
  function takeHole(at) {
    const hole = parseHole(s, at, ctx);
    flush(at);
    parts.push({ type: 'hole', code: hole.code });
    cursor = hole.end;
    return hole.end;
  }

  if (s[i] !== '<') return null;
  const name = readXmlName(s, i + 1);
  if (!name) return null;
  let j = name.end;
  while (j < s.length) {
    j = skipXmlWs(s, j);
    if (s.startsWith('/>', j)) {
      j += 2;
      flush(j);
      return { code: emitTemplate('xml', parts), end: j, parts };
    }
    if (s[j] === '>') {
      j++;
      break;
    }
    if (s[j] === '{') {
      j = takeHole(j);
      continue;
    }
    const attr = readXmlName(s, j);
    if (!attr) syntaxError('E5X: XML literal attribute is not a name.', s, j);
    j = skipXmlWs(s, attr.end);
    if (s[j] !== '=') syntaxError('E5X: XML literal attribute has no value.', s, j);
    j = skipXmlWs(s, j + 1);
    if (s[j] === '"' || s[j] === '\'') j = scanXmlQuoted(s, j);
    else if (s[j] === '{') j = takeHole(j);
    else syntaxError('E5X: XML literal attribute value is a quote or a hole.', s, j);
  }
  while (j < s.length) {
    if (s[j] === '{') {
      j = takeHole(j);
      continue;
    }
    if (s.startsWith('</', j)) {
      const endName = readXmlName(s, j + 2);
      if (!endName || endName.name !== name.name) {
        syntaxError('E5X: XML literal end tag does not match.', s, j);
      }
      const close = skipXmlWs(s, endName.end);
      if (s[close] !== '>') syntaxError('E5X: XML literal end tag is unclosed.', s, j);
      j = close + 1;
      flush(j);
      return { code: emitTemplate('xml', parts), end: j, parts };
    }
    const markup = scanMarkup(s, j);
    if (markup !== null) {
      j = markup;
      continue;
    }
    if (s[j] === '<' && isNameStart(s[j + 1])) {
      const child = parseElement(s, j, ctx);
      flush(j);
      parts.push(...child.parts);
      j = child.end;
      cursor = j;
      continue;
    }
    j++;
  }
  syntaxError('E5X: XML literal is unclosed.', s, i);
}

/**
 * §11.1.5 XMLListInitialiser. The source form stays `<>…</>`.
 */
function parseFragment(s, i, ctx) {
  if (!s.startsWith('<>', i)) return null;
  const parts = [{ type: 'static', text: '<>' }];
  let j = i + 2;
  let cursor = j;
  function flush(to) {
    if (to > cursor) parts.push({ type: 'static', text: s.slice(cursor, to) });
    cursor = to;
  }
  while (j < s.length) {
    if (s.startsWith('</>', j)) {
      flush(j);
      parts.push({ type: 'static', text: '</>' });
      return { code: emitTemplate('xmlList', parts), end: j + 3, parts };
    }
    if (s[j] === '{') {
      const hole = parseHole(s, j, ctx);
      flush(j);
      parts.push({ type: 'hole', code: hole.code });
      j = hole.end;
      cursor = j;
      continue;
    }
    const markup = scanMarkup(s, j);
    if (markup !== null) {
      j = markup;
      continue;
    }
    if (s[j] === '<' && isNameStart(s[j + 1])) {
      const child = parseElement(s, j, ctx);
      flush(j);
      parts.push(...child.parts);
      j = child.end;
      cursor = j;
      continue;
    }
    j++;
  }
  syntaxError('E5X: XMLList literal is unclosed. The form is <>…</>.', s, i);
}

/**
 * Lightweight, zero-dependency syntax highlighters for E5X, compiled JS, and
 * serialized XML output.
 *
 * Every function returns HTML-escaped markup using semantic `.tok-*` span
 * classes styled in `styles.css`.
 */

const JS_KEYWORDS = new Set([
  'async', 'await', 'break', 'case', 'catch', 'class', 'const', 'continue',
  'debugger', 'default', 'delete', 'do', 'else', 'export', 'extends',
  'finally', 'for', 'from', 'function', 'if', 'import', 'in', 'instanceof',
  'let', 'new', 'of', 'return', 'static', 'super', 'switch', 'this', 'throw',
  'try', 'typeof', 'var', 'void', 'while', 'with', 'yield'
]);

const LITERAL_KEYWORDS = new Set(['true', 'false', 'null', 'undefined', 'NaN', 'Infinity']);

const E5X_BUILTINS = new Set([
  'XML', 'XMLList', 'QName', 'Namespace', 'NoNamespace',
  'xml', 'xmlList', 'forEachValues', 'addXml'
]);

const OPERAND_KEYWORDS = new Set([
  'return', 'throw', 'case', 'else', 'do', 'typeof', 'void', 'delete',
  'await', 'yield'
]);

export function escapeHtml(str) {
  return str
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

function span(cls, text) {
  return `<span class="tok-${cls}">${escapeHtml(text)}</span>`;
}

function isIdentStart(ch) {
  return Boolean(ch) && /[A-Za-z_$]/.test(ch);
}

function isIdentPart(ch) {
  return Boolean(ch) && /[A-Za-z0-9_$]/.test(ch);
}

function isXmlNameStart(ch) {
  return Boolean(ch) && /[A-Za-z_:]/.test(ch);
}

function isXmlNameChar(ch) {
  return Boolean(ch) && /[A-Za-z0-9_.:-]/.test(ch);
}

function scanQuoted(s, i, quote) {
  let j = i + 1;
  while (j < s.length) {
    if (s[j] === '\\') {
      j += 2;
      continue;
    }
    if (s[j] === quote) return j + 1;
    if (s[j] === '\n' && quote !== '`') return j;
    j++;
  }
  return s.length;
}

function highlightXmlFragment(s, start, isE5x) {
  let i = start;
  let out = '';
  const stack = [];

  if (s.startsWith('<>', i)) {
    out += span('xml-punct', '<>');
    stack.push('');
    i += 2;
  }

  while (i < s.length) {
    if (s.startsWith('</>', i) && stack.length > 0 && stack[stack.length - 1] === '') {
      out += span('xml-punct', '</>');
      stack.pop();
      i += 3;
      if (stack.length === 0) return { html: out, end: i };
      continue;
    }

    if (isE5x && s[i] === '{') {
      out += span('e4x-punct', '{');
      const inner = highlightCodeRegion(s, i + 1, true, true);
      out += inner.html;
      i = inner.end;
      if (s[i] === '}') {
        out += span('e4x-punct', '}');
        i++;
      }
      continue;
    }

    if (s.startsWith('<!--', i)) {
      const close = s.indexOf('-->', i + 4);
      const end = close < 0 ? s.length : close + 3;
      out += span('comment', s.slice(i, end));
      i = end;
      continue;
    }

    if (s.startsWith('<![CDATA[', i)) {
      const close = s.indexOf(']]>', i + 9);
      const end = close < 0 ? s.length : close + 3;
      out += span('string', s.slice(i, end));
      i = end;
      continue;
    }

    if (s.startsWith('<?', i)) {
      const close = s.indexOf('?>', i + 2);
      const end = close < 0 ? s.length : close + 2;
      out += span('comment', s.slice(i, end));
      i = end;
      continue;
    }

    if (s.startsWith('</', i) && isXmlNameStart(s[i + 2])) {
      let j = i + 2;
      while (j < s.length && isXmlNameChar(s[j])) j++;
      const tagName = s.slice(i + 2, j);
      let close = j;
      while (close < s.length && /\s/.test(s[close])) close++;
      const hasGt = s[close] === '>';
      out += span('xml-punct', '</') + span('xml-tag', tagName) + escapeHtml(s.slice(j, close));
      if (hasGt) {
        out += span('xml-punct', '>');
        i = close + 1;
      } else {
        i = close;
      }
      if (stack.length > 0 && stack[stack.length - 1] === tagName) {
        stack.pop();
      } else if (stack.length > 0) {
        const idx = stack.lastIndexOf(tagName);
        if (idx >= 0) stack.splice(idx);
      }
      if (stack.length === 0) return { html: out, end: i };
      continue;
    }

    if (s[i] === '<' && isXmlNameStart(s[i + 1])) {
      let j = i + 1;
      while (j < s.length && isXmlNameChar(s[j])) j++;
      const tagName = s.slice(i + 1, j);
      out += span('xml-punct', '<') + span('xml-tag', tagName);
      i = j;

      let selfClosing = false;
      while (i < s.length) {
        if (/\s/.test(s[i])) {
          const wsStart = i;
          while (i < s.length && /\s/.test(s[i])) i++;
          out += escapeHtml(s.slice(wsStart, i));
          continue;
        }
        if (s.startsWith('/>', i)) {
          out += span('xml-punct', '/>');
          i += 2;
          selfClosing = true;
          break;
        }
        if (s[i] === '>') {
          out += span('xml-punct', '>');
          i++;
          break;
        }
        if (isE5x && s[i] === '{') {
          out += span('e4x-punct', '{');
          const inner = highlightCodeRegion(s, i + 1, true, true);
          out += inner.html;
          i = inner.end;
          if (s[i] === '}') {
            out += span('e4x-punct', '}');
            i++;
          }
          continue;
        }
        if (isXmlNameStart(s[i])) {
          const attrStart = i;
          while (i < s.length && isXmlNameChar(s[i])) i++;
          out += span('xml-attr', s.slice(attrStart, i));
          while (i < s.length && /\s/.test(s[i])) {
            out += escapeHtml(s[i]);
            i++;
          }
          if (s[i] === '=') {
            out += span('xml-punct', '=');
            i++;
            while (i < s.length && /\s/.test(s[i])) {
              out += escapeHtml(s[i]);
              i++;
            }
            if (s[i] === '"' || s[i] === "'") {
              const q = s[i];
              const qEnd = s.indexOf(q, i + 1);
              const end = qEnd < 0 ? s.length : qEnd + 1;
              out += span('string', s.slice(i, end));
              i = end;
            } else if (isE5x && s[i] === '{') {
              out += span('e4x-punct', '{');
              const inner = highlightCodeRegion(s, i + 1, true, true);
              out += inner.html;
              i = inner.end;
              if (s[i] === '}') {
                out += span('e4x-punct', '}');
                i++;
              }
            }
          }
          continue;
        }
        out += escapeHtml(s[i]);
        i++;
      }

      if (!selfClosing) {
        stack.push(tagName);
      }
      if (stack.length === 0) return { html: out, end: i };
      continue;
    }

    let next = i + 1;
    while (next < s.length && s[next] !== '<' && (!isE5x || s[next] !== '{')) {
      next++;
    }
    out += escapeHtml(s.slice(i, next));
    i = next;
  }

  return { html: out, end: i };
}

function highlightCodeRegion(s, start, isE5x, stopAtBrace) {
  let i = start;
  let out = '';
  let expectExpr = true;
  let braceDepth = 0;

  while (i < s.length) {
    const ch = s[i];

    if (stopAtBrace) {
      if (ch === '{') {
        braceDepth++;
        out += escapeHtml(ch);
        expectExpr = true;
        i++;
        continue;
      }
      if (ch === '}') {
        if (braceDepth === 0) {
          return { html: out, end: i };
        }
        braceDepth--;
        out += escapeHtml(ch);
        expectExpr = false;
        i++;
        continue;
      }
    }

    if (/\s/.test(ch)) {
      const wsStart = i;
      while (i < s.length && /\s/.test(s[i])) i++;
      out += escapeHtml(s.slice(wsStart, i));
      continue;
    }

    if (s.startsWith('//', i)) {
      const nl = s.indexOf('\n', i + 2);
      const end = nl < 0 ? s.length : nl;
      out += span('comment', s.slice(i, end));
      i = end;
      continue;
    }

    if (s.startsWith('/*', i)) {
      const close = s.indexOf('*/', i + 2);
      const end = close < 0 ? s.length : close + 2;
      out += span('comment', s.slice(i, end));
      i = end;
      continue;
    }

    if (ch === "'" || ch === '"' || ch === '`') {
      const end = scanQuoted(s, i, ch);
      out += span('string', s.slice(i, end));
      expectExpr = false;
      i = end;
      continue;
    }

    if (isE5x && expectExpr && (s.startsWith('<>', i) || (ch === '<' && isXmlNameStart(s[i + 1])))) {
      const xmlRes = highlightXmlFragment(s, i, true);
      out += xmlRes.html;
      expectExpr = false;
      i = xmlRes.end;
      continue;
    }

    if (isE5x && s.startsWith('.@', i)) {
      out += span('e4x-punct', '.@');
      expectExpr = false;
      i += 2;
      continue;
    }

    if (isE5x && ch === '@') {
      out += span('e4x-punct', '@');
      expectExpr = false;
      i += 1;
      continue;
    }

    if (isE5x && s.startsWith('..', i) && s[i + 2] !== '.') {
      out += span('e4x-punct', '..');
      expectExpr = false;
      i += 2;
      continue;
    }

    if (isE5x && s.startsWith('::', i)) {
      out += span('e4x-punct', '::');
      expectExpr = false;
      i += 2;
      continue;
    }

    if (isE5x && s.startsWith('.(', i)) {
      out += span('e4x-punct', '.(');
      expectExpr = true;
      i += 2;
      continue;
    }

    if (/[0-9]/.test(ch)) {
      let j = i + 1;
      while (j < s.length && /[0-9a-fA-FxXoObB._eE]/.test(s[j])) j++;
      out += span('number', s.slice(i, j));
      expectExpr = false;
      i = j;
      continue;
    }

    if (isIdentStart(ch)) {
      if (isE5x && /^default[ \t]+xml[ \t]+namespace\b/.test(s.slice(i))) {
        const match = s.slice(i).match(/^default[ \t]+xml[ \t]+namespace\b/);
        out += span('e4x-keyword', match[0]);
        expectExpr = true;
        i += match[0].length;
        continue;
      }
      if (isE5x && /^for[ \t]+each\b/.test(s.slice(i))) {
        const match = s.slice(i).match(/^for[ \t]+each\b/);
        out += span('e4x-keyword', match[0]);
        expectExpr = true;
        i += match[0].length;
        continue;
      }

      let j = i + 1;
      while (j < s.length && isIdentPart(s[j])) j++;
      const word = s.slice(i, j);
      if (JS_KEYWORDS.has(word)) {
        out += span('keyword', word);
        expectExpr = OPERAND_KEYWORDS.has(word);
      } else if (LITERAL_KEYWORDS.has(word)) {
        out += span('literal', word);
        expectExpr = false;
      } else if (E5X_BUILTINS.has(word)) {
        out += span('builtin', word);
        expectExpr = false;
      } else {
        out += escapeHtml(word);
        expectExpr = false;
      }
      i = j;
      continue;
    }

    out += escapeHtml(ch);
    expectExpr = '([{:;,=?+-*/%&|^!~<>'.includes(ch);
    i++;
  }

  return { html: out, end: i };
}

/**
 * Highlight E5X (`*.e5x.js`) source code.
 *
 * @param {string} source
 * @returns {string}
 */
export function highlightE5x(source) {
  return highlightCodeRegion(source, 0, true, false).html;
}

/**
 * Highlight lowered standard JavaScript output.
 *
 * @param {string} source
 * @returns {string}
 */
export function highlightJs(source) {
  return highlightCodeRegion(source, 0, false, false).html;
}

/**
 * Highlight serialized XML / XMLList output.
 *
 * @param {string} xmlSource
 * @returns {string}
 */
export function highlightXml(xmlSource) {
  let i = 0;
  let out = '';
  while (i < xmlSource.length) {
    if (xmlSource[i] === '<') {
      const frag = highlightXmlFragment(xmlSource, i, false);
      out += frag.html;
      if (frag.end <= i) {
        out += escapeHtml(xmlSource[i]);
        i++;
      } else {
        i = frag.end;
      }
    } else {
      const next = xmlSource.indexOf('<', i);
      const end = next < 0 ? xmlSource.length : next;
      out += escapeHtml(xmlSource.slice(i, end));
      i = end;
    }
  }
  return out;
}

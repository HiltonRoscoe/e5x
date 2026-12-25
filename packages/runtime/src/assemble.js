'use strict';

// Assemble an XML or XMLList initialiser from a source string and
// already-evaluated holes. A backslash is not an escape. A hole is "{...}"
// with balanced braces, and the text inside the braces is ignored.
// Callers that start from a JavaScript tagged template rebuild that source
// by joining the raw parts with "{}".

const FAIL = { ok: false };
const { isNameStart, isNameChar, isXmlWhitespaceChar: isS } = require('./symbols');
const { toXMLString: serialiseNode } = require('./Serialise');
const { escapeElementValue, escapeAttributeValue, toXMLStringSpec } = require('./specstring');

const COMPACT_OPTS = Object.freeze({ prettyPrinting: false, prettyIndent: 0 });

function serialiseHoleNode(node) {
  try {
    return toXMLStringSpec(node, [], 0, COMPACT_OPTS);
  } catch {
    return serialiseNode(node);
  }
}

function isChar(cp) {
  const n = cp.codePointAt(0);
  return n === 0x9 || n === 0xA || n === 0xD ||
    (n >= 0x20 && n <= 0xD7FF) ||
    (n >= 0xE000 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0x10FFFF);
}

function startsWith(cps, i, lit) {
  if (i + lit.length > cps.length) return false;
  for (let k = 0; k < lit.length; k++) {
    if (cps[i + k] !== lit[k]) return false;
  }
  return true;
}

function slice(cps, i, j) {
  return cps.slice(i, j).join('');
}

function ok(text, next, used) {
  return { ok: true, text, next, used };
}

function scanWsEnd(cps, i) {
  let j = i;
  while (j < cps.length && isS(cps[j])) j++;
  return j;
}

function scanTextEnd(cps, i) {
  let j = i;
  while (j < cps.length && cps[j] !== '{' && cps[j] !== '<' && isChar(cps[j])) j++;
  return j;
}

function scanQuoted(cps, i, quote) {
  let j = i;
  while (j < cps.length) {
    if (cps[j] === quote) return j + 1;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function scanBalanced(cps, i, depth) {
  let j = i;
  let d = depth;
  while (j < cps.length) {
    if (cps[j] === '{') d++;
    else if (cps[j] === '}') {
      if (d === 1) return j + 1;
      if (d > 1) d--;
      else return null;
    }
    j++;
  }
  return null;
}

function parseXmlName(cps, i) {
  if (i >= cps.length || !isNameStart(cps[i])) return null;
  let j = i + 1;
  while (j < cps.length && isNameChar(cps[j])) j++;
  return { name: slice(cps, i, j), next: j };
}

function isXmlTarget(target) {
  return target.length === 3 &&
    (target[0] === 'x' || target[0] === 'X') &&
    (target[1] === 'm' || target[1] === 'M') &&
    (target[2] === 'l' || target[2] === 'L');
}

function parseComment(cps, i) {
  if (!startsWith(cps, i, '<!--')) return null;
  let j = i + 4;
  while (j < cps.length) {
    if (startsWith(cps, j, '-->')) return j + 3;
    if (startsWith(cps, j, '--')) return null;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function parseCData(cps, i) {
  if (!startsWith(cps, i, '<![CDATA[')) return null;
  let j = i + 9;
  while (j < cps.length) {
    if (startsWith(cps, j, ']]>')) return j + 3;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function parsePI(cps, i) {
  if (!startsWith(cps, i, '<?')) return null;
  const name = parseXmlName(cps, i + 2);
  if (!name || isXmlTarget(name.name)) return null;
  if (startsWith(cps, name.next, '?>')) return name.next + 2;
  if (name.next < cps.length && isS(cps[name.next])) {
    let j = scanWsEnd(cps, name.next);
    while (j < cps.length) {
      if (startsWith(cps, j, '?>')) return j + 2;
      if (!isChar(cps[j])) return null;
      j++;
    }
  }
  return null;
}

function markupRaw(cps, i) {
  let next = null;
  if (startsWith(cps, i, '<!--')) next = parseComment(cps, i);
  else if (startsWith(cps, i, '<![CDATA[')) next = parseCData(cps, i);
  else if (startsWith(cps, i, '<?')) next = parsePI(cps, i);
  if (next === null) return null;
  return { text: slice(cps, i, next), next };
}

function markupPrefix(cps, i) {
  return startsWith(cps, i, '<!--') ||
    startsWith(cps, i, '<![CDATA[') ||
    startsWith(cps, i, '<?');
}

function holeToString(hole) {
  if (typeof hole === 'string') return hole;
  if (hole && typeof hole.toString === 'function' && (hole.domNode || hole.toArray)) {
    return hole.toString();
  }
  return null;
}

function holeToXMLString(hole) {
  if (typeof hole === 'string') return escapeElementValue(hole);
  if (hole && typeof hole.toArray === 'function') {
    return hole.toArray().map((item) => serialiseHoleNode(item.domNode)).join('');
  }
  if (hole && hole.domNode) return serialiseHoleNode(hole.domNode);
  return null;
}

function holePiece(hole, mode) {
  if (mode === 'content') {
    const text = holeToXMLString(hole);
    if (text === null) return null;
    return text;
  }
  const text = holeToString(hole);
  if (text === null) return null;
  if (mode === 'attr') return '"' + escapeAttributeValue(text) + '"';
  if (mode === 'spread') return ' ' + text;
  return text;
}

function useHole(cps, i, holes, h, mode) {
  if (h >= holes.length || cps[i] !== '{') return FAIL;
  const next = scanBalanced(cps, i + 1, 1);
  if (next === null) return FAIL;
  const text = holePiece(holes[h], mode);
  if (text === null) return FAIL;
  return ok(text, next, h + 1);
}

function assembleAttributes(cps, i, holes, h) {
  const parts = [];
  let pos = i;
  let used = h;
  while (true) {
    const j = scanWsEnd(cps, pos);
    if (j === pos || j === cps.length) return ok(parts.join(''), pos, used);
    if (cps[j] === '{') {
      const spread = useHole(cps, j, holes, used, 'spread');
      if (!spread.ok) return FAIL;
      parts.push(spread.text);
      return ok(parts.join(''), spread.next, spread.used);
    }
    if (!isNameStart(cps[j])) return ok(parts.join(''), pos, used);
    const name = parseXmlName(cps, j);
    if (!name) return FAIL;
    const eqAt = scanWsEnd(cps, name.next);
    if (eqAt === cps.length || cps[eqAt] !== '=') return FAIL;
    const valAt = scanWsEnd(cps, eqAt + 1);
    if (valAt === cps.length) return FAIL;
    if (cps[valAt] === '{') {
      const hole = useHole(cps, valAt, holes, used, 'attr');
      if (!hole.ok) return FAIL;
      parts.push(' ' + name.name + '=' + hole.text);
      pos = hole.next;
      used = hole.used;
      continue;
    }
    if (cps[valAt] === '"' || cps[valAt] === "'") {
      const next = scanQuoted(cps, valAt + 1, cps[valAt]);
      if (next === null) return FAIL;
      parts.push(' ' + name.name + '=' + slice(cps, valAt, next));
      pos = next;
      continue;
    }
    return FAIL;
  }
}

function assembleTagName(cps, i, holes, h) {
  if (i < cps.length && cps[i] === '{') return useHole(cps, i, holes, h, 'tag');
  const name = parseXmlName(cps, i);
  if (!name) return FAIL;
  return ok(name.name, name.next, h);
}

function assembleTagContent(cps, i, holes, h) {
  const name = assembleTagName(cps, i, holes, h);
  if (!name.ok) return FAIL;
  const attrs = assembleAttributes(cps, name.next, holes, name.used);
  if (!attrs.ok) return FAIL;
  return { ok: true, openName: name.text, text: name.text + attrs.text, next: attrs.next, used: attrs.used };
}

function assembleContent(cps, i, holes, h) {
  const parts = [];
  let pos = i;
  let used = h;
  while (pos < cps.length) {
    if (cps[pos] === '{') {
      const hole = useHole(cps, pos, holes, used, 'content');
      if (!hole.ok) return FAIL;
      parts.push(hole.text);
      pos = hole.next;
      used = hole.used;
      continue;
    }
    if (cps[pos] !== '<') {
      if (!isChar(cps[pos])) return FAIL;
      const j = scanTextEnd(cps, pos);
      if (j === pos) return FAIL;
      parts.push(slice(cps, pos, j));
      pos = j;
      continue;
    }
    if (startsWith(cps, pos, '</')) return ok(parts.join(''), pos, used);
    if (markupPrefix(cps, pos)) {
      const raw = markupRaw(cps, pos);
      if (!raw) return FAIL;
      parts.push(raw.text);
      pos = raw.next;
      continue;
    }
    if (pos + 1 < cps.length && (cps[pos + 1] === '?' || cps[pos + 1] === '!')) return FAIL;
    const elem = assembleElementAt(cps, pos, holes, used);
    if (!elem.ok) return FAIL;
    parts.push(elem.text);
    pos = elem.next;
    used = elem.used;
  }
  return ok(parts.join(''), pos, used);
}

function assembleElementAt(cps, i, holes, h) {
  if (i === cps.length || cps[i] !== '<') return FAIL;
  if (startsWith(cps, i, '</')) return FAIL;
  if (i + 1 < cps.length && (cps[i + 1] === '?' || cps[i + 1] === '!')) return FAIL;
  const tag = assembleTagContent(cps, i + 1, holes, h);
  if (!tag.ok) return FAIL;
  const k = scanWsEnd(cps, tag.next);
  if (startsWith(cps, k, '/>')) return ok('<' + tag.text + '/>', k + 2, tag.used);
  if (k < cps.length && cps[k] === '>') {
    const content = assembleContent(cps, k + 1, holes, tag.used);
    if (!content.ok || !startsWith(cps, content.next, '</')) return FAIL;
    const endName = assembleTagName(cps, content.next + 2, holes, content.used);
    if (!endName.ok) return FAIL;
    if (endName.text !== tag.openName) return FAIL;
    const f = scanWsEnd(cps, endName.next);
    if (f < cps.length && cps[f] === '>') {
      return ok(
        '<' + tag.text + '>' + content.text + '</' + endName.text + '>',
        f + 1,
        endName.used
      );
    }
  }
  return FAIL;
}

function finishAsm(cps, holes, result) {
  if (!result.ok) return FAIL;
  if (result.next !== cps.length || result.used !== holes.length) return FAIL;
  return result;
}

/**
 * @ecma357 §11.1.4 XML initialiser
 * @proof dafny/Initialiser.dfy#AssembleXml
 * @proof-status proven
 * @oracle-test oracle/test/toxml-spec.test.js
 * @param {string} source — initialiser text, holes written as balanced "{...}"
 * @param {Array<string|object>} holes — already-evaluated hole values, in order
 * @returns {string|null} assembled markup, or null when the grammar rejects it
 */
function assembleXml(source, holes) {
  const cps = Array.from(source);
  if (cps.length === 0) return null;
  if (markupPrefix(cps, 0)) {
    const raw = markupRaw(cps, 0);
    if (!raw || raw.next !== cps.length || holes.length !== 0) return null;
    return raw.text;
  }
  const result = finishAsm(cps, holes, assembleElementAt(cps, 0, holes, 0));
  return result.ok ? result.text : null;
}

/**
 * @ecma357 §11.1.5 XMLList initialiser
 * @proof dafny/Initialiser.dfy#AssembleXmlList
 * @proof-status proven
 * @oracle-test oracle/test/toxml-spec.test.js
 * @param {string} source
 * @param {Array<string|object>} holes
 * @returns {string|null}
 */
function assembleXmlList(source, holes) {
  const cps = Array.from(source);
  if (!startsWith(cps, 0, '<>')) return null;
  const content = assembleContent(cps, 2, holes, 0);
  if (!content.ok || !startsWith(cps, content.next, '</>')) return null;
  if (content.next + 3 !== cps.length || content.used !== holes.length) return null;
  return content.text;
}

module.exports = { assembleXml, assembleXmlList };

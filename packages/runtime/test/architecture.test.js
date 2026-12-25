'use strict';

/**
 * Architectural & spec-compliance regression tests for @e5x/runtime:
 *   - Acyclic module graph (0 circular require() cycles)
 *   - Immutable DOM_NODE_KIND and VALID_NODE_KINDS
 *   - Namespace.prototype.toString() (§13.2.4.2)
 *   - Proxy traps: has (`in`), ownKeys (`Object.keys`), getOwnPropertyDescriptor,
 *     and bound-method caching
 *   - Iterative assembleXml / assembleXmlList (large literals without stack overflow)
 *     and mismatched closing-tag rejection
 *   - Dual CJS / ESM `@e5x/runtime/node` shared DOM host
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { pathToFileURL } = require('node:url');

const runtime = require('../src/node');
const { assembleXml, assembleXmlList } = require('../src/assemble');
const {
  XML, XMLList, Namespace, DOM_NODE_KIND, VALID_NODE_KINDS, xml, createElement
} = runtime;

describe('Runtime module graph hygiene', () => {
  it('has zero circular require() cycles across packages/runtime/src/', () => {
    const srcDir = path.join(__dirname, '..', 'src');
    const files = fs.readdirSync(srcDir).filter(f => f.endsWith('.js')).sort();
    const adj = new Map();
    for (const f of files) {
      const text = fs.readFileSync(path.join(srcDir, f), 'utf8');
      const deps = new Set();
      for (const m of text.matchAll(/require\(['"]\.\/([^'"]+)['"]\)/g)) {
        deps.add(m[1].endsWith('.js') ? m[1] : m[1] + '.js');
      }
      adj.set(f, [...deps]);
    }
    const state = new Map();
    const cycles = [];
    function dfs(u, stack) {
      state.set(u, 1);
      stack.push(u);
      for (const v of adj.get(u) || []) {
        if (state.get(v) === 1) cycles.push(stack.slice(stack.indexOf(v)).concat(v));
        else if (!state.get(v)) dfs(v, stack);
      }
      stack.pop();
      state.set(u, 2);
    }
    for (const f of files) if (!state.get(f)) dfs(f, []);
    assert.deepStrictEqual(cycles, [], `Unexpected require() cycles: ${JSON.stringify(cycles)}`);
  });
});

describe('Frozen collections and Namespace.prototype.toString()', () => {
  it('DOM_NODE_KIND and VALID_NODE_KINDS are frozen and reject mutation', () => {
    assert.strictEqual(Object.isFrozen(DOM_NODE_KIND), true);
    assert.strictEqual(Object.isFrozen(VALID_NODE_KINDS), true);
    assert.strictEqual(DOM_NODE_KIND.get(1), 'element');
    assert.strictEqual(VALID_NODE_KINDS.has('element'), true);
    assert.throws(() => DOM_NODE_KIND.set(99, 'bad'), TypeError);
    assert.throws(() => DOM_NODE_KIND.delete(1), TypeError);
    assert.throws(() => DOM_NODE_KIND.clear(), TypeError);
    assert.throws(() => VALID_NODE_KINDS.add('bogus'), TypeError);
    assert.throws(() => VALID_NODE_KINDS.delete('element'), TypeError);
    assert.throws(() => VALID_NODE_KINDS.clear(), TypeError);
  });

  it('Namespace.prototype.toString() returns the namespace URI (§13.2.4.2)', () => {
    assert.strictEqual(new Namespace().toString(), '');
    assert.strictEqual(new Namespace('http://example.com').toString(), 'http://example.com');
    assert.strictEqual(new Namespace('ex', 'http://example.com').toString(), 'http://example.com');
    assert.strictEqual(`${new Namespace('p', 'urn:test')}`, 'urn:test');
  });
});

describe('Proxy traps (has, ownKeys, getOwnPropertyDescriptor, method caching)', () => {
  it('supports `in`, `Object.keys`, and bound-method caching on XML', () => {
    const book = xml`<book id="42"><title>E5X</title></book>`;
    assert.strictEqual('0' in book, true);
    assert.strictEqual('1' in book, false);
    assert.strictEqual('title' in book, true);
    assert.strictEqual('author' in book, false);
    assert.strictEqual('@id' in book, true);
    assert.strictEqual('@missing' in book, false);
    assert.strictEqual('children' in book, true);
    assert.strictEqual('' in book, false);

    assert.deepStrictEqual(Object.keys(book), ['0']);
    const forInKeys = [];
    for (const k in book) forInKeys.push(k);
    assert.deepStrictEqual(forInKeys, ['0']);

    const desc0 = Object.getOwnPropertyDescriptor(book, '0');
    assert.strictEqual(desc0.enumerable, true);
    assert.strictEqual(desc0.value.item(0).localName(), 'book');

    // Bound method identity is cached across accesses
    assert.strictEqual(book.children, book.children);
    assert.strictEqual(book.localName, book.localName);
  });

  it('supports `in`, `Object.keys`, and bound-method caching on XMLList', () => {
    const list = new XMLList([xml`<a id="1"/>`, xml`<b/>`]);
    assert.strictEqual('0' in list, true);
    assert.strictEqual('1' in list, true);
    assert.strictEqual('2' in list, false);
    assert.strictEqual('@id' in list, true);
    assert.strictEqual('@nope' in list, false);
    assert.strictEqual('length' in list, true);
    assert.strictEqual('' in list, false);

    assert.deepStrictEqual(Object.keys(list), ['0', '1']);
    assert.deepStrictEqual(Object.keys(new XMLList([])), []);
    const desc1 = Object.getOwnPropertyDescriptor(list, '1');
    assert.strictEqual(desc1.enumerable, true);
    assert.strictEqual(desc1.value.item(0).localName(), 'b');

    assert.strictEqual(list.length, list.length);
    assert.strictEqual(list[Symbol.iterator], list[Symbol.iterator]);
  });
});

describe('Iterative assemble.js and mismatched closing-tag rejection', () => {
  it('assembles XML with thousands of sibling elements and attributes without stack overflow', () => {
    const attrCount = 2000;
    const attrs = Array.from({ length: attrCount }, (_, i) => ` a${i}="${i}"`).join('');
    const assembledAttrs = assembleXml(`<root${attrs}/>`, []);
    assert.ok(assembledAttrs && assembledAttrs.startsWith('<root a0="0"'));

    const childCount = 5000;
    const kids = Array.from({ length: childCount }, (_, i) => `<i${i}/>`).join('');
    const assembledKids = assembleXmlList(`<>${kids}</>`, []);
    assert.ok(assembledKids && assembledKids.startsWith('<i0/>') && assembledKids.endsWith('<i4999/>'));
  });

  it('rejects mismatched open/close tags in assembleXml, assembleXmlList, and new XML()', () => {
    assert.strictEqual(assembleXml('<a></b>', []), null);
    assert.strictEqual(assembleXmlList('<><a></b></>', []), null);
    assert.strictEqual(assembleXml('<outer><inner></outer></inner>', []), null);
    assert.throws(() => new XML('<a></b>'), TypeError);
  });
});

describe('Dual CJS / ESM @e5x/runtime/node host sharing', () => {
  it('shares the same ownerDocument across CJS and ESM node entrypoints', async () => {
    const esmUrl = pathToFileURL(path.join(__dirname, '..', 'src', 'node.mjs')).href;
    const esm = await import(esmUrl);
    const cjsEl = createElement('fromCjs', null, 'a');
    const esmEl = esm.createElement('fromEsm', null, 'b');
    assert.strictEqual(cjsEl.domNode.ownerDocument, esmEl.domNode.ownerDocument);
  });
});

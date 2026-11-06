'use strict';

const { XML } = require('./XML');
const { XMLList } = require('./XMLList');
const { assembleXml, assembleXmlList } = require('./assemble');

function asHole(value) {
  if (typeof value === 'string') return value;
  if (value instanceof XML || value instanceof XMLList) return value;
  throw new TypeError('E5X: a template hole must be a string, XML, or XMLList.');
}

function sourceFromTemplate(strings) {
  if (!strings || !strings.raw) {
    throw new TypeError('E5X: xml and xmlList are tagged templates.');
  }
  return strings.raw.join('{}');
}

function quotedHole(strings) {
  const raw = strings.raw;
  for (let i = 0; i < raw.length - 1; i++) {
    if (/=\s*["']$/.test(raw[i])) return true;
  }
  return false;
}

/**
 * XML literal. Holes are already-evaluated strings, XML values, or XMLLists.
 * An attribute hole is written `id=${value}`, and the assembler adds the quotes.
 * A backslash is taken from the raw template text, so `\n` stays those two characters.
 *
 * @ecma357 §11.1.4 XML initialiser
 * @proof dafny/Initialiser.dfy#XmlInitialiser
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {TemplateStringsArray} strings
 * @param {...(string|XML|XMLList)} values
 * @returns {XML}
 */
function xml(strings, ...values) {
  const holes = values.map(asHole);
  if (quotedHole(strings)) {
    throw new TypeError(
      'E5X: an attribute hole is written id=${value}, without quotes around the hole.'
    );
  }
  const text = assembleXml(sourceFromTemplate(strings), holes);
  if (text === null) throw new TypeError('E5X: XML literal is not well-formed.');
  return new XML(text);
}

/**
 * XMLList literal. The source form is `<>...</>`.
 *
 * @ecma357 §11.1.5 XMLList initialiser
 * @proof dafny/Initialiser.dfy#XmlListInitialiser
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {TemplateStringsArray} strings
 * @param {...(string|XML|XMLList)} values
 * @returns {XMLList}
 */
function xmlList(strings, ...values) {
  const holes = values.map(asHole);
  const source = sourceFromTemplate(strings);
  const text = assembleXmlList(source, holes);
  if (text === null) {
    if (!source.startsWith('<>')) {
      throw new TypeError('E5X: an XMLList literal is written xmlList`<>...</>`.');
    }
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  return new XMLList(text);
}

module.exports = { xml, xmlList };

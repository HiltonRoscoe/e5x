/**
 * Compile-time type contract tests for @e5x/runtime, @e5x/syntax, and @e5x/babel-plugin.
 * Verified via `npm run typecheck` (`tsc -p tsconfig.typecheck.json --noEmit`).
 */
import runtimeDefault, {
  XML,
  XMLList,
  QName,
  Namespace,
  NoNamespace,
  xml,
  xmlList,
  createElement,
  createList,
  addXml,
  forEachValues,
  isXMLName,
  settings,
  setSettings,
  defaultSettings,
  setDefaultNamespace,
  getDefaultNamespace,
  enterFunctionContainingDefault,
  popScopeFrame,
  setDOMParser,
  setOwnerDocument,
  DOM_NODE_KIND,
  VALID_NODE_KINDS,
  domNodeKind,
  parsePropertyKey,
  escapeText,
  escapeAttr,
  serialiseNode,
  type XmlSettings,
  type XmlNodeKind,
  type XmlHole,
  type XmlFilter
} from '@e5x/runtime';
import nodeRuntimeDefault, { XML as NodeXML } from '@e5x/runtime/node';
import {
  transform,
  transformWithMap,
  e5x,
  type TransformResult,
  type E5xVitePlugin
} from '@e5x/syntax';
import { transform as transformDirect, transformWithMap as transformWithMapDirect } from '@e5x/syntax/transform';
import { e5x as e5xVite } from '@e5x/syntax/vite';
import e5xBabelPlugin, { type E5xBabelPluginOptions } from '@e5x/babel-plugin';

// --- @e5x/runtime positive checks ---
const ns0: Namespace = new Namespace();
const ns1: Namespace = new Namespace('urn:example');
const ns2: Namespace = new Namespace('ex', 'urn:example');
const ns3: Namespace = new Namespace(ns1);
const nsUri: string = ns2.uri;
const nsPrefix: string | null = ns2.prefix;
const noNs: Namespace = NoNamespace;

const q0: QName = new QName();
const q1: QName = new QName('item');
const q2: QName = new QName(ns2, 'item');
const q3: QName = new QName(null, 'item');
const q4: QName = new QName(q2);
const q5: QName = new QName(q2, 'local');
const qUri: string | null = q2.uri;
const qLocal: string = q2.localName;
const qStr: string = q2.toString();
const nsFromQName: Namespace = new Namespace(q2);

const doc: XML = xml`<order id="1"><item>${'Tea'}</item></order>`;
const list: XMLList = xmlList`<><a/><b/></>`;
const elem: XML = createElement('item', { id: '1' }, 'Tea', doc, list);
const createdList: XMLList = createList(doc, 'text');
const combined: XMLList = addXml(doc, list);
const values: XML[] = forEachValues(list);
const validName: boolean = isXMLName('item') && isXMLName(q1);

const kind: XmlNodeKind = doc.nodeKind();
const len: number = doc.length();
const local: string | null = doc.localName();
const name: QName | null = doc.name();
const children: XMLList = doc.children();
const attrs: XMLList = doc.attributes();
const elems: XMLList = doc.elements('item');
const desc: XMLList = doc.descendants(q2);
const attr: XMLList = doc.attribute('id');
const childList: XMLList = doc.child('item');
const idx: number = doc.childIndex();
const par: XML | null = doc.parent();
const has: boolean = doc.contains(elem);
const copied: XML = doc.copy();
const filter1: XmlFilter = { localName: 'item' };
const filter2: XmlFilter = { kind: 'element' };
const filter3: XmlFilter = { true: true };
const filter4: XmlFilter = { false: true };
const filter5: XmlFilter = { child: 'name', equals: 'Tea' };
const filter6: XmlFilter = {
  and: [
    { attr: 'id', equals: '1' },
    { not: { hasOwn: '@hidden' } },
    { path: [{ child: q2 }], op: '>=', value: 10 },
    { path: [{ child: 'tag' }], lengthOp: '>', value: 0 }
  ]
};
const filtered: XMLList = doc.filter(filter1);
const filteredList: XMLList = list.filter(filter5);
const filteredExpr: XMLList = list.filter(filter6);
void [q5, filteredExpr];
const propNames: string[] = doc.propertyNames();
const xmlStr: string = doc.toXMLString();
const plainStr: string = doc.toString();
const inScope: Namespace[] = doc.inScopeNamespaces();
const decls: Namespace[] = doc.namespaceDeclarations();
const resolvedNs: Namespace | null | undefined = doc.namespace('ex');
const mutated: XML = doc
  .addNamespace(ns2)
  .removeNamespace(ns2)
  .setLocalName('order')
  .setName(q2)
  .setNamespace(ns2)
  .appendChild(elem)
  .prependChild('prefix')
  .setChildren(list)
  .replace('item', elem);
const beforeRes: XML | undefined = doc.insertChildBefore(elem, 'x');
const afterRes: XML | undefined = doc.insertChildAfter(null, 'y');

const listItem: XML | null = list.item(0);
const listParent: XML | null | undefined = list.parent();
const listArr: XML[] = list.toArray();
const listCopied: XMLList = list.copy();
const docNorm: XML = doc.normalize();
const listNorm: XMLList = list.normalize();
const docChildByIndex: XMLList = doc.child(0);
const docChildByQName: XMLList = doc.child(q2);
const docElemsByQName: XMLList = doc.elements(q2);
const listElemsByQName: XMLList = list.elements(q2);
const docPis: XMLList = doc.processingInstructions('pi');
const listPis: XMLList = list.processingInstructions(q2);
const listLocalName: string | null = list.localName();
const listName: QName | null = list.name();
const listKind: XmlNodeKind = list.nodeKind();
const nsStr: string = ns2.toString();
const hasIdx: boolean = doc.hasOwnProperty(0) && doc.hasOwnProperty(q2) && list.hasOwnProperty(0) && list.hasOwnProperty(q2);
const enumIdx: boolean = doc.propertyIsEnumerable(0) && list.propertyIsEnumerable(0);
void [docNorm, listNorm, docChildByIndex, docChildByQName, docElemsByQName, listElemsByQName, docPis, listPis, listLocalName, listName, listKind, nsStr, hasIdx, enumIdx];
for (const node of list) {
  const _n: XML = node;
  void _n;
}

const currentSettings: XmlSettings = settings();
setSettings({ prettyPrinting: false });
const defaults: XmlSettings = defaultSettings();
const defNs: Namespace = setDefaultNamespace('urn:default');
const gotNs: Namespace = getDefaultNamespace();
enterFunctionContainingDefault();
popScopeFrame();

const hole: XmlHole = doc;
const _domKinds: ReadonlyMap<number, XmlNodeKind> = DOM_NODE_KIND;
const _validKinds: ReadonlySet<XmlNodeKind> = VALID_NODE_KINDS;
const _parsedKey = parsePropertyKey('@id');
const _escText: string = escapeText('a & b');
const _escAttr: string = escapeAttr('a " b');
const _defaultXml: typeof XML = runtimeDefault.XML;
const _nodeXml: typeof XML = NodeXML;
const _nodeDefaultXml: typeof XML = nodeRuntimeDefault.XML;

// --- @e5x/runtime negative checks ---
// @ts-expect-error child() expects a string, number, or QName property name
doc.child(true);
// @ts-expect-error XMLList constructor does not accept string[]
new XMLList(['not-xml']);
// @ts-expect-error invalid XmlFilter shape
doc.filter({ unknown: 'x' });
// @ts-expect-error invalid XmlNodeKind
doc.filter({ kind: 'document' });
// @ts-expect-error addXml expects XML | XMLList
addXml('text', doc);

// --- @e5x/syntax positive & negative checks ---
const jsCode: string = transform('const x = <a/>;', 'test.e5x.js');
const result: TransformResult = transformWithMap('const x = <a/>;', 'test.e5x.js');
const jsCodeDirect: string = transformDirect('const x = <a/>;');
const resultDirect: TransformResult = transformWithMapDirect('const x = <a/>;');
const plugin: E5xVitePlugin = e5x();
const pluginVite: E5xVitePlugin = e5xVite();
const maybeTransformed: TransformResult | null = plugin.transform('const x = <a/>;', 'app.e5x.js');

// @ts-expect-error transform expects a string source
transform(123);
// @ts-expect-error e5x() takes no arguments
e5x({ extra: true });

// --- @e5x/babel-plugin positive & negative checks ---
const babelOpts: E5xBabelPluginOptions = { runtime: '@e5x/runtime' };
const pluginInstance: unknown = e5xBabelPlugin({}, babelOpts);
const pluginNoOpts: unknown = e5xBabelPlugin({});

// @ts-expect-error runtime option must be a string
const _badBabelOpts: E5xBabelPluginOptions = { runtime: 42 };

// Keep all symbols referenced so strict unused checks stay clean if enabled later
void [
  ns0, ns3, nsUri, nsPrefix, noNs, q0, q3, q4, qUri, qLocal, qStr, nsFromQName,
  createdList, combined, values, validName, kind, len, local, name, children,
  attrs, elems, desc, attr, childList, idx, par, has, copied, filter2, filter3,
  filter4, filtered, filteredList, propNames, xmlStr, plainStr, inScope, decls,
  resolvedNs, mutated, beforeRes, afterRes, listItem, listParent, listArr,
  listCopied, currentSettings, defaults, defNs, gotNs, hole, _domKinds,
  _validKinds, _parsedKey, _escText, _escAttr, _defaultXml, _nodeXml,
  _nodeDefaultXml, setDOMParser, setOwnerDocument, domNodeKind, serialiseNode,
  jsCode, result, jsCodeDirect, resultDirect, pluginVite, maybeTransformed,
  pluginInstance, pluginNoOpts, _badBabelOpts
];

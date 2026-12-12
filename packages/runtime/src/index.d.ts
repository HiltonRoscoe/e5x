export interface XmlSettings {
  ignoreComments: boolean;
  ignoreProcessingInstructions: boolean;
  ignoreWhitespace: boolean;
  prettyPrinting: boolean;
  prettyIndent: number;
}

export type XmlNodeKind =
  | 'element'
  | 'attribute'
  | 'text'
  | 'comment'
  | 'processing-instruction';

export type XmlHole = string | XML | XMLList;

export type XmlFilter =
  | { localName: string }
  | { kind: string }
  | { true: true }
  | { false: true }
  | { child: string; equals: string };

export class Namespace {
  constructor();
  constructor(uri: string);
  constructor(other: Namespace);
  constructor(qname: QName);
  constructor(prefix: string, uri: string);
  readonly uri: string;
  readonly prefix: string | null;
}

export const NoNamespace: Namespace;

export class QName {
  constructor(star: '*');
  constructor(other: QName);
  constructor(namespace: Namespace | null, localName: string | QName);
  readonly uri: string | null;
  readonly localName: string;
  toString(): string;
}

export class XMLList {
  constructor(items?: Array<string | XML | XMLList>);
  length(): number;
  item(index: number): XML | null;
  children(): XMLList;
  attributes(): XMLList;
  elements(name?: string): XMLList;
  text(): XMLList;
  comments(): XMLList;
  processingInstructions(name?: string): XMLList;
  hasComplexContent(): boolean;
  hasSimpleContent(): boolean;
  descendants(name?: string | QName): XMLList;
  attribute(attributeName: string): XMLList;
  child(propertyName: string | number): XMLList;
  parent(): XML | null;
  contains(value: XML | XMLList | string): boolean;
  copy(): XMLList;
  hasOwnProperty(propertyName: string): boolean;
  propertyIsEnumerable(propertyName: string): boolean;
  filter(test: XmlFilter): XMLList;
  propertyNames(): string[];
  toArray(): XML[];
  toString(): string;
  toXMLString(): string;
  valueOf(): XMLList;
  appendChild(child: XmlHole): XMLList;
  [localName: string]: any;
}

export class XML {
  constructor(value?: Node | string | null);
  static settings(): XmlSettings;
  static setSettings(settings?: Partial<XmlSettings> | null): void;
  static defaultSettings(): XmlSettings;
  static setDefaultNamespace(uri: string): Namespace;
  static getDefaultNamespace(): Namespace;
  readonly domNode: Node;
  nodeKind(): XmlNodeKind;
  length(): number;
  localName(): string | null;
  name(): QName | null;
  children(): XMLList;
  attributes(): XMLList;
  elements(name?: string): XMLList;
  text(): XMLList;
  comments(): XMLList;
  processingInstructions(name?: string): XMLList;
  hasComplexContent(): boolean;
  hasSimpleContent(): boolean;
  descendants(name?: string | QName): XMLList;
  attribute(attributeName: string): XMLList;
  child(propertyName: string | number): XMLList;
  childIndex(): number;
  parent(): XML | null;
  contains(value: XML | XMLList | string): boolean;
  copy(): XML;
  hasOwnProperty(propertyName: string): boolean;
  propertyIsEnumerable(propertyName: string): boolean;
  filter(test: XmlFilter): XMLList;
  propertyNames(): string[];
  valueOf(): XML;
  toXMLString(): string;
  toString(): string;
  addNamespace(ns: Namespace): XML;
  inScopeNamespaces(): Namespace[];
  namespace(prefix?: string): Namespace | null | undefined;
  namespaceDeclarations(): Namespace[];
  removeNamespace(namespace: Namespace | string | QName): XML;
  setLocalName(name: string): XML;
  setName(name: string | QName): XML;
  setNamespace(ns: Namespace): XML;
  appendChild(child: XmlHole): XML;
  prependChild(value: XmlHole): XML;
  insertChildBefore(child1: XML, child2: XmlHole): XML;
  insertChildAfter(child1: XML, child2: XmlHole): XML;
  setChildren(value: XmlHole): XML;
  replace(propertyName: string | number | QName, value: XmlHole): XML;
  [localName: string]: any;
}

export function xml(strings: TemplateStringsArray, ...values: XmlHole[]): XML;
export function xmlList(strings: TemplateStringsArray, ...values: XmlHole[]): XMLList;

export function createElement(
  localName: string,
  attrs: Record<string, string> | null,
  ...children: XmlHole[]
): XML;
export function createList(...items: XmlHole[]): XMLList;
export function addXml(left: XML | XMLList, right: XML | XMLList): XMLList;

export function setDOMParser(
  Parser: new () => { parseFromString(source: string, type: string): Document }
): void;
export function setOwnerDocument(doc: Document): void;

export function isXMLName(name: string): boolean;

/** §12.3 value sequence. An XML value is that node. An XMLList is its items. */
export function forEachValues(base: unknown): XML[];

export function settings(): XmlSettings;
export function setSettings(settings?: Partial<XmlSettings> | null): void;
export function defaultSettings(): XmlSettings;
export function setDefaultNamespace(uri: string): Namespace;
export function getDefaultNamespace(): Namespace;

/** §12.1. A function that contains default xml namespace pushes a frame of no namespace. */
export function enterFunctionContainingDefault(): void;
/** Pop that frame so the outer uri is the walk's result again. */
export function popScopeFrame(): void;

export const DOM_NODE_KIND: ReadonlyMap<number, XmlNodeKind>;
export const VALID_NODE_KINDS: ReadonlySet<XmlNodeKind>;
export function domNodeKind(node: Node): XmlNodeKind;
export function parsePropertyKey(key: string):
  | { kind: 'numeric'; index: number }
  | { kind: 'attr'; localName: string }
  | { kind: 'child'; localName: string };
export function escapeText(value: string): string;
export function escapeAttr(value: string): string;
export function serialiseNode(node: Node): string;

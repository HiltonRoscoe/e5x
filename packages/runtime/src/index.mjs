import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const api = require('./index.js');

export const {
  XML,
  QName,
  XMLList,
  Namespace,
  NoNamespace,
  domNodeKind,
  parsePropertyKey,
  escapeText,
  escapeAttr,
  serialiseNode,
  DOM_NODE_KIND,
  VALID_NODE_KINDS,
  createElement,
  createList,
  setOwnerDocument,
  xml,
  xmlList,
  setDOMParser,
  isXMLName,
  addXml,
  forEachValues,
  settings,
  setSettings,
  defaultSettings,
  setDefaultNamespace,
  getDefaultNamespace,
  enterFunctionContainingDefault,
  popScopeFrame
} = api;

export default api;

'use strict';

// Barrel re-exporting single-node (edit-xml.js) and list (edit-list.js) mutations.

const xmlEdit = require('./edit-xml');
const listEdit = require('./edit-list');

module.exports = {
  putXml: xmlEdit.putXml,
  deleteXml: xmlEdit.deleteXml,
  putList: listEdit.putList,
  deleteList: listEdit.deleteList,
  listResolve: listEdit.listResolve,
  appendChild: xmlEdit.appendChild,
  prependChild: xmlEdit.prependChild,
  insertChildBefore: xmlEdit.insertChildBefore,
  insertChildAfter: xmlEdit.insertChildAfter,
  setChildren: xmlEdit.setChildren,
  replace: xmlEdit.replace,
  addXml: xmlEdit.addXml
};

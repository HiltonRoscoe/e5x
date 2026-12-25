'use strict';

// Barrel re-exporting navigation queries (navigate-query.js) and operations (navigate-ops.js).

const query = require('./navigate-query');
const ops = require('./navigate-ops');

module.exports = {
  descendantsOf: query.descendantsOf,
  descendantsList: query.descendantsList,
  attributeByName: query.attributeByName,
  attributeList: query.attributeList,
  childByIndex: query.childByIndex,
  childList: query.childList,
  childIndexOf: query.childIndexOf,
  parentOfXml: query.parentOfXml,
  parentOfList: query.parentOfList,
  containsValue: ops.containsValue,
  containsList: ops.containsList,
  copyXml: ops.copyXml,
  copyXmlList: ops.copyXmlList,
  hasOwnXml: ops.hasOwnXml,
  hasOwnList: ops.hasOwnList,
  enumerableXml: ops.enumerableXml,
  enumerableList: ops.enumerableList,
  filterXml: ops.filterXml,
  filterList: ops.filterList,
  propertyNamesXml: ops.propertyNamesXml,
  propertyNamesList: ops.propertyNamesList,
  forEachValues: ops.forEachValues
};

/**
 * Acorn parser plugin for E5X (ECMA-357 2nd Edition syntax subset).
 *
 * Extends Acorn's ES2025 recursive-descent parser with:
 *   §11.1.4 / §11.1.5  <elem>…</elem>, <>…</>   → XMLLiteral / XMLListLiteral
 *   §11.1.1            base.@name, base.@*       → XMLAttributeExpression
 *   §11.2.3            base..name, base..*, ..@  → XMLDescendantExpression
 *   §11.1.2            ns::local, *::local       → XMLQualifiedIdentifier
 *   §11.2.4            base.(predicate)          → XMLFilterExpression
 *   §12.1              default xml namespace = … → DefaultXMLNamespaceStatement
 *   §12.3              for each (lhs in/of expr) → ForEachStatement
 *
 * §11.6.3 (`lhs += <xml>`) and §12.1.1 (function scope-frame wrapping) require
 * no grammar extensions: Acorn already produces standard AssignmentExpression
 * and Function* AST nodes.
 */
import { Parser, TokenType, tokContexts, tokTypes as tt, lineBreak, isIdentifierChar } from 'acorn';

export const CLOSED_FILTER_ERR =
  "E5X: this syntax is outside filter's verified predicate DSL (localName, nodeKind, true, false, hasOwnProperty, !/&&/||, child/@attr paths with ==/!=/</<=/>/>= and length()). Use for...of.";

export const FOR_EACH_ERR =
  'E5X: for each expects (lhs in expr) or (lhs of expr).';

export const QUAL_ERR =
  'E5X: :: with new QName(null) is not rewritten. Use null::local, *::local, a string, a Namespace, or a QName.';

const e5xTokTypes = {
  descendant: new TokenType('..'),
  doubleColon: new TokenType('::'),
  at: new TokenType('@'),
  xmlStart: new TokenType('xmlStart', { startsExpr: true }),
  xmlEnd: new TokenType('xmlEnd')
};

const LOOP_LABEL = { kind: 'loop' };
const SWITCH_LABEL = { kind: 'switch' };
const SCOPE_SWITCH = 1024;

function isXmlNameStart(cp) {
  if (cp < 0 || Number.isNaN(cp)) return false;
  return cp === 0x3a || // ':'
    (cp >= 0x41 && cp <= 0x5a) || // A-Z
    cp === 0x5f || // '_'
    (cp >= 0x61 && cp <= 0x7a) || // a-z
    (cp >= 0xc0 && cp <= 0xd6) ||
    (cp >= 0xd8 && cp <= 0xf6) ||
    (cp >= 0xf8 && cp <= 0x2ff) ||
    (cp >= 0x370 && cp <= 0x37d) ||
    (cp >= 0x37f && cp <= 0x1fff) ||
    (cp >= 0x200c && cp <= 0x200d) ||
    (cp >= 0x2070 && cp <= 0x218f) ||
    (cp >= 0x2c00 && cp <= 0x2fef) ||
    (cp >= 0x3001 && cp <= 0xd7ff) ||
    (cp >= 0xf900 && cp <= 0xfdcf) ||
    (cp >= 0xfdf0 && cp <= 0xfffd) ||
    (cp >= 0x10000 && cp <= 0xeffff);
}

function isXmlNameChar(cp) {
  return isXmlNameStart(cp) ||
    cp === 0x2d || // '-'
    cp === 0x2e || // '.'
    (cp >= 0x30 && cp <= 0x39) || // 0-9
    cp === 0xb7 ||
    (cp >= 0x0300 && cp <= 0x036f) ||
    (cp >= 0x203f && cp <= 0x2040);
}

function stepCodePoint(str, pos) {
  const cp = str.codePointAt(pos);
  return pos + (cp > 0xffff ? 2 : 1);
}

/**
 * Acorn plugin mixin adding E5X syntax to a Parser class.
 * @param {typeof Parser} BaseParser
 */
export function e5xPlugin(BaseParser) {
  return class E5XParser extends BaseParser {
    constructor(options, input, startPos) {
      super(options, input, startPos);
      this._inXmlFilter = 0;
      if (
        this.pos === 0 &&
        this.options.allowHashBang &&
        this.input.charCodeAt(0) === 0xfeff &&
        this.input.startsWith('#!', 1)
      ) {
        this.pos = 1;
        this.skipLineComment(2);
      }
    }

    /**
     * Raise a SyntaxError with Acorn's location tracking plus `.line`, `.loc`, and `.index`.
     */
    e5xRaise(pos, message) {
      const before = this.input.slice(0, pos);
      const lines = before.split(/\r\n?|\n|\u2028|\u2029/);
      const line = lines.length;
      const column = lines[lines.length - 1].length;
      const err = new SyntaxError(`${message} (${line})`);
      err.line = line;
      err.loc = { line, column };
      err.index = pos;
      err.pos = pos;
      throw err;
    }

    // -------------------------------------------------------------------------
    // Tokenizer hooks
    // -------------------------------------------------------------------------

    readToken_dot() {
      const next = this.input.charCodeAt(this.pos + 1);
      if (next >= 48 && next <= 57) return this.readNumber(true);
      const next2 = this.input.charCodeAt(this.pos + 2);
      if (next === 46) {
        if (next2 === 46) {
          this.pos += 3;
          return this.finishToken(tt.ellipsis);
        }
        this.pos += 2;
        return this.finishToken(e5xTokTypes.descendant);
      }
      ++this.pos;
      return this.finishToken(tt.dot);
    }

    readToken_lt_gt(code) {
      if (code === 60 && this.exprAllowed) { // '<'
        const next = this.input.charCodeAt(this.pos + 1);
        if (next === 62 || isXmlNameStart(this.fullCharCodeAt(this.pos + 1))) {
          ++this.pos;
          return this.finishToken(e5xTokTypes.xmlStart);
        }
      }
      return super.readToken_lt_gt(code);
    }

    getTokenFromCode(code) {
      if (code === 58 && this.input.charCodeAt(this.pos + 1) === 58) { // '::'
        this.pos += 2;
        return this.finishToken(e5xTokTypes.doubleColon);
      }
      if (code === 64) { // '@'
        ++this.pos;
        return this.finishToken(e5xTokTypes.at);
      }
      return super.getTokenFromCode(code);
    }

    updateContext(prevType) {
      super.updateContext(prevType);
      if (
        this.type === tt.name &&
        this.value === 'yield' &&
        this.inGenerator &&
        prevType !== tt.dot &&
        prevType !== tt.questionDot
      ) {
        this.exprAllowed = true;
      }
    }

    // -------------------------------------------------------------------------
    // Statement hooks (§12.1 default xml namespace, §12.3 for each)
    // -------------------------------------------------------------------------

    parseStatement(context, topLevel, exports) {
      if (this.type === tt._default) {
        return this.parseDefaultXmlNamespace();
      }
      return super.parseStatement(context, topLevel, exports);
    }

    parseDefaultXmlNamespace() {
      const node = this.startNode();
      this.next(); // consume 'default'
      if (!this.eatContextual('xml')) this.unexpected();
      if (!this.eatContextual('namespace')) this.unexpected();
      this.expect(tt.eq);
      node.eqEnd = this.lastTokEnd;
      node.expression = this.parseExpression();
      node.exprEnd = this.lastTokEnd;
      this.semicolon();
      return this.finishNode(node, 'DefaultXMLNamespaceStatement');
    }

    parseSwitchStatement(node) {
      this.next();
      node.discriminant = this.parseParenExpression();
      node.cases = [];
      this.expect(tt.braceL);
      this.labels.push(SWITCH_LABEL);
      this.enterScope(SCOPE_SWITCH);

      let cur;
      for (let sawDefault = false; this.type !== tt.braceR;) {
        if (this.type === tt._case || (this.type === tt._default && !this._isDefaultXmlNamespaceAhead())) {
          const isCase = this.type === tt._case;
          if (cur) this.finishNode(cur, 'SwitchCase');
          node.cases.push(cur = this.startNode());
          cur.consequent = [];
          this.next();
          if (isCase) {
            cur.test = this.parseExpression();
          } else {
            if (sawDefault) this.raiseRecoverable(this.lastTokStart, 'Multiple default clauses');
            sawDefault = true;
            cur.test = null;
          }
          this.expect(tt.colon);
        } else {
          if (!cur) this.unexpected();
          cur.consequent.push(this.parseStatement(null));
        }
      }
      this.exitScope();
      if (cur) this.finishNode(cur, 'SwitchCase');
      this.next(); // closing '}'
      this.labels.pop();
      return this.finishNode(node, 'SwitchStatement');
    }

    parseForStatement(node) {
      const forEnd = this.end;
      const savedPos = this.pos;
      const savedStart = this.start;
      const savedEnd = this.end;
      const savedType = this.type;
      const savedValue = this.value;
      const savedStartLoc = this.startLoc;
      const savedEndLoc = this.endLoc;
      const savedCurLine = this.curLine;
      const savedLineStart = this.lineStart;
      const savedLastTokStart = this.lastTokStart;
      const savedLastTokEnd = this.lastTokEnd;
      const savedLastTokStartLoc = this.lastTokStartLoc;
      const savedLastTokEndLoc = this.lastTokEndLoc;
      const savedExprAllowed = this.exprAllowed;
      const savedContext = this.context.slice();

      this.next(); // consume 'for'
      if (
        this.type === tt.name &&
        this.value === 'each' &&
        !this.containsEsc &&
        !lineBreak.test(this.input.slice(forEnd, this.start))
      ) {
        return this.parseForEachStatement(node, forEnd);
      }

      // Restore state and delegate to Acorn's full ES2025 `for` parser.
      this.pos = savedPos;
      this.start = savedStart;
      this.end = savedEnd;
      this.type = savedType;
      this.value = savedValue;
      this.startLoc = savedStartLoc;
      this.endLoc = savedEndLoc;
      this.curLine = savedCurLine;
      this.lineStart = savedLineStart;
      this.lastTokStart = savedLastTokStart;
      this.lastTokEnd = savedLastTokEnd;
      this.lastTokStartLoc = savedLastTokStartLoc;
      this.lastTokEndLoc = savedLastTokEndLoc;
      this.exprAllowed = savedExprAllowed;
      this.context = savedContext;
      return super.parseForStatement(node);
    }

    parseForEachStatement(node, forEnd) {
      const errPos = node.start;
      node.forEnd = forEnd;
      this.next(); // consume 'each'
      this.labels.push(LOOP_LABEL);
      this.enterScope(0);

      if (this.type !== tt.parenL) {
        this.e5xRaise(errPos, FOR_EACH_ERR);
      }
      node.parenStart = this.start;
      this.next(); // consume '('
      // `each` was a name token, so parenL pushed p_expr; override to p_stat so
      // `for each (...) <elem/>` or `for each (...) /re/` allows expressions after `)`.
      this.overrideContext(tokContexts.p_stat);

      let left;
      const isLet = this.isLet();
      if (this.type === tt._var || this.type === tt._const || isLet) {
        const decl = this.startNode();
        const kind = isLet ? 'let' : this.value;
        this.next();
        try {
          this.parseVar(decl, true, kind);
        } catch {
          this.e5xRaise(errPos, FOR_EACH_ERR);
        }
        this.finishNode(decl, 'VariableDeclaration');
        if (decl.declarations.length !== 1 || decl.declarations[0].init) {
          this.e5xRaise(errPos, FOR_EACH_ERR);
        }
        left = decl;
      } else {
        if (this.type === tt.parenR || this.type === tt.semi) {
          this.e5xRaise(errPos, FOR_EACH_ERR);
        }
        left = this.parseExpression(true);
        this.toAssignable(left, false);
        this.checkLValPattern(left);
      }

      const isIn = this.type === tt._in;
      const isOf = !isIn && this.isContextual('of');
      if (!isIn && !isOf) {
        this.e5xRaise(errPos, FOR_EACH_ERR);
      }
      node.separatorStart = this.start;
      node.separatorEnd = this.end;
      node.separator = isIn ? 'in' : 'of';
      this.next(); // consume 'in' or 'of'

      if (this.type === tt.parenR) {
        this.e5xRaise(errPos, FOR_EACH_ERR);
      }
      node.left = left;
      node.right = this.parseExpression();

      if (this.type !== tt.parenR) {
        this.e5xRaise(errPos, FOR_EACH_ERR);
      }
      node.parenEnd = this.end;
      this.next(); // consume ')'

      node.body = this.parseStatement('for');
      this.exitScope();
      this.labels.pop();
      return this.finishNode(node, 'ForEachStatement');
    }

    // -------------------------------------------------------------------------
    // Expression hooks (§11.1.1, §11.1.2, §11.1.4, §11.1.5, §11.2.3, §11.2.4)
    // -------------------------------------------------------------------------

    parseExprAtom(refDestructuringErrors, forInit, forNew) {
      if (this.type === e5xTokTypes.xmlStart) {
        return this.parseXmlLiteral();
      }
      // Just as Acorn recovers `/` as a RegExp when exprAllowed was false
      // (e.g., `yield <b/>` inside a class generator method), recover `<` as XML.
      if (this.type === tt.relational && this.value === '<') {
        const next = this.input.charCodeAt(this.start + 1);
        if (next === 62 || isXmlNameStart(this.fullCharCodeAt(this.start + 1))) {
          this.pos = this.start + 1;
          return this.parseXmlLiteral();
        }
      }
      if (this.type === tt.star) {
        const startPos = this.start;
        const startLoc = this.startLoc;
        this.next(); // consume '*'
        if (this.type === e5xTokTypes.doubleColon) {
          return this.parseQualifiedIdentifier(null, startPos, startLoc);
        }
        if (this._inXmlFilter > 0) {
          const wild = this.startNodeAt(startPos, startLoc);
          return this.finishNode(wild, 'XMLWildcard');
        }
        this.unexpected(startPos);
      }
      if (this.type === e5xTokTypes.at && this._inXmlFilter > 0) {
        const node = this.startNode();
        const opPos = this.start;
        this.next(); // consume '@'
        const ident = this.parseXmlIdentOrStar('E5X: attribute identifier expects a name or "*".', opPos);
        if (this.type === e5xTokTypes.doubleColon) {
          this.next(); // consume '::'
          const local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', opPos);
          node.name = null;
          node.qualified = { namespace: ident === '*' ? null : ident, local };
        } else {
          node.name = ident;
          node.qualified = null;
        }
        return this.finishNode(node, 'XMLAttributeIdentifier');
      }
      return super.parseExprAtom(refDestructuringErrors, forInit, forNew);
    }

    parseSubscript(base, startPos, startLoc, noCalls, maybeAsyncArrow, optionalChained, forInit) {
      // §11.2.3 base..name / base..* / base..ns::name / base..*::name / base..@attr / base..@*
      if (this.type === e5xTokTypes.descendant) {
        const opPos = this.start;
        const node = this.startNodeAt(startPos, startLoc);
        node.object = base;
        node.operatorStart = opPos;
        this.next(); // consume '..'
        if (this.type === e5xTokTypes.at) {
          this.next(); // consume '@'
          const attr = this.parseXmlIdentOrStar('E5X: descendant accessor expects a name or "*".', opPos);
          if (this.type === e5xTokTypes.doubleColon) {
            this.e5xRaise(
              this.start,
              'E5X: qualified attribute descendant access (..@ns::name) is not supported; filter descendants or call attribute(new QName(...)).'
            );
          }
          node.property = '@' + attr;
          node.qualified = null;
        } else {
          const ident = this.parseXmlIdentOrStar('E5X: descendant accessor expects a name or "*".', opPos);
          if (this.type === e5xTokTypes.doubleColon) {
            this.next(); // consume '::'
            const local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', opPos);
            node.property = null;
            node.qualified = { namespace: ident === '*' ? null : ident, local };
          } else {
            node.property = ident;
            node.qualified = null;
          }
        }
        return this.finishNode(node, 'XMLDescendantExpression');
      }

      // §11.1.2 expr::local / expr::* and §11.2.1 base.ns::local / base.ns::*
      if (this.type === e5xTokTypes.doubleColon) {
        if (base.type === 'MemberExpression' && !base.computed && base.start === startPos &&
            base.property.type === 'Identifier') {
          const opPos = this.start;
          const node = this.startNodeAt(startPos, startLoc);
          node.object = base.object;
          let dotPos = base.object.end;
          while (dotPos < base.property.start) {
            dotPos = this._skipSpaceAndComments(dotPos);
            if (this.input.charCodeAt(dotPos) === 46) break; // '.'
            dotPos++;
          }
          node.operatorStart = dotPos;
          node.namespace = base.property.name;
          this.next(); // consume '::'
          node.local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', opPos);
          return this.finishNode(node, 'XMLChildQualifiedExpression');
        }
        return this.parseQualifiedIdentifier(base, startPos, startLoc);
      }

      // Peek after '.' for .@ (attribute), .( (filter), and .*:: (wildcard qualified child)
      if (this.type === tt.dot) {
        const dotPos = this.start;
        const afterIdx = this._skipSpaceAndComments(this.end);
        const afterDot = afterIdx < this.input.length ? this.input.charCodeAt(afterIdx) : -1;
        if (afterDot === 42) { // '*'
          const afterStar = this._skipSpaceAndComments(afterIdx + 1);
          if (this.input.charCodeAt(afterStar) === 58 && this.input.charCodeAt(afterStar + 1) === 58) {
            this.next(); // consume '.'
            this.next(); // consume '*'
            const opPos = this.start;
            this.next(); // consume '::'
            const node = this.startNodeAt(startPos, startLoc);
            node.object = base;
            node.operatorStart = dotPos;
            node.namespace = null;
            node.local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', opPos);
            return this.finishNode(node, 'XMLChildQualifiedExpression');
          }
        }
        if (afterDot === 64 || afterDot === 40) { // '@' or '('
          this.next(); // consume '.'
          if (this.type === e5xTokTypes.at) {
            const node = this.startNodeAt(startPos, startLoc);
            node.object = base;
            node.operatorStart = dotPos;
            this.next(); // consume '@'
            const ident = this.parseXmlIdentOrStar('E5X: attribute identifier expects a name or "*".', dotPos);
            if (this.type === e5xTokTypes.doubleColon) {
              this.next(); // consume '::'
              const local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', dotPos);
              node.property = null;
              node.qualified = { namespace: ident === '*' ? null : ident, local };
            } else {
              node.property = ident;
              node.qualified = null;
            }
            return this.finishNode(node, 'XMLAttributeExpression');
          }
          if (this.type === tt.parenL) {
            return this.parseXmlFilter(base, startPos, startLoc, dotPos);
          }
          // Fall through if e.g. `foo. /* ( */ bar`
          const node = this.startNodeAt(startPos, startLoc);
          node.object = base;
          node.property = this.type === tt.privateId && base.type !== 'Super'
            ? this.parsePrivateIdent()
            : this.parseIdent(this.options.allowReserved !== 'never');
          node.computed = false;
          node.optional = false;
          return this.finishNode(node, 'MemberExpression');
        }
      }

      return super.parseSubscript(base, startPos, startLoc, noCalls, maybeAsyncArrow, optionalChained, forInit);
    }

    _skipSpaceAndComments(from) {
      const s = this.input;
      let i = from;
      while (i < s.length) {
        const c = s.charCodeAt(i);
        if (
          c === 32 || c === 9 || c === 10 || c === 13 || c === 11 || c === 12 ||
          c === 0xa0 || c === 0xfeff || c === 0x2028 || c === 0x2029 ||
          (c >= 0x1680 && /\s/.test(s[i]))
        ) {
          i++;
          continue;
        }
        if (c === 47 && s.charCodeAt(i + 1) === 47) {
          i += 2;
          while (i < s.length) {
            const ch = s.charCodeAt(i);
            if (ch === 10 || ch === 13 || ch === 0x2028 || ch === 0x2029) {
              i++;
              break;
            }
            i++;
          }
          continue;
        }
        if (c === 47 && s.charCodeAt(i + 1) === 42) {
          const end = s.indexOf('*/', i + 2);
          if (end < 0) return s.length;
          i = end + 2;
          continue;
        }
        return i;
      }
      return s.length;
    }

    _isDefaultXmlNamespaceAhead() {
      const idx = this._skipSpaceAndComments(this.end);
      if (!this.input.startsWith('xml', idx)) return false;
      if (idx + 3 < this.input.length && isIdentifierChar(this.fullCharCodeAt(idx + 3), true)) {
        return false;
      }
      return true;
    }

    parseXmlIdentOrStar(errMsg, errPos = this.start) {
      if (this.type === tt.star) {
        this.next();
        return '*';
      }
      if (this.type === tt.name || this.type.keyword) {
        const ident = this.parseIdent(true);
        return ident.name;
      }
      this.e5xRaise(errPos, errMsg);
    }

    parseQualifiedIdentifier(namespaceNode, startPos, startLoc) {
      const opPos = this.start;
      const node = this.startNodeAt(startPos, startLoc);
      node.namespace = namespaceNode; // null for *::local
      node.operatorStart = opPos;
      this.next(); // consume '::'
      node.local = this.parseXmlIdentOrStar('E5X: qualified identifier expects a local name.', opPos);
      return this.finishNode(node, 'XMLQualifiedIdentifier');
    }

    parseXmlFilter(base, startPos, startLoc, dotPos) {
      const node = this.startNodeAt(startPos, startLoc);
      node.object = base;
      node.operatorStart = dotPos;
      this.next(); // consume '('
      this._inXmlFilter++;
      try {
        if (this.type === tt.parenR) {
          this.e5xRaise(dotPos, CLOSED_FILTER_ERR);
        }
        if (this.type === tt.eof || this.type === tt.braceR) {
          this.e5xRaise(dotPos, 'E5X: unclosed filter.');
        }
        node.predicate = this.parseExpression();
        if (this.type !== tt.parenR) {
          this.e5xRaise(dotPos, 'E5X: unclosed filter.');
        }
      } finally {
        this._inXmlFilter--;
      }
      this.next(); // consume ')'
      return this.finishNode(node, 'XMLFilterExpression');
    }

    // -------------------------------------------------------------------------
    // XML & XMLList initialisers (§11.1.4, §11.1.5, §8.3)
    // -------------------------------------------------------------------------

    _advanceXmlPos(to) {
      if (this.options.locations) {
        const s = this.input;
        let i = this.pos;
        while (i < to) {
          const ch = s.charCodeAt(i);
          if (ch === 13) { // '\r'
            i++;
            if (i < to && s.charCodeAt(i) === 10) i++;
            this.curLine++;
            this.lineStart = i;
          } else if (ch === 10 || ch === 0x2028 || ch === 0x2029) {
            i++;
            this.curLine++;
            this.lineStart = i;
          } else {
            i++;
          }
        }
      }
      this.pos = to;
    }

    parseXmlLiteral() {
      const node = this.startNode();
      const s = this.input;
      const isFragment = s.charCodeAt(this.pos) === 62; // '>' right after '<'
      const parts = [];

      if (isFragment) {
        this._scanXmlFragment(node.start, parts);
      } else {
        this._scanXmlElement(node.start, parts);
      }

      node.parts = parts;
      this.finishToken(e5xTokTypes.xmlEnd);
      this.next();
      return this.finishNode(node, isFragment ? 'XMLListLiteral' : 'XMLLiteral');
    }

    _readXmlName(at) {
      const s = this.input;
      if (at >= s.length || !isXmlNameStart(this.fullCharCodeAt(at))) return null;
      let j = stepCodePoint(s, at);
      while (j < s.length && isXmlNameChar(this.fullCharCodeAt(j))) {
        j = stepCodePoint(s, j);
      }
      return { name: s.slice(at, j), end: j };
    }

    _skipXmlWs(at) {
      const s = this.input;
      let j = at;
      while (j < s.length) {
        const c = s.charCodeAt(j);
        if (c === 32 || c === 9 || c === 10 || c === 13) j++;
        else break;
      }
      return j;
    }

    _scanXmlQuoted(at) {
      const s = this.input;
      const q = s.charCodeAt(at);
      let j = at + 1;
      while (j < s.length) {
        if (s.charCodeAt(j) === q) return j + 1;
        j++;
      }
      this.e5xRaise(at, 'E5X: unclosed attribute value.');
    }

    _scanXmlMarkup(at) {
      const s = this.input;
      if (s.startsWith('<!--', at)) {
        const end = s.indexOf('-->', at + 4);
        if (end < 0) this.e5xRaise(at, 'E5X: unclosed comment in an XML literal.');
        return end + 3;
      }
      if (s.startsWith('<![CDATA[', at)) {
        const end = s.indexOf(']]>', at + 9);
        if (end < 0) this.e5xRaise(at, 'E5X: unclosed CDATA in an XML literal.');
        return end + 3;
      }
      if (s.startsWith('<?', at)) {
        const end = s.indexOf('?>', at + 2);
        if (end < 0) this.e5xRaise(at, 'E5X: unclosed processing instruction in an XML literal.');
        return end + 2;
      }
      return -1;
    }

    _parseXmlHole(holeStart) {
      this._advanceXmlPos(holeStart + 1); // advance past '{'
      this.context.push(tokContexts.b_tmpl);
      this.exprAllowed = true;
      this.nextToken();
      if (this.type === tt.eof) {
        this.e5xRaise(holeStart, 'E5X: unclosed hole. Holes use balanced braces.');
      }
      if (this.type === tt.braceR) {
        this.e5xRaise(holeStart, 'E5X: empty hole.');
      }
      const expression = this.parseExpression();
      if (this.type !== tt.braceR) {
        this.e5xRaise(holeStart, 'E5X: unclosed hole. Holes use balanced braces.');
      }
      // braceR.updateContext already popped tokContexts.b_tmpl, and this.pos === this.end is right after '}'.
      return { type: 'hole', start: holeStart, end: this.end, expression };
    }

    _scanXmlElement(openPos, parts) {
      const s = this.input;
      let cursor = openPos;
      const flush = (to) => {
        if (to > cursor) parts.push({ type: 'static', start: cursor, end: to });
        cursor = to;
      };
      const takeHole = (at) => {
        flush(at);
        const hole = this._parseXmlHole(at);
        parts.push(hole);
        cursor = hole.end;
        return hole.end;
      };

      const name = this._readXmlName(openPos + 1);
      if (!name) this.e5xRaise(openPos, 'E5X: XML literal tag name expected.');
      let j = name.end;

      // Opening tag attributes
      while (j < s.length) {
        j = this._skipXmlWs(j);
        if (s.startsWith('/>', j)) {
          j += 2;
          flush(j);
          this._advanceXmlPos(j);
          return j;
        }
        if (s.charCodeAt(j) === 62) { // '>'
          j++;
          break;
        }
        if (s.charCodeAt(j) === 123) { // '{'
          j = takeHole(j);
          continue;
        }
        const attr = this._readXmlName(j);
        if (!attr) this.e5xRaise(j, 'E5X: XML literal attribute is not a name.');
        j = this._skipXmlWs(attr.end);
        if (s.charCodeAt(j) !== 61) this.e5xRaise(j, 'E5X: XML literal attribute has no value.');
        j = this._skipXmlWs(j + 1);
        const ch = s.charCodeAt(j);
        if (ch === 34 || ch === 39) j = this._scanXmlQuoted(j);
        else if (ch === 123) j = takeHole(j);
        else this.e5xRaise(j, 'E5X: XML literal attribute value is a quote or a hole.');
      }

      // Element content
      while (j < s.length) {
        const ch = s.charCodeAt(j);
        if (ch === 123) { // '{'
          j = takeHole(j);
          continue;
        }
        if (ch === 60) { // '<'
          if (s.charCodeAt(j + 1) === 47) { // '</'
            const endName = this._readXmlName(j + 2);
            if (!endName || endName.name !== name.name) {
              this.e5xRaise(j, 'E5X: XML literal end tag does not match.');
            }
            const close = this._skipXmlWs(endName.end);
            if (s.charCodeAt(close) !== 62) {
              this.e5xRaise(j, 'E5X: XML literal end tag is unclosed.');
            }
            j = close + 1;
            flush(j);
            this._advanceXmlPos(j);
            return j;
          }
          const markupEnd = this._scanXmlMarkup(j);
          if (markupEnd >= 0) {
            j = markupEnd;
            continue;
          }
          if (isXmlNameStart(this.fullCharCodeAt(j + 1))) {
            flush(j);
            j = this._scanXmlElement(j, parts);
            cursor = j;
            continue;
          }
        }
        j++;
      }
      this.e5xRaise(openPos, 'E5X: XML literal is unclosed.');
    }

    _scanXmlFragment(openPos, parts) {
      const s = this.input;
      let cursor = openPos;
      let j = openPos + 2; // past '<>'
      const flush = (to) => {
        if (to > cursor) parts.push({ type: 'static', start: cursor, end: to });
        cursor = to;
      };

      while (j < s.length) {
        const ch = s.charCodeAt(j);
        if (ch === 123) { // '{'
          flush(j);
          const hole = this._parseXmlHole(j);
          parts.push(hole);
          j = hole.end;
          cursor = j;
          continue;
        }
        if (ch === 60) { // '<'
          if (s.startsWith('</>', j)) {
            j += 3;
            flush(j);
            this._advanceXmlPos(j);
            return j;
          }
          const markupEnd = this._scanXmlMarkup(j);
          if (markupEnd >= 0) {
            j = markupEnd;
            continue;
          }
          if (isXmlNameStart(this.fullCharCodeAt(j + 1))) {
            flush(j);
            j = this._scanXmlElement(j, parts);
            cursor = j;
            continue;
          }
        }
        j++;
      }
      this.e5xRaise(openPos, 'E5X: XMLList literal is unclosed. The form is <>…</>.');
    }
  };
}

export const E5XParser = Parser.extend(e5xPlugin);

/**
 * Parse an E5X ES module into an ESTree AST with E5X extension nodes.
 * @param {string} source
 * @returns {import('acorn').Program}
 */
export function parseE5x(source) {
  try {
    return E5XParser.parse(source, {
      ecmaVersion: 'latest',
      sourceType: 'module',
      allowHashBang: true,
      locations: true
    });
  } catch (err) {
    if (err instanceof SyntaxError && typeof err.line !== 'number' && err.loc) {
      err.line = err.loc.line;
      err.index = err.pos;
    }
    throw err;
  }
}

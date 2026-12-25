/**
 * Editor controller for E5X Fiddle.
 *
 * Manages the layered textarea + highlighted overlay, incremental line-number
 * gutter updates (only rebuilding DOM nodes when line count changes),
 * Tab/Shift-Tab indentation, Enter auto-indent, and jump-to-line navigation.
 */
import { highlightE5x } from './highlight.js';

/**
 * @param {{
 *   editorInput: HTMLTextAreaElement,
 *   editorHighlight: HTMLElement,
 *   editorHighlightCode: HTMLElement,
 *   editorGutter: HTMLElement,
 *   cursorPos: HTMLElement,
 *   onCodeChanged: () => void,
 *   onRunShortcut: () => void
 * }} opts
 */
export function createEditorController({
  editorInput,
  editorHighlight,
  editorHighlightCode,
  editorGutter,
  cursorPos,
  onCodeChanged,
  onRunShortcut
}) {
  let lastLineCount = 0;
  let lastActiveLine = null;
  let lastErrorLine = null;
  let errorLine = null;
  let tabEscapes = false;

  function getCursorLocation() {
    const pos = editorInput.selectionStart || 0;
    const before = editorInput.value.slice(0, pos);
    const lines = before.split('\n');
    return { line: lines.length, col: lines[lines.length - 1].length + 1 };
  }

  function updateGutterStates(activeLine) {
    const spans = editorGutter.children;
    if (lastActiveLine !== null && lastActiveLine !== activeLine) {
      spans[lastActiveLine - 1]?.classList.remove('is-active');
    }
    if (lastErrorLine !== null && lastErrorLine !== errorLine) {
      spans[lastErrorLine - 1]?.classList.remove('is-error');
    }
    if (errorLine !== null) {
      const errSpan = spans[errorLine - 1];
      if (errSpan) {
        errSpan.classList.remove('is-active');
        errSpan.classList.add('is-error');
      }
    }
    if (activeLine !== null && activeLine !== errorLine) {
      spans[activeLine - 1]?.classList.add('is-active');
    } else if (activeLine !== null) {
      spans[activeLine - 1]?.classList.remove('is-active');
    }
    lastActiveLine = activeLine;
    lastErrorLine = errorLine;
  }

  function renderGutter() {
    const totalLines = editorInput.value.split('\n').length;
    const { line: activeLine } = getCursorLocation();
    if (totalLines !== lastLineCount) {
      let html = '';
      for (let n = 1; n <= totalLines; n++) {
        let cls = 'gutter-line';
        if (errorLine === n) cls += ' is-error';
        else if (n === activeLine) cls += ' is-active';
        html += `<span class="${cls}">${n}</span>`;
      }
      editorGutter.innerHTML = html;
      lastLineCount = totalLines;
      lastActiveLine = activeLine;
      lastErrorLine = errorLine;
      return;
    }
    updateGutterStates(activeLine);
  }

  function updateCursorStatus() {
    const { line, col } = getCursorLocation();
    cursorPos.textContent = `Ln ${line}, Col ${col}`;
    renderGutter();
  }

  function renderHighlight() {
    const code = editorInput.value;
    // Append a trailing space when ending in newline so final empty line keeps height.
    const padded = code.endsWith('\n') ? code + ' ' : code;
    editorHighlightCode.innerHTML = highlightE5x(padded);
    updateCursorStatus();
  }

  function syncScroll() {
    editorHighlight.scrollTop = editorInput.scrollTop;
    editorHighlight.scrollLeft = editorInput.scrollLeft;
    editorGutter.scrollTop = editorInput.scrollTop;
  }

  function jumpToLine(lineNumber) {
    const lines = editorInput.value.split('\n');
    const clamped = Math.max(1, Math.min(lineNumber, lines.length));
    let offset = 0;
    for (let i = 0; i < clamped - 1; i++) {
      offset += lines[i].length + 1;
    }
    editorInput.focus();
    editorInput.setSelectionRange(offset, offset + lines[clamped - 1].length);
    updateCursorStatus();
  }

  function replaceRange(start, end, text, selStart, selEnd) {
    editorInput.focus();
    editorInput.setRangeText(text, start, end, 'end');
    editorInput.setSelectionRange(selStart, selEnd);
    onCodeChanged();
  }

  function handleKeydown(event) {
    if (event.key === 'Escape') {
      tabEscapes = true;
      return;
    }
    if (event.key !== 'Tab' && event.key !== 'Shift') {
      tabEscapes = false;
    }

    if ((event.metaKey || event.ctrlKey) && event.key === 'Enter') {
      event.preventDefault();
      onRunShortcut();
      return;
    }

    if (event.key === 'Tab') {
      if (tabEscapes) {
        tabEscapes = false;
        return;
      }
      event.preventDefault();
      const start = editorInput.selectionStart;
      const end = editorInput.selectionEnd;
      const val = editorInput.value;

      if (start === end && !event.shiftKey) {
        replaceRange(start, end, '  ', start + 2, start + 2);
      } else {
        const lineStart = val.lastIndexOf('\n', start - 1) + 1;
        const selected = val.slice(lineStart, end);
        const lines = selected.split('\n');
        let deltaFirst = 0;
        let deltaTotal = 0;
        const updated = lines.map((line, idx) => {
          if (event.shiftKey) {
            const removed = line.startsWith('  ') ? 2 : line.startsWith(' ') ? 1 : 0;
            if (idx === 0) deltaFirst = -removed;
            deltaTotal -= removed;
            return line.slice(removed);
          }
          if (idx === 0) deltaFirst = 2;
          deltaTotal += 2;
          return '  ' + line;
        });
        replaceRange(
          lineStart,
          end,
          updated.join('\n'),
          Math.max(lineStart, start + deltaFirst),
          Math.max(lineStart, end + deltaTotal)
        );
      }
      return;
    }

    if (event.key === 'Enter') {
      const start = editorInput.selectionStart;
      const end = editorInput.selectionEnd;
      if (start === end) {
        const val = editorInput.value;
        const lineStart = val.lastIndexOf('\n', start - 1) + 1;
        const currentLine = val.slice(lineStart, start);
        const indentMatch = currentLine.match(/^[ \t]*/);
        const indent = indentMatch ? indentMatch[0] : '';
        event.preventDefault();
        const nextPos = start + 1 + indent.length;
        replaceRange(start, end, '\n' + indent, nextPos, nextPos);
      }
    }
  }

  editorInput.addEventListener('input', onCodeChanged);
  editorInput.addEventListener('scroll', syncScroll);
  editorInput.addEventListener('keydown', handleKeydown);
  editorInput.addEventListener('blur', () => {
    tabEscapes = false;
  });
  editorInput.addEventListener('click', updateCursorStatus);
  editorInput.addEventListener('keyup', updateCursorStatus);

  return {
    getValue() {
      return editorInput.value;
    },
    setValue(value) {
      editorInput.value = value;
      editorInput.scrollTop = 0;
      editorInput.scrollLeft = 0;
      renderHighlight();
      syncScroll();
    },
    setErrorLine(line) {
      errorLine = typeof line === 'number' ? line : null;
      renderGutter();
    },
    jumpToLine,
    syncScroll,
    renderHighlight
  };
}

/**
 * Sandboxed iframe host controller for E5X Fiddle.
 *
 * Manages iframe mounting/teardown, execution timeout and manual cancellation,
 * and strict validation of incoming `postMessage` payloads from the active
 * sandbox frame.
 */
import {
  DEFAULT_TIMEOUT_MS,
  buildSandboxSrcdoc,
  validateSandboxMessage
} from './runner.js';

/**
 * @param {{
 *   sandboxHost: HTMLElement,
 *   runtimeEsmSource: string,
 *   timeoutMs?: number,
 *   onConsole: (msg: { level: string, args: Array<Record<string, any>> }) => void,
 *   onClear: () => void,
 *   onRuntimeError: (msg: { name: string, message: string, stack: string, line: number | null, column: number | null }) => void,
 *   onDone: (msg: { durationMs: number, failed: boolean }) => void,
 *   onTimeout: (timeoutMs: number) => void,
 *   onRunningChange?: (running: boolean) => void
 * }} opts
 */
export function createSandboxHost({
  sandboxHost,
  runtimeEsmSource,
  timeoutMs = DEFAULT_TIMEOUT_MS,
  onConsole,
  onClear,
  onRuntimeError,
  onDone,
  onTimeout,
  onRunningChange
}) {
  let runId = 0;
  let running = false;
  let timeoutHandle = null;
  let activeIframe = null;

  function setRunning(next) {
    if (running === next) return;
    running = next;
    if (typeof onRunningChange === 'function') {
      onRunningChange(next);
    }
  }

  function clearTimer() {
    if (timeoutHandle !== null) {
      clearTimeout(timeoutHandle);
      timeoutHandle = null;
    }
  }

  function teardown() {
    clearTimer();
    sandboxHost.innerHTML = '';
    activeIframe = null;
    setRunning(false);
  }

  function cancel() {
    runId += 1;
    teardown();
  }

  function run(compiledCode) {
    cancel();
    const currentRunId = runId;
    const iframe = document.createElement('iframe');
    iframe.setAttribute('sandbox', 'allow-scripts');
    iframe.title = 'E5X execution sandbox';
    iframe.srcdoc = buildSandboxSrcdoc({
      compiledCode,
      runtimeEsmSource,
      runId: currentRunId
    });
    activeIframe = iframe;
    sandboxHost.appendChild(iframe);
    setRunning(true);

    timeoutHandle = setTimeout(() => {
      if (runId !== currentRunId || !running) return;
      runId += 1;
      teardown();
      onTimeout(timeoutMs);
    }, timeoutMs);
  }

  window.addEventListener('message', (event) => {
    if (!activeIframe || event.source !== activeIframe.contentWindow) return;
    const msg = validateSandboxMessage(event.data, runId);
    if (!msg) return;

    if (msg.type === 'clear') {
      onClear();
      return;
    }
    if (msg.type === 'console') {
      onConsole(msg);
      return;
    }
    if (msg.type === 'runtime-error') {
      onRuntimeError(msg);
      return;
    }
    if (msg.type === 'done') {
      clearTimer();
      setRunning(false);
      onDone(msg);
    }
  });

  return {
    run,
    cancel,
    isRunning() {
      return running;
    }
  };
}

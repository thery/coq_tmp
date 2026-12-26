// app.js: the page. Elpi runs in a Web Worker (worker.js); a query that takes
// longer than the time limit, or the Stop button, terminates the worker, and a
// fresh one is started (it reloads the Elpi files, about a second).
// The query boxes are Monaco editors (monaco/monaco.js, loaded after the page:
// until then they are plain text areas), checked by Elpi's language server (lsp.js).
import { highlight, withLines } from './hl.js?v=82c072ee91';
import { buildTrees, stepper } from './draw.js?v=82c072ee91';
import * as lsp from './lsp.js?v=82c072ee91';

const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => [...el.querySelectorAll(s)];
const LIMIT = 30000;                         // ms per query
const LONG_LIMIT = 600000;                   // ms for an example run anyway (see SLOW)
const SLOW = 5;                              // s: gallery examples slower than this natively are not run by default
const esc = s => String(s).replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));

// ------------------------------------------------------------------ theme
const root = document.documentElement;
const saved = localStorage.getItem('theme');
if (saved) root.dataset.theme = saved;
else if (matchMedia('(prefers-color-scheme: dark)').matches) root.dataset.theme = 'dark';
$('#theme').onclick = () => {
  root.dataset.theme = root.dataset.theme === 'dark' ? 'light' : 'dark';
  localStorage.setItem('theme', root.dataset.theme);
  monacoTheme();
};

// ----------------------------------------------------------------- worker
const statusEls = $$('.elpi-status');
function setStatus(text, cls) {
  for (const el of statusEls) el.innerHTML = `<span class="dot ${cls}"></span>${text}`;
}
let worker, ready, nextId = 1, current = null;
const queue = [];
function startWorker() {
  worker = new Worker('worker.js?v=82c072ee91');
  setStatus('Starting Elpi (WebAssembly)…', 'busy');
  ready = new Promise((res, rej) => {
    worker.onmessage = ev => {
      if (ev.data.ready) { setStatus(`Elpi ready in your browser (${ev.data.backend === 'wasm' ? 'WebAssembly' : 'JavaScript'}, started in ${(ev.data.ms / 1000).toFixed(1)} s)`, 'ok'); res(ev.data.backend); }
      else { setStatus('Elpi failed to start: ' + ev.data.error, 'err'); rej(new Error(ev.data.error)); }
      worker.onmessage = onResult;
    };
  });
}
function onResult(ev) {
  if (!current || ev.data.id !== current.id) return;
  clearTimeout(current.timer);
  const job = current; current = null;
  job.resolve(ev.data);
  pump();
}
function pump() {
  if (current || !queue.length) return;
  // queries in order; then the warm-up of the box that came near the screen last (the reader is there)
  current = queue[0].compile ? queue.pop() : queue.shift();
  current.onstart?.();
  const limit = current.limit || LIMIT;
  current.timer = setTimeout(() => restart(`stopped after the time limit of ${limit / 1000} s`), limit);
  ready.then(() => worker.postMessage({ id: current.id, main: current.main, goal: current.goal, compile: current.compile }));
}
function restart(reason) {
  worker.terminate();
  const jobs = current ? [current, ...queue.splice(0)] : queue.splice(0);
  if (current) clearTimeout(current.timer);
  current = null;
  for (const j of jobs) j.resolve({ stopped: true, msg: reason });
  startWorker();
}
function query(main, goal, onstart, limit) {
  // a query goes before the warm-ups still waiting (they are only there to save time)
  return new Promise(resolve => { const w = queue.findIndex(j => j.compile);
    queue.splice(w < 0 ? queue.length : w, 0, { id: nextId++, main, goal, resolve, onstart, limit }); pump(); });
}
startWorker();
// Warm-up: when a query box comes near the screen, the worker compiles its program (once),
// without running anything, so that the reader's first Run does not wait for the compilation.
// (?nowarm in the address turns it off, to measure it: see README.)
const WARM = !new URLSearchParams(location.search).has('nowarm'), warmed = new Set();
const warmer = new IntersectionObserver(es => {
  for (const e of es) if (e.isIntersecting) {
    warmer.unobserve(e.target);
    const main = e.target.dataset.main;
    if (WARM && main && !warmed.has(main)) { warmed.add(main); queue.push({ id: nextId++, main, compile: true, resolve() {} }); pump(); }
  }
}, { rootMargin: '600px 0px' });

// --------------------------------------------------------------- runners
// The result panel: what the query printed comes first, then the answer (the
// values of its variables), then a small status line. For a gallery example run
// as shown (ex), the values are those of its query, and the status line is the
// mark in words (verdict): whether they are Harrison's results.
// The status is also in data-status (success, failure, error, stopped).
// A gallery run says "computed now in your browser" above the answer.
function showResult(box, r, ex) {
  let status, cls, mark;
  if (r.stopped) { status = 'stopped'; cls = 'err'; mark = r.msg || 'stopped'; }
  else if (r.msg && !r.ok) { status = 'error'; cls = 'err'; mark = 'error'; }
  else if (ex) { const v = verdict(r, ex); status = v.ok ? 'success' : 'failure'; cls = v.ok ? 'ok' : 'no'; mark = v.text; }
  else if (r.ok) { status = 'success'; cls = 'ok'; mark = '✓ success'; }
  else { status = 'failure'; cls = 'no'; mark = 'no solution'; }
  let h = '';
  if (ex || r.edited) h += `<div class="lbl now">Answer computed now in your browser</div>`;
  if (r.out && r.out.trim()) h += `<pre class="out">${esc(r.out.trimEnd())}</pre>`;
  if (!r.stopped && !r.msg && !r.ok) h += `<div class="note">The query has no solution: Elpi tried every possibility.</div>`;
  const ans = ex ? (r.bindings || []).join("\n") : r.answer;
  if (ans) h += `<pre class="ans">${esc(ans.trimEnd())}</pre>`;
  if (r.msg && !r.stopped) h += `<pre class="msg">${esc(r.msg)}</pre>`;
  if (r.err && !r.ok) h += `<pre class="msg">${esc(r.err.trimEnd())}</pre>`;
  h += `<div class="head"><span class="chip ${cls}">${esc(mark)}</span>`;
  if (!r.stopped) h += `<span class="time">${r.ms < 1000 ? r.ms.toFixed(1) + ' ms' : (r.ms / 1000).toFixed(2) + ' s'}</span>`;
  h += '</div>';
  box.innerHTML = h;
  box.dataset.status = status;
  box.classList.add('show');
}

function makeRunner(el) {
  const main = el.dataset.main, ta = $('textarea', el) || document.createElement('textarea');
  // a test example of a chapter gallery
  const check = el.dataset.title === "Example";
  // the page's own queries print formulas with symbols (pp-unicode, see formulas.elpi); the test
  // examples keep Harrison's ASCII, since their expected results are those of his OCaml code
  const unicode = main !== "tour.elpi" && !check;
  ta.spellcheck = false;
  ta.value = ta.value.trim();
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 4 + 'px'; };
  const bar = document.createElement('div');
  bar.className = 'bar';
  bar.innerHTML = `<span class="pen" title="editable: change the query, then Run (or Ctrl+Enter)" aria-hidden="true">✎</span><span class="title">${el.dataset.title || 'Try it'}</span><span class="prog">${main.replace(/^.*\//, "")}</span><span class="sp"></span>` +
    `<button class="btn stop" hidden><span class="sq"></span>Stop</button><button class="btn run"><span class="tri"></span>Run</button>`;
  el.prepend(bar);
  if (!ta.parentNode) el.append(ta);
  const box = document.createElement('div'); box.className = 'result'; el.append(box);
  warmer.observe(el);
  const runB = $('.run', bar), stopB = $('.stop', bar);
  // gen: the number of set() calls; a run whose query was replaced meanwhile (a gallery
  // showing another example) does not write its result in the box; idle: the end of the run
  let busy = false, editor = null, example = null, gen = 0, idle = Promise.resolve(), endRun = null;
  const value = () => editor ? editor.getValue() : ta.value;
  async function run(limit) {
    if (busy) return null;
    if (typeof limit !== "number") limit = undefined;
    busy = true; runB.disabled = true; stopB.hidden = false;
    idle = new Promise(res => { endRun = res; });
    const mine = gen;
    box.innerHTML = `<div class="head"><span class="chip wait">waiting</span></div>`; box.classList.add('show');
    const goal = value().trim().replace(/\.$/, '');
    // a gallery example, as shown: its run goal (the query, then the comparison with the expected values)
    const ex = example && goal === example.query.trim() ? example : null;
    const r = await query(main, ex ? ex.run : unicode ? `pp-unicode => (${goal})` : goal, () => { if (mine === gen) box.innerHTML = `<div class="head"><span class="chip wait">running…</span></div>`; }, limit);
    if (!ex && check) r.edited = true;
    if (mine === gen) showResult(box, r, ex);
    busy = false; runB.disabled = false; stopB.hidden = true;
    // a gallery records the result of its example (el.onresult)
    if (ex) el.onresult?.(r, ex);
    endRun();
    return r;
  }
  runB.onclick = run;
  stopB.onclick = () => { if (busy) restart('stopped'); };
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); run(); } });
  ta.addEventListener('input', fit);
  requestAnimationFrame(fit);
  // the language server's diagnostics become the editor's markers
  const checker = lsp.box(main, unicode, ds => editor && M.editor.setModelMarkers(editor.getModel(), 'elpi', ds.map(d => ({
    severity: d.severity === 1 ? M.MarkerSeverity.Error : d.severity === 2 ? M.MarkerSeverity.Warning : M.MarkerSeverity.Info,
    message: d.message, startLineNumber: d.range.start.line + 1, startColumn: d.range.start.character + 1,
    endLineNumber: d.range.end.line + 1, endColumn: d.range.end.character + 1 }))));
  // the text area becomes a Monaco editor when Monaco is loaded
  monacoReady.then(() => {
    const host = document.createElement('div'); host.className = 'editor';
    ta.replaceWith(host);
    editor = M.editor.create(host, { ...EDITOR_OPTIONS, value: ta.value, ariaLabel: `${el.dataset.title || 'Try it'}: a query on ${main}` });
    checkers.set(editor.getModel().uri.toString(), checker);
    const height = () => { host.style.height = Math.max(editor.getContentHeight() + 2, 42) + 'px'; };
    editor.onDidContentSizeChange(height); height();
    // line numbers only when the query has several lines
    const numbers = () => editor.updateOptions({ lineNumbers: editor.getModel().getLineCount() > 1 ? 'on' : 'off' });
    editor.onDidChangeModelContent(numbers); numbers();
    // the types are shown once the box has been on the screen (this starts the language server)
    host._checker = checker;
    visible.observe(host);
    // an action, not addCommand: a command would run in the last editor created
    editor.addAction({ id: 'elpi-run', label: 'Run the query', keybindings: [M.KeyMod.CtrlCmd | M.KeyCode.Enter], run });
    // the text is checked again at each change
    editor.onDidChangeModelContent(() => checker.update(editor.getValue()));
    editor.onDidFocusEditorText(() => checker.update(editor.getValue()));
  });
  const set = (g, e = null) => { gen++; example = e; if (editor) editor.setValue(g); else { ta.value = g; fit(); } };
  el._runner = { run, set, value, box, busy: () => busy, idle: () => idle };
  return el._runner;
}

// ---------------------------------------------------------------- Monaco
// Loaded after the page; the query boxes switch to it when it is there.
let M = null;
const checkers = new Map();    // model uri -> the box's checker (lsp.js)
let typesChanged = null;        // fires when a box gets its types (Monaco's Emitter)
const visible = new IntersectionObserver(es => {
  for (const e of es) if (e.isIntersecting) {
    visible.unobserve(e.target);
    e.target._checker.shown = true;
    typesChanged?.fire();
  }
}, { rootMargin: '200px 0px' });
const EDITOR_OPTIONS = {
  language: 'elpi', fontFamily: '"Mono", ui-monospace, monospace', fontSize: 13.5, lineHeight: 21,
  minimap: { enabled: false }, lineNumbers: 'off', lineNumbersMinChars: 2, glyphMargin: false, folding: false, lineDecorationsWidth: 12,
  scrollBeyondLastLine: false, wordWrap: 'on', wrappingIndent: 'indent', renderLineHighlight: 'none',
  overviewRulerLanes: 0, hideCursorInOverviewRuler: true, overviewRulerBorder: false,
  scrollbar: { vertical: 'hidden', horizontal: 'hidden', alwaysConsumeMouseWheel: false, handleMouseWheel: false },
  padding: { top: 10, bottom: 10 }, fixedOverflowWidgets: true, automaticLayout: true, contextmenu: false,
  occurrencesHighlight: 'singleFile', selectionHighlight: false, matchBrackets: 'near', tabSize: 2,
  unicodeHighlight: { ambiguousCharacters: false, invisibleCharacters: false, nonBasicASCII: false },
  inlayHints: { enabled: 'on', fontSize: 11.5, fontFamily: '"Mono", ui-monospace, monospace', padding: false },
  quickSuggestions: false, suggestOnTriggerCharacters: false, wordBasedSuggestions: 'off',
};
// the colours of hl.js (style.css, --hl-*); muted (--muted) for the types shown inline and the
// line numbers, hl (--accent) for the other occurrences of a name
const COLOURS = {
  light: { kw: 'a4317e', str: '2e7d32', com: '8a8f9c', var: '7a3fe0', num: 'c2560c', op: '3b4cca', attr: 'b26a00', ink: '26303f', bg: 'fbfaf7', muted: '7a8396', hl: '3b4cca' },
  dark:  { kw: 'f28fce', str: '9fdc8f', com: '6c7593', var: 'c3a6ff', num: 'ffb37a', op: '93a6ff', attr: 'f2c14e', ink: 'dfe3f0', bg: '12152a', muted: '8790a8', hl: '8c9bff' },
};
function monacoTheme() { M?.editor.setTheme(root.dataset.theme === 'dark' ? 'elpi-dark' : 'elpi-light'); }
const monacoReady = (async () => {
  try {
    const css = document.createElement('link'); css.rel = 'stylesheet'; css.href = 'monaco/monaco.css';
    document.head.append(css);
    M = await import('./monaco/monaco.js');
  } catch (e) { console.warn('Monaco not loaded: the query boxes stay plain text areas', e); return new Promise(() => {}); }
  M.languages.register({ id: 'elpi' });
  // the tokens of hl.js
  M.languages.setMonarchTokensProvider('elpi', {
    keywords: ['pred', 'func', 'data', 'symb', 'kind', 'type', 'typeabbrev', 'pi', 'sigma', 'accumulate', 'namespace',
      'mode', 'macro', 'is', 'not', 'if', 'std.findall', 'std.map', 'std.forall', 'std.mem', 'std.fold', 'fail', 'true'],
    tokenizer: { root: [
      [/%.*$/, 'comment'],
      [/"(?:[^"\\]|\\.)*"/, 'string'],
      [/:[a-z][a-z-]*\b/, 'attribute'],
      [/\b[A-Z_][A-Za-z0-9_']*/, 'variable'],
      [/\b\d+(?:\.\d+)?\b/, 'number'],
      [/:-|=!=>|==>|=>|\\|\|\||&&|-->|<-->|\{|\}|!/, 'operator'],
      [/[a-z][A-Za-z0-9_.'-]*[A-Za-z0-9_']|[a-z]/, { cases: { '@keywords': 'keyword', '@default': 'identifier' } }],
    ] },
  });
  M.languages.setLanguageConfiguration('elpi', { comments: { lineComment: '%' },
    wordPattern: /[A-Za-z_][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[A-Za-z_]|-?\d+(?:\.\d+)?/,
    brackets: [['(', ')'], ['[', ']'], ['{', '}']],
    autoClosingPairs: [{ open: '(', close: ')' }, { open: '[', close: ']' }, { open: '{', close: '}' }, { open: '"', close: '"' }] });
  for (const [name, c] of Object.entries(COLOURS))
    M.editor.defineTheme('elpi-' + name, { base: name === 'dark' ? 'vs-dark' : 'vs', inherit: true,
      rules: [{ token: '', foreground: c.ink }, { token: 'keyword', foreground: c.kw, fontStyle: 'bold' },
        { token: 'string', foreground: c.str }, { token: 'comment', foreground: c.com, fontStyle: 'italic' },
        { token: 'variable', foreground: c.var }, { token: 'number', foreground: c.num },
        { token: 'operator', foreground: c.op, fontStyle: 'bold' }, { token: 'attribute', foreground: c.attr, fontStyle: 'bold' }],
      colors: { 'editor.background': '#' + c.bg, 'editor.foreground': '#' + c.ink, 'focusBorder': '#00000000',
        'editorInlayHint.foreground': '#' + c.muted, 'editorInlayHint.background': '#00000000',
        'editorLineNumber.foreground': '#' + c.muted + '99', 'editorLineNumber.activeForeground': '#' + c.muted,
        'editor.wordHighlightBackground': '#' + c.hl + '24', 'editor.wordHighlightStrongBackground': '#' + c.hl + '38',
        'editor.wordHighlightBorder': '#00000000', 'editor.wordHighlightStrongBorder': '#00000000' } });
  monacoTheme();
  // hover: the type of a name and where it is defined, from the language server
  M.languages.registerHoverProvider('elpi', { async provideHover(model, pos) {
    const checker = checkers.get(model.uri.toString());
    if (!checker) return null;
    try {
      const h = await checker.hover(model.getValue(), pos.lineNumber - 1, pos.column - 1);
      if (!h || !h.value) return null;
      return { contents: [{ value: h.value }], range: h.range && new M.Range(h.range.start.line + 1, h.range.start.character + 1,
        h.range.end.line + 1, h.range.end.character + 1) };
    } catch { return null; }
  } });
  // the types shown inline (lsp.js: the hover's type of each variable and of the predicate of each goal)
  typesChanged = new M.Emitter();
  M.languages.registerInlayHintsProvider('elpi', { onDidChangeInlayHints: typesChanged.event,
    async provideInlayHints(model, range, token) {
      const checker = checkers.get(model.uri.toString());
      if (!checker?.shown) return { hints: [], dispose() {} };
      try {
        const ts = await checker.types(model.getValue(), () => token.isCancellationRequested);
        return { hints: (ts || []).map(t => ({ label: ': ' + t.label, kind: M.languages.InlayHintKind.Type,
          position: { lineNumber: t.line + 1, column: t.character + 1 } })), dispose() {} };
      } catch { return { hints: [], dispose() {} }; }
    } });
  // the other occurrences of the name under the cursor
  M.languages.registerDocumentHighlightProvider('elpi', { async provideDocumentHighlights(model, pos) {
    const checker = checkers.get(model.uri.toString());
    if (!checker) return [];
    try {
      const hs = await checker.highlights(model.getValue(), pos.lineNumber - 1, pos.column - 1);
      return hs.map(h => ({ kind: h.kind === 3 ? M.languages.DocumentHighlightKind.Write : M.languages.DocumentHighlightKind.Read,
        range: new M.Range(h.range.start.line + 1, h.range.start.character + 1, h.range.end.line + 1, h.range.end.character + 1) }));
    } catch { return []; }
  } });
  // the full code of a file: go to the definition of a name (Ctrl/Cmd+click, F12), in
  // this file (Monaco moves there) or in another (the opener below shows that file)
  M.languages.registerDefinitionProvider('elpi', { async provideDefinition(model, pos) {
    const view = checkers.get(model.uri.toString());
    if (!view?.definition) return null;
    try {
      const d = await view.definition(pos.lineNumber - 1, pos.column - 1);
      if (!d || d.builtin || !sources.has(d.file)) return null;
      fileModel(d.file, await fileText(d.file));   // Monaco needs the model of the place it goes to
      const r = d.range;
      return { uri: M.Uri.parse('file:///elpi/' + d.file), range: new M.Range(r.start.line + 1, r.start.character + 1, r.end.line + 1, r.end.character + 1) };
    } catch { return null; }
  } });
  M.editor.registerEditorOpener({ openCodeEditor(from, uri, sel) {
    const p = linkPlace(uri.with({ fragment: '1' }));
    if (!p || !sel) return false;
    const r = sel.startLineNumber !== undefined ? sel : { startLineNumber: sel.lineNumber, startColumn: sel.column, endLineNumber: sel.lineNumber, endColumn: sel.column };
    return goTo(p.file, r.startLineNumber, { start: { line: r.startLineNumber - 1, character: r.startColumn - 1 }, end: { line: r.endLineNumber - 1, character: r.endColumn - 1 } },
      excerptOf.get(from)?.() ?? from.getModel()?.uri.path.slice(6));
  } });
  M.editor.registerLinkOpener({ open(uri) {
    const p = linkPlace(uri);
    return p ? goTo(p.file, p.line, null, lastViewer) : false;
  } });
  document.fonts?.ready.then(() => M.editor.remeasureFonts());
})();

// ------------------------------------------------------------- examples
let EXAMPLES;
const secs = t => t < 10 ? t.toFixed(1) + " s" : t < 120 ? Math.round(t) + " s" : (t / 60).toFixed(1) + " min";
// The words of the mark of a gallery query, after its run (r judged by
// HRunner.judge): the comparison of the values of its variables with the
// expected ones (Harrison's results, e.expect), which the page makes after the query.
function verdict(r, e) {
  if (r.stopped) return { ok: false, text: r.msg || "stopped" };
  // a query that succeeds or fails (e.harrison: "true" when Harrison's function
  // returns true, kind "bool", or when Harrison's code succeeds, kind "run")
  if (e.harrison && !r.msg && r.verdict) {
    const did = (r.bindings[0] || "").startsWith("yes") ? "succeeds" : "fails";
    const his = e.kind === "run" ? `Harrison's code ${e.harrison === "true" ? "succeeds" : "fails"}` : `Harrison's result ${e.harrison}`;
    return r.correct ? { ok: true, text: e.kind === "run" ? `✓ ${did}, as Harrison's code does` : `✓ ${did}, as ${his}` }
                     : { ok: false, text: `✗ ${did}, but ${his}` };
  }
  if (r.correct) return { ok: true, text: "✓ succeeds, the answer is correct" };
  if (r.msg) return { ok: false, text: "✗ error" };
  if (r.verdict === "wrong") return { ok: false, text: "✗ wrong answer, expected " + e.expect };
  if (r.verdict === "unbound") return { ok: false, text: "✗ succeeds, without a value for a variable" };
  return { ok: false, text: "✗ fails" };
}
// The values of the variables of a gallery query, as Prolog shows them ("true" when it has none).
const values = r => r.bindings.length ? r.bindings.join("\n") : r.ok ? "true" : "";
// The gallery of the test examples of a file: one example at a time, the current
// one, chosen in a pull-down list of all of them (or with Previous and Next). The
// entries of the list are the names of the examples, each with, on its own line below, what changes
// from one example to the next (e.formula: the formulas of its query, whole; never
// its answer). The order: first the explanation of the current example: why it is there (why,
// for some), and which procedure of the book it runs and what to look at in its answer (look) when the gallery mixes
// several procedures (else that is said once, above: nothing is said twice); then ONE line,
// ‹ Previous · Example 12 / 57: integer_qelim 21 ▾ · Next ›, where the name opens the list; then ONE
// box: its query in Prolog style (tools/queries.mjs: the results are variables),
// whole and editable, with Run (Stop while it runs), and ONE answer area under it. Just
// before the box, one sober line gives the question the run answers, in plain words (q, from
// assets/questions.json). Nothing runs by itself: the answer area
// stays empty until Run, which computes the answer in the browser. An answer shows the values of the variables,
// then the mark in words: the page compares the values with Harrison's results (kept
// in data/examples.json, the expected values of the test), after the query; a changed
// query is run without that comparison. An example run in the page keeps its last
// answer. Run all runs every example; the entries of the list then start with their
// mark (✓ or ✗), and a summary is shown ("57/57 correct, 2 not run"). The address
// #ex/FILE/NAME shows an example (it becomes the page's address when the reader chooses one).
// An example that takes more than SLOW seconds natively (Elpi compiled,
// data/examples.json from the logs of the tests) is shown in red with that time
// (in the list too), and Run all leaves it out: in the browser it is several times
// slower. Choosing it shows a warning and a "Run anyway" button (time limit
// LONG_LIMIT) in the answer area. An example of tests/NAME-slow.elpi (not run by the sources' test.sh)
// has its own words: e.line on the example, e.note in the warning, and its own time
// limit, e.limit minutes. The examples named in the attribute data-nobrowser="NAME|NAME"
// of the gallery give a wrong result or an error in the browser only (data-why says
// why), and those of data-nojs (data-why-js) in the JavaScript build of Elpi only:
// they are shown the same way, with that reason.
const galleries = new Map();   // file -> choose(name): shows that example of the gallery
// how the example boxes work, said once, in the first gallery of the page
const HOW = `<b>How the example boxes work.</b> Choose an example in the list (each entry gives its name and, when the name is not enough, its formulas) or with <b>Previous</b> and <b>Next</b>. Just above its Elpi query, a line gives the question that running it answers, in words. The query is in a box you can edit; its results are variables. Nothing runs by itself: <b>Run</b> computes the answer in your browser, with Elpi compiled to WebAssembly (or JavaScript), and shows it under the box with the time it took on your machine. An answer gives the values of the variables, then the page compares them with the results of Harrison\x27s programs: <i>✓ succeeds, the answer is correct</i>, or <i>✗ wrong answer</i> with the expected values, or <i>✗ fails</i> when the query has no solution. A query with no variable is a question: its answer is <i>yes (the query succeeds)</i> or <i>no (the query fails)</i>, compared with Harrison's result or with what Harrison's code does. If you change the query, Run gives its answer without the comparison. <b>Run all</b> runs every example of the chapter in your browser and marks each one in the list with ✓ or ✗.`;
async function examples(el) {
  EXAMPLES ??= await fetch("data/examples.json").then(r => r.json());
  const js = await ready.then(b => b === "js", () => false);
  const names = a => (a || "").split("|").filter(Boolean);
  const file = el.dataset.file;
  const { main, examples: list } = EXAMPLES[file];
  const nojs = new Set(js ? names(el.dataset.nojs) : []), nob = new Set([...names(el.dataset.nobrowser), ...nojs]);
  const why = e => nojs.has(e.name) ? el.dataset.whyJs : el.dataset.why;
  const isNob = e => nob.has(e.name), isSlow = e => e.native > SLOW && !isNob(e), left = e => isSlow(e) || isNob(e);
  const slow = list.filter(isSlow).length, notRun = slow + nob.size;
  // what all the examples share is said once, above the list: the procedure and what to look at
  // (look) when it is the same for all; the way the boxes work in full in the first gallery only
  const oneLook = new Set(list.map(e => e.look)).size === 1, first = el === $(".examples");
  if (first) el.id = "how-examples";
  el.innerHTML = `<div class="eh"><h4>All ${list.length} test examples</h4><span class="score"></span><span class="sp"></span>` +
    `<button class="iconbtn runall">Run all</button></div>` +
    `<p class="explain">${el.dataset.intro}${oneLook ? " " + esc(list[0].look) : ""}</p>` +
    `<p class="explain">${first ? HOW : `Choose an example in the list or with <b>Previous</b> and <b>Next</b>; <b>Run</b> computes its answer in your browser (<a href="#how-examples">how these example boxes work</a>).`}` +
    (slow ? ` <span class="slowrule">${slow === 1 ? "One example, in red, takes" : `${slow} examples, in red, take`} more than ${SLOW} s natively (compiled Elpi; the time is shown with it). In the browser they would take several times longer, so <b>Run all</b> leaves them out; choose one, then run it anyway if you wish.</span>` : "") +
    [...new Set(list.filter(isNob).map(why))].map(w => { const k = list.filter(e => isNob(e) && why(e) === w).length;
      return ` <span class="slowrule">${k === 1 ? "One example, in red, does" : `${k} examples, in red, do`} not run here: ${w} <b>Run all</b> leaves ${k === 1 ? "it" : "them"} out.</span>`; }).join("") +
    `</p><div class="exabout"></div><div class="expick"><button class="iconbtn prev" aria-label="Previous example">‹<span class="w"> Previous</span></button>` +
    `<button class="iconbtn exmenu expos" aria-expanded="false" aria-controls="exlist-${file}" title="Choose another example"></button>` +
    `<button class="iconbtn next" aria-label="Next example"><span class="w">Next </span>›</button></div>` +
    `<ol class="exlist" id="exlist-${file}" role="listbox" aria-label="The examples" hidden></ol>` +
    `<p class="exquest"></p>` +
    `<div class="runner" data-main="${main}" data-title="Example"><textarea></textarea></div>`;
  const menuB = $(".exmenu", el), menu = $(".exlist", el), prevB = $(".prev", el), nextB = $(".next", el), pos = $(".expos", el), about = $(".exabout", el), quest = $(".exquest", el);
  const rb = $(".runner", el), r = makeRunner(rb), score = $(".score", el);
  const limit = e => e.limit ? e.limit * 60000 : LONG_LIMIT;
  const slowText = e => isNob(e) ? "not run here" : e.line ?? secs(e.native) + " natively";
  // the name of an example with its formulas (what changes from one example to the next)
  // the last result of each example run in the page (null: not run here), and the ones running
  const results = list.map(() => null), running = new Set();
  // the entries of the list: number, name and formulas, and in front the mark of the last run (✓ ✗, … while it runs);
  // a red example has its time (or "not run here") after them
  // the list opens under the buttons (its entries wrap, nothing is cut) and closes once an entry is chosen
  const openMenu = on => { menu.hidden = !on; menuB.setAttribute("aria-expanded", on); menuB.textContent = `Example ${cur + 1} / ${list.length}: ${list[cur].shown ?? list[cur].name} ${on ? "▴" : "▾"}`;
    if (on) opts[cur].scrollIntoView({ block: "nearest" }); };
  menuB.onclick = () => openMenu(menu.hidden);
  const opts = list.map((e, i) => {
    const o = document.createElement("li");
    o.className = "exopt" + (left(e) ? " slow" : ""); o.dataset.i = i; o.dataset.name = e.name;
    o.setAttribute("role", "option"); o.tabIndex = 0;
    o.onclick = () => { pick(i); openMenu(false); };
    o.onkeydown = ev => { if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); o.click(); } };
    menu.append(o);
    return o;
  });
  function label(i) {
    const e = list[i], res = results[i], o = opts[i];
    const v = res && verdict(res, e);
    o.classList.toggle("pass", !!v?.ok); o.classList.toggle("fail", !!v && !v.ok);
    // the name on one line, the formulas on their own line below (indented, whole)
    o.textContent = `${running.has(i) ? "… " : v ? (v.ok ? "✓ " : "✗ ") : ""}${i + 1}. ${e.shown ?? e.name}${left(e) ? ` (${slowText(e)})` : ""}`;
    if (e.formula) { const f = document.createElement("span"); f.className = "exf"; f.textContent = e.formula; o.append(f); }
  }
  list.forEach((e, i) => label(i));
  let cur = 0;
  // the answer area of the current example: its last answer computed in the page, else (a red
  // example) the warning and Run anyway, else nothing (empty until the reader presses Run)
  function answer() {
    const i = cur, e = list[i];
    if (running.has(i)) { r.box.innerHTML = `<div class="head"><span class="chip wait">running…</span></div>`; r.box.dataset.status = "running"; r.box.classList.add("show"); return; }
    if (results[i]) showResult(r.box, results[i], e);
    else if (left(e)) warn(e).onclick = () => runInBox(i, isSlow(e) ? limit(e) : undefined);
    else { r.box.innerHTML = ""; r.box.classList.remove("show"); delete r.box.dataset.status; }
  }
  function warn(e) {
    r.box.innerHTML = isNob(e) ? `<div class="note slownote">This example does not run here: ${why(e)} <button class="iconbtn anyway">Run anyway</button></div>` :
      e.note ? `<div class="note slownote">${e.note} If you run it anyway, the page waits for it up to ${limit(e) / 60000} minutes (Stop ends it). <button class="iconbtn anyway">Run anyway</button></div>` :
      `<div class="note slownote">This example takes ${secs(e.native)} natively (compiled Elpi). In the browser it is several times slower: it may take minutes, and the page waits for it (up to ${LONG_LIMIT / 60000} minutes; Stop ends it). <button class="iconbtn anyway">Run anyway</button></div>`;
    r.box.dataset.status = "slow"; r.box.classList.add("show");
    return $(".anyway", r.box);
  }
  // the result of a run of example I (in the box, or by Run all)
  function record(i, res) {
    running.delete(i);
    if (res && !res.edited) results[i] = res;
    label(i);
  }
  rb.onresult = (res, e) => record(list.indexOf(e), res);
  // runs example I in the box (after the run in progress there, if any)
  async function runInBox(i, lim) {
    running.add(i); label(i);
    if (r.busy()) await r.idle();
    if (cur !== i) { running.delete(i); label(i); return; }
    if (!await r.run(lim)) { running.delete(i); label(i); answer(); }
  }
  // shows example I: its place, name and formulas, what it asks, its query, its answer
  function choose(i) {
    const e = list[cur = i];
    opts.forEach((o, j) => { o.classList.toggle("cur", j === i); o.setAttribute("aria-selected", j === i); });
    prevB.disabled = i === 0; nextB.disabled = i === list.length - 1;
    openMenu(false);
    pos.classList.toggle("slow", left(e));
    pos.dataset.name = e.name;
    about.innerHTML = "";
    for (const t of [e.why, oneLook ? null : e.look].filter(Boolean)) { const p = document.createElement("p"); p.textContent = /[.?!)]$/.test(t) ? t : t + "."; about.append(p); }
    about.hidden = !about.childElementCount;
    // the question the run answers, just before the box
    quest.innerHTML = `<span class="ql">Question</span> `; quest.append(/[.?)]$/.test(e.q) ? e.q : e.q + ".");
    r.set(e.query, e);
    answer();
  }
  const pick = i => { choose(i); history.replaceState(history.state, "", `#ex/${file}/${encodeURIComponent(list[i].name)}`); };
  prevB.onclick = () => cur > 0 && pick(cur - 1);
  nextB.onclick = () => cur < list.length - 1 && pick(cur + 1);
  choose(0);
  galleries.set(file, name => { const i = list.findIndex(e => e.name === name); if (i >= 0) choose(i); return i >= 0; });
  let stopAll = false;
  const runAll = $(".runall", el);
  runAll.onclick = async () => {
    if (runAll.dataset.on) { stopAll = true; restart("stopped"); return; }
    runAll.dataset.on = 1; runAll.textContent = "Stop"; stopAll = false;
    let pass = 0, done = 0;
    for (const [i, e] of list.entries()) {
      if (stopAll) break;
      if (left(e)) continue;
      running.add(i); label(i);
      const res = await query(main, e.run);
      if (res.stopped && stopAll) { running.delete(i); label(i); break; }
      record(i, res); done++; if (res.correct) pass++;
      if (i === cur && r.value().trim().replace(/\.$/, "") === e.query.trim() && !r.busy()) showResult(r.box, res, e);
      score.textContent = `${pass}/${done} correct` + (notRun ? `, ${notRun} not run` : "");
    }
    delete runAll.dataset.on; runAll.textContent = "Run all";
  };
}

// --------------------------------------------------------------- sources
// The full code of a file: a read-only Monaco editor (a highlighted <pre> until
// Monaco is loaded), connected to the language server (lsp.file): pointing at a
// name shows its type, its documentation and where it is defined; a click on a
// name (or Ctrl/Cmd+click, or F12) goes to its definition, in this file or in the
// full code of another chapter. Each jump is a step of the browser's history
// (#code/FILE/LINE), so Back returns, as does the "← back" link above the code.
let lastViewer = null;         // the code the mouse is over (the links of its hovers come back there): a file
                               // (its full code) or an excerpt ({excerpt: true, el, file, line})
const texts = new Map();       // file -> the promise of its text
const fileText = f => { if (!texts.has(f)) texts.set(f, fetch('elpi/' + f).then(r => r.text())); return texts.get(f); };
// the model of the full code of a file (made by the first one that needs it: the full code, or a jump to it)
const fileModel = (f, text) => { const uri = M.Uri.parse('file:///elpi/' + f); return M.editor.getModel(uri) ?? M.editor.createModel(text.replace(/\n$/, ''), 'elpi', uri); };
const sources = new Map();     // file -> {el, open(): Promise<editor>, back}
function source(el) {
  const f = el.dataset.file;
  el.innerHTML = `<summary>Full source <code>${f}</code><span class="meta">loading…</span></summary>`;
  const back = document.createElement('a');
  back.className = 'code-back'; back.href = '#'; back.hidden = true;
  back.onclick = e => { e.preventDefault(); history.back(); };
  let text, editor = null, made = null;
  const meta = () => { if (text) $('.meta', el).textContent = `${text.split('\n').length - 1} lines${el.open ? '' : ' · click to open'}`; };
  const loaded = fileText(f).then(t => {
    text = t;
    meta();
    if (el.open) fill();
  });
  const fill = () => {
    if (!text || made) return made;
    const pre = document.createElement('pre');
    pre.className = 'code lines';
    pre.innerHTML = withLines(highlight(text.replace(/\n$/, '')));
    el.append(back, pre);
    made = monacoReady.then(() => {
      const host = document.createElement('div'); host.className = 'code-view';
      pre.replaceWith(host);
      const model = fileModel(f, text);
      const view = lsp.file(f);
      view.ready;              // the server checks the file now: the first hover comes sooner
      checkers.set(model.uri.toString(), view);
      editor = M.editor.create(host, { ...EDITOR_OPTIONS, model, readOnly: true, domReadOnly: true,
        lineNumbers: 'on', lineNumbersMinChars: 3, wordWrap: 'off', inlayHints: { enabled: 'off' }, padding: { top: 8, bottom: 8 },
        scrollbar: { vertical: 'auto', horizontal: 'auto', alwaysConsumeMouseWheel: false },
        ariaLabel: `The full code of ${f}, read only` });
      const height = () => { host.style.height = Math.min(editor.getContentHeight() + 2, 640) + 'px'; };
      editor.onDidContentSizeChange(height); height();
      host.addEventListener('mouseenter', () => { lastViewer = f; });
      // a click on a name (not a variable) defined elsewhere goes to its definition
      editor.onMouseUp(async e => {
        const ev = e.event, pos = e.target.position;
        if (!ev.leftButton || ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey || !pos) return;
        if (e.target.type !== M.editor.MouseTargetType.CONTENT_TEXT || !editor.getSelection().isEmpty()) return;
        const w = model.getWordAtPosition(pos);
        if (!w || /^[A-Z_]/.test(w.word)) return;
        const d = await view.definition(pos.lineNumber - 1, pos.column - 1).catch(() => null);
        if (!d || d.builtin) return;
        const r = d.range;
        if (d.file === f && r.start.line === pos.lineNumber - 1 && r.start.character <= pos.column - 1 && pos.column - 1 <= r.end.character) return;
        goTo(d.file, d.line, r, f);
      });
      return editor;
    });
    return made;
  };
  el.addEventListener('toggle', () => { if (el.open) fill(); meta(); });
  sources.set(f, { el, back, async open() { el.open = true; await loaded; return fill(); }, top: () => editor ? editor.getVisibleRanges()[0]?.startLineNumber ?? 1 : 1 });
}
// shows LINE of FILE, marked (range: the name to select, in the server's coordinates);
// from: the place to go back to, for the "← back" link
let marked = null;
async function show(file, line, range, from) {
  const s = sources.get(file);
  if (!s) return null;
  const editor = await s.open();
  for (const x of sources.values()) x.back.hidden = true;
  if (from) { s.back.hidden = false; s.back.textContent = from.text ? '← back to the text' : from.excerpt ? `← back to the excerpt (${from.file}, line ${from.line})` : `← back to ${from.file}, line ${from.line}`; }
  s.el.scrollIntoView({ block: 'start', behavior: 'instant' });   // a jump (the page's smooth scrolling would still run at Back)
  editor.revealLineInCenter(line);
  const r = range ? new M.Range(range.start.line + 1, range.start.character + 1, range.end.line + 1, range.end.character + 1)
                  : new M.Range(line, 1, line, 1);
  editor.setSelection(r);
  marked?.clear();
  marked = editor.createDecorationsCollection([{ range: new M.Range(line, 1, line, 1), options: { isWholeLine: true, className: 'code-target' } }]);
  return editor;
}
// a jump from FROM: the full code of a file (its name) or an excerpt or a name in the
// text ({excerpt: true, el, file, line}, text: true for a name): a new step of the history; the current step remembers where the
// reader was (the first line shown, the page's scroll; for an excerpt, its place on
// the screen, since opening a full code above it moves it on the page)
const BACK_TO = '.excerpt, code.named';   // the places of the text a jump comes back to
function goTo(file, line, range, fromWhere) {
  if (!sources.has(file)) return false;
  let from = null;
  if (fromWhere?.excerpt) {
    from = { excerpt: true, text: fromWhere.text, file: fromWhere.file, line: fromWhere.line };
    history.replaceState({ code: { excerpt: $$(BACK_TO).indexOf(fromWhere.el), y: fromWhere.el.getBoundingClientRect().top } }, '');
  } else if (sources.has(fromWhere)) {
    from = { file: fromWhere, line: sources.get(fromWhere).top() };
    history.replaceState({ code: { ...history.state?.code, file: fromWhere, top: from.line, scroll: scrollY } }, '');
  }
  history.pushState({ code: { file, line, range, from } }, '', `#code/${file}/${line}`);
  show(file, line, range, from);
  return true;
}
// the page's scroll after Back is the one remembered here, not the browser's
history.scrollRestoration = 'manual';
addEventListener('popstate', async e => {
  const c = e.state?.code;
  // back to an excerpt: the page where it was
  if (c?.excerpt !== undefined) {
    for (const x of sources.values()) x.back.hidden = true;
    marked?.clear();
    const el = $$(BACK_TO)[c.excerpt];
    if (el) scrollBy({ top: el.getBoundingClientRect().top - c.y, behavior: 'instant' });
    return;
  }
  if (!c) { for (const x of sources.values()) x.back.hidden = true; marked?.clear(); return; }
  const editor = c.line ? await show(c.file, c.line, c.range, c.from) : await sources.get(c.file)?.open();
  if (!c.line) { for (const x of sources.values()) x.back.hidden = true; marked?.clear(); }
  if (editor && c.top) { editor.setScrollTop(editor.getTopForLineNumber(c.top)); scrollTo({ top: c.scroll, behavior: 'instant' }); }
});
// #code/FILE/LINE: the place of a definition (links of the hovers, the address of a jump)
const codePlace = s => { const m = /^#code\/(.+)\/(\d+)$/.exec(s); return m && { file: m[1], line: +m[2] }; };
// the links of the hovers are file:///elpi/FILE#LINE
const linkPlace = uri => uri.scheme === 'file' && uri.path.startsWith('/elpi/') && /^\d+$/.test(uri.fragment)
  ? { file: uri.path.slice(6), line: +uri.fragment } : null;

// -------------------------------------------------------------- excerpts
// A piece of a source file, data-src="FILE:RANGES" (e.g. prop.elpi:169,175-177):
// its text is taken from the file itself when the page loads, so that it is
// always the file's, with the file's line numbers ('⋮' where lines are left out).
// It is a highlighted <pre> first, and becomes a read-only Monaco editor when it
// comes near the screen: the hovers, the other occurrences of a name and the
// jumps to a definition are those of the full code of the file (the same document
// of the language server, positions moved to the file's lines); a click on a name
// defined elsewhere shows it in the full code of its file, with Back.
const excerptOf = new WeakMap();   // editor -> () => {excerpt: true, el, file, line}, for the jumps
let nextExcerpt = 1;
const near = new IntersectionObserver(es => {
  for (const e of es) if (e.isIntersecting && e.target._make) { near.unobserve(e.target); e.target._make(); }
}, { rootMargin: '600px 0px' });
function excerpt(pre) {
  const [file, ranges] = pre.dataset.src.split(':');
  const numbers = [];          // the file's line (from 1) of each line of the excerpt, null for a gap
  for (const r of ranges.split(',')) {
    const [a, b = a] = r.split('-').map(Number);
    if (numbers.length) numbers.push(null);
    for (let n = a; n <= b; n++) numbers.push(n);
  }
  const wrap = document.createElement('div');
  wrap.className = 'excerpt';
  wrap.innerHTML = `<a class="cap" href="#code/${file}/${numbers[0]}" title="Show it in the full code of ${file}">${file}</a>`;
  pre.replaceWith(wrap);
  pre.className = 'code lines';
  wrap.append(pre);
  const here = () => ({ excerpt: true, el: wrap, file, line: numbers[0] });
  $('.cap', wrap).onclick = e => { e.preventDefault(); goTo(file, numbers[0], null, here()); };
  fileText(file).then(t => {
    const lines = t.split('\n');
    const text = numbers.map(n => n ? lines[n - 1] : '').join('\n');
    pre.innerHTML = withLines(highlight(text), numbers.map(n => n ?? '⋮'));
    wrap._make = () => monacoReady.then(() => make(text));
    near.observe(wrap);
  });
  // the file's line (from 0) of the excerpt's line I (from 0), and back
  const real = i => numbers[i] ? numbers[i] - 1 : null;
  const mine = l => { const i = numbers.indexOf(l + 1); return i < 0 ? null : i; };
  const moveRange = r => r && mine(r.start.line) !== null && mine(r.end.line) !== null
    ? { start: { ...r.start, line: mine(r.start.line) }, end: { ...r.end, line: mine(r.end.line) } } : null;
  function make(text) {
    const base = lsp.file(file);
    const view = {
      async hover(_t, line, character) {
        if (real(line) === null) return null;
        const h = await base.hover(null, real(line), character);
        return h && { value: h.value, range: moveRange(h.range) };
      },
      async highlights(_t, line, character) {
        if (real(line) === null) return [];
        return (await base.highlights(null, real(line), character)).map(h => ({ ...h, range: moveRange(h.range) })).filter(h => h.range);
      },
      definition: (line, character) => real(line) === null ? Promise.resolve(null) : base.definition(real(line), character),
    };
    const host = document.createElement('div'); host.className = 'code-view';
    const model = M.editor.createModel(text, 'elpi', M.Uri.parse(`file:///elpi/${file}?excerpt=${nextExcerpt++}`));
    checkers.set(model.uri.toString(), view);
    const editor = M.editor.create(host, { ...EDITOR_OPTIONS, model, readOnly: true, domReadOnly: true,
      lineNumbers: n => String(numbers[n - 1] ?? '⋮'), lineNumbersMinChars: 3, wordWrap: 'off', inlayHints: { enabled: 'off' },
      padding: { top: 10, bottom: 10 }, scrollbar: { vertical: 'hidden', horizontal: 'auto', horizontalScrollbarSize: 8, alwaysConsumeMouseWheel: false },
      ariaLabel: `${file}, lines ${ranges}, read only` });
    excerptOf.set(editor, here);
    editor.createDecorationsCollection(numbers.flatMap((n, i) => n ? [] : [{ range: new M.Range(i + 1, 1, i + 1, 1), options: { isWholeLine: true, className: 'excerpt-gap' } }]));
    pre.replaceWith(host);
    const height = () => { host.style.height = editor.getContentHeight() + 'px'; };
    editor.onDidContentSizeChange(height); height();
    host.addEventListener('mouseenter', () => { lastViewer = here(); });
    // a click on a name (not a variable) defined elsewhere goes to its definition
    editor.onMouseUp(async e => {
      const ev = e.event, pos = e.target.position;
      if (!ev.leftButton || ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey || !pos) return;
      if (e.target.type !== M.editor.MouseTargetType.CONTENT_TEXT || !editor.getSelection().isEmpty()) return;
      const w = model.getWordAtPosition(pos);
      if (!w || /^[A-Z_]/.test(w.word) || real(pos.lineNumber - 1) === null) return;
      const d = await view.definition(pos.lineNumber - 1, pos.column - 1).catch(() => null);
      if (!d || d.builtin) return;
      const r = d.range;
      if (d.file === file && r.start.line === real(pos.lineNumber - 1) && r.start.character <= pos.column - 1 && pos.column - 1 <= r.end.character) return;
      goTo(d.file, d.line, r, { ...here(), line: numbers[pos.lineNumber - 1] });
    });
    return editor;
  }
}

// --------------------------------------------------------- names in the text
// The code written in the text (<code>…</code>) is too short to be checked by the
// language server; when it starts with a name declared in the sources
// (data/decls.json, made by tools/extract.mjs: symb, data, typeabbrev, pred, func,
// declared in one file only), pointing at it shows the declaration, its comment
// and a link to it in the full code of its file.
async function namesInText() {
  const decls = await fetch('data/decls.json').then(r => r.json()).catch(() => ({}));
  for (const c of $$('section.chapter code')) {
    if (c.closest('pre, .runner, .examples, a')) continue;
    const m = /^\(?([a-z][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[a-z]|&&|\|\||-->|<-->)\)?(?=\s|$|\()/.exec(c.textContent.trim());
    if (m && decls[m[1]]) { c.classList.add('named'); c.dataset.name = m[1]; }
  }
  const tip = document.createElement('div');
  tip.className = 'name-tip'; tip.hidden = true; tip.setAttribute('role', 'tooltip');
  document.body.append(tip);
  let timer = null, current = null;
  const hide = () => { clearTimeout(timer); timer = setTimeout(() => { tip.hidden = true; current = null; }, 250); };
  const show = c => {
    clearTimeout(timer);
    if (current === c) return;
    current = c;
    const d = decls[c.dataset.name];
    tip.innerHTML = `<pre>${highlight(d.sig)}</pre>${d.doc ? `<p>${esc(d.doc)}</p>` : ''}` +
      `<p class="where">Declared in <a href="#code/${d.file}/${d.line}">${d.file}, line ${d.line}</a></p>`;
    $('a', tip).onclick = e => { e.preventDefault(); tip.hidden = true; current = null; goTo(d.file, d.line, null, { excerpt: true, text: true, el: c, file: d.file, line: d.line }); };
    tip.hidden = false;
    const r = c.getBoundingClientRect(), w = tip.offsetWidth;
    tip.style.left = Math.max(8, Math.min(scrollX + r.left, scrollX + document.documentElement.clientWidth - w - 8)) + 'px';
    tip.style.top = scrollY + r.bottom + 6 + 'px';
  };
  document.addEventListener('mouseover', e => {
    const c = e.target.closest?.('code.named');
    if (c) show(c);
    else if (e.target.closest?.('.name-tip')) clearTimeout(timer);
    else if (current) hide();
  });
}

// ------------------------------------------------------------------- TOC
function toc() {
  const links = $$('nav.toc a[href^="#"]');
  const map = new Map(links.map(a => [a.getAttribute('href').slice(1), a]));
  const io = new IntersectionObserver(es => {
    for (const e of es) if (e.isIntersecting) { links.forEach(a => a.classList.remove('active')); map.get(e.target.id)?.classList.add('active'); }
  }, { rootMargin: '-30% 0px -60% 0px' });
  for (const id of map.keys()) { const s = document.getElementById(id); if (s) io.observe(s); }
  // the button opens and closes the contents drawer (at every width: vertical layout); a click on a link closes it
  const btn = $(".toc-button");
  const setOpen = o => { document.body.classList.toggle("toc-open", o); btn?.setAttribute("aria-expanded", String(o)); };
  btn?.addEventListener("click", () => setOpen(!document.body.classList.contains("toc-open")));
  links.forEach(a => a.addEventListener("click", () => setOpen(false)));
}

// ------------------------------------------------------------------ boot
$$('pre.elpi[data-src]').forEach(excerpt);
buildTrees();
for (const f of $$('figure.stepper')) stepper(f);
const hero = $('.hero-art');
if (hero) stepper(hero, { auto: true, loop: true, delay: 2200, capEl: $('.cap', hero), dim: true });
$$('.runner').forEach(makeRunner);
const galleryMade = new Map($$('.examples').map(el => [el.dataset.file, examples(el)]));
const whenGallery = f => (galleryMade.get(f) ?? Promise.resolve()).then(() => galleries.get(f));
$$('details.src').forEach(source);
toc();
namesInText();
// an address #code/FILE/LINE shows that line of the full code of FILE
{ const p = codePlace(location.hash); if (p && sources.has(p.file)) { history.replaceState({ code: p }, ''); show(p.file, p.line); } }
// an address #ex/FILE/NAME shows that example of the gallery of FILE
{ const m = /^#ex\/([^/]+)\/(.+)$/.exec(location.hash);
  if (m) whenGallery(m[1]).then(choose => { if (choose?.(decodeURIComponent(m[2]))) $(`.examples[data-file="${m[1]}"]`).scrollIntoView({ block: "start" }); }); }

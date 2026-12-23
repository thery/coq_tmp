// lsp.js: the language server of Elpi (elpi-webrunner/elpi-lsp-web.js) in a
// Web Worker, for the query boxes: errors underlined as you type, types on hover.
//
// The server checks documents, that is programs, and there are no files: a
// program of several files is checked when the client has opened all of them.
// So the server is started at the first focus or hover of a box; the box opens
// the file it runs against and the files that file accumulates, directly or not
// (file:///elpi/PATH, PATH as in files.json), each once; and the box becomes a
// small program of its own, next to the file it runs against:
//
//   line 0   accumulate "prop-examples". pred query-box.
//   line 1   query-box :- pp-unicode => (
//   line 2…  the text of the box
//   last     ).
//
// The box's text starts at line 2, column 0: a position in the box is the same
// position two lines down in that document. Diagnostics before the box's text
// (e.g. an error in an accumulated file, reported on the accumulate line) are
// not shown, nor the warnings about variables that occur once (normal in a
// query); the ones after it (e.g. a parenthesis left open, found at the final
// ").") are shown on the last character of the box's text.
const PREFIX_LINES = 2;
let worker = null, ready = null, nextId = 1, nextBox = 1;
const pending = new Map();
const boxes = new Map();       // uri -> {onDiagnostics, version}

function post(msg) { worker.postMessage({ jsonrpc: '2.0', ...msg }); }
function send(method, params) {
  return new Promise((resolve, reject) => {
    const id = nextId++;
    pending.set(id, { resolve, reject });
    post({ id, method, params });
  });
}

function start() {
  if (ready) return ready;
  worker = new Worker('elpi-webrunner/elpi-lsp-web.js');
  worker.onmessage = ({ data }) => {
    if (data.id !== undefined && pending.has(data.id)) {
      const { resolve, reject } = pending.get(data.id);
      pending.delete(data.id);
      data.error ? reject(new Error(data.error.message || 'error of the language server')) : resolve(data.result);
    } else if (data.method === 'textDocument/publishDiagnostics') {
      boxes.get(data.params.uri)?.onDiagnostics(data.params.diagnostics, data.params.version);
    }
  };
  worker.onerror = e => {
    console.warn('[elpi-lsp]', e.message);
    for (const { reject } of pending.values()) reject(new Error('the language server failed'));
    pending.clear();
  };
  ready = (async () => {
    await send('initialize', { processId: null, rootUri: null, capabilities: {}, initializationOptions: { maxErrors: 100 } });
    post({ method: 'initialized', params: {} });
    return fetch('elpi/files.json').then(r => r.json());
  })();
  return ready;
}

// a/b/../c -> a/c
function normalize(p) {
  const parts = [];
  for (const x of p.split('/')) { if (x === '..') parts.pop(); else if (x !== '.' && x !== '') parts.push(x); }
  return parts.join('/');
}
// Opens the file PATH and, first, the ones it accumulates (found next to it, then
// at the top, as runner.js does); every file is opened once.
const opened = new Map();      // path -> promise
function openFile(list, path) {
  if (!opened.has(path)) opened.set(path, (async () => {
    const text = await fetch('elpi/' + path).then(r => r.text());
    const dir = path.replace(/[^/]*$/, '');
    for (const m of text.matchAll(/^accumulate\s+(?:"([^"]+)"|([^\s"]+?))\s*\.(?:\s|$)/gm)) {
      const name = m[1] || m[2], u = name.endsWith('.elpi') ? name : name + '.elpi';
      const dep = [normalize(dir + u), normalize(u)].find(p => list.includes(p));
      if (dep) await openFile(list, dep);
    }
    post({ method: 'textDocument/didOpen', params: { textDocument: { uri: 'file:///elpi/' + path, languageId: 'elpi', version: 1, text } } });
  })());
  return opened.get(path);
}

// main: the file the box runs against (a path of files.json or its bare name);
// unicode: the box runs its query under pp-unicode.
// Returns {update(text), hover(line, character)}; onDiagnostics gets the
// diagnostics in the coordinates of the box.
export function box(main, unicode, onDiagnostics) {
  let uri = null, opening = null, version = 0, timer = null, last = null;
  const texts = new Map();     // version -> the box's text, to map the diagnostics of that version
  const doc = text => {
    const name = main.replace(/^.*\//, '').replace(/\.elpi$/, '');
    return `accumulate "${name}". pred query-box.\nquery-box :- ${unicode ? 'pp-unicode => ' : ''}(\n${text.trim().replace(/\.$/, '')}\n).\n`;
  };
  const filter = (ds, v) => {
    const lines = (texts.get(v) ?? last ?? '').trim().replace(/\.$/, '').split('\n');
    const end = { line: lines.length - 1, character: lines[lines.length - 1].length };
    const after = p => p.line - PREFIX_LINES > end.line;
    const pos = p => after(p) ? end : { line: p.line - PREFIX_LINES, character: p.character };
    return ds.filter(d => d.range.start.line >= PREFIX_LINES && !/linear/i.test(d.message) && d.code !== 'LinearVariable')
      .map(d => after(d.range.start)
        ? { ...d, range: { start: { line: end.line, character: Math.max(0, end.character - 1) }, end } }
        : { ...d, range: { start: pos(d.range.start), end: pos(d.range.end) } });
  };
  // the box's document, opened once (with the files it needs)
  function open() {
    opening ??= (async () => {
      const list = await start();
      const path = list.find(f => f === main) || list.find(f => f.endsWith('/' + main)) || main;
      await openFile(list, path);
      uri = `file:///elpi/${path.replace(/[^/]*$/, '')}query-box-${nextBox++}.elpi`;
      boxes.set(uri, { onDiagnostics: (ds, v) => onDiagnostics(filter(ds, v)) });
      texts.set(++version, last);
      post({ method: 'textDocument/didOpen', params: { textDocument: { uri, languageId: 'elpi', version, text: doc(last) } } });
    })();
    return opening;
  }
  // sends the text if it is not the last one sent
  function sync() {
    if (texts.get(version) === last) return;
    texts.delete(version - 1);
    texts.set(++version, last);
    post({ method: 'textDocument/didChange', params: { textDocument: { uri, version }, contentChanges: [{ text: doc(last) }] } });
  }
  return {
    // the text changed (or the box got the focus): check it again, after a short pause
    update(text) {
      last = text;
      clearTimeout(timer);
      timer = setTimeout(async () => { await open(); sync(); }, 250);
    },
    async hover(text, line, character) {
      if (last === null) last = text;
      await open();
      const r = await send('textDocument/hover', { textDocument: { uri }, position: { line: line + PREFIX_LINES, character } });
      if (!r || !r.contents) return null;
      const c = r.contents;
      const value = typeof c === 'string' ? c : Array.isArray(c) ? c.map(x => x.value ?? x).join('\n\n') : c.value;
      const range = r.range && { start: { ...r.range.start, line: r.range.start.line - PREFIX_LINES },
                                 end: { ...r.range.end, line: r.range.end.line - PREFIX_LINES } };
      return { value, range };
    },
  };
}

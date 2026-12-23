// lsp.js: the language server of Elpi (elpi-webrunner/elpi-lsp-web.js) in a
// Web Worker, for the query boxes: errors underlined as you type, types inline
// and on hover, where a name is defined, the other occurrences of a variable.
//
// The server of elpi-webrunner 4.1.3 answers hover, definition, documentHighlight
// and semanticTokens (and sends diagnostics); it has no inlay hints, completion
// or code lens ("unsupported request"). The types shown inline are its hover
// answers: for each variable of the box (first occurrence) and for the predicate
// of each goal, the type the hover gives, unless it is a name of Elpi's own library.
//
// The server checks documents, that is programs, and there are no files: a
// program of several files is checked when the client has opened all of them.
// So each box opens, when it first comes near the screen (or gets the focus),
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

// The requests for the types shown inline in the boxes (many, in the background,
// for each box that comes near the screen) go one at a time, so that the server
// answers the reader's own requests (hover, definition) after one of them at most.
let background = Promise.resolve();
function sendLater(method, params) {
  const p = background.then(() => send(method, params));
  background = p.catch(() => {});
  return p;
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
const fileTexts = new Map();   // path -> its text
function openFile(list, path) {
  if (!opened.has(path)) opened.set(path, (async () => {
    const text = await fetch('elpi/' + path).then(r => r.text());
    fileTexts.set(path, text);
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

// The name at (line, character) of TEXT, or null.
const NAME = /[A-Za-z_][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[A-Za-z_]/g;
function nameAt(text, line, character) {
  for (const m of (text.split('\n')[line] || '').matchAll(NAME))
    if (m.index <= character && character <= m.index + m[0].length) return m[0];
  return null;
}
// The server's range of a definition covers the whole declaration (its attributes,
// e.g. :nooc on the line before, included): the range of NAME in it, if found.
function narrow(path, range, name) {
  const lines = (fileTexts.get(path) || '').split('\n');
  for (let k = range.start.line; name && k <= range.end.line && k < lines.length; k++)
    for (const m of lines[k].matchAll(NAME))
      if (m[0] === name) return { start: { line: k, character: m.index }, end: { line: k, character: m.index + name.length } };
  return range;
}

// main: the file the box runs against (a path of files.json or its bare name);
// unicode: the box runs its query under pp-unicode.
// Returns {update(text), hover, highlights, types}; onDiagnostics gets the
// diagnostics in the coordinates of the box. Positions are those of the box.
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
  // the server's document holds TEXT (sent now, not after the pause)
  async function at(text) {
    last = text;
    clearTimeout(timer);
    await open();
    sync();
  }
  const ask = (method, line, character, later) =>
    (later ? sendLater : send)(method, { textDocument: { uri }, position: { line: line + PREFIX_LINES, character } });
  const shift = r => r && { start: { ...r.start, line: r.start.line - PREFIX_LINES }, end: { ...r.end, line: r.end.line - PREFIX_LINES } };
  // where the name at (line, character) is defined: {file, line} (line from 1), or
  // {builtin: true} for Elpi's own library, or null (a variable of the box, a string…)
  async function definition(line, character, later) {
    const d = await ask('textDocument/definition', line, character, later);
    const t = Array.isArray(d) ? d[0] : d;
    if (!t || !t.uri) return null;
    if (t.uri.startsWith('elpi-builtin:')) return { builtin: true, file: t.uri.replace(/^.*\//, '') };
    if (t.uri === uri) return null;
    const file = t.uri.replace('file:///elpi/', ''), r = narrow(file, t.range, nameAt(last ?? '', line, character));
    return { file, line: r.start.line + 1 };
  }
  // the hover's text: its first block is `NAME : TYPE`
  const typeOf = value => {
    const m = /^```elpi-hover\n([\s\S]*?)\n```/.exec(value || '');
    const i = m ? m[1].indexOf(' : ') : -1;
    if (i < 0) return null;
    let t = m[1].slice(i + 3).trim();
    // (pred …) -> pred …, when the parentheses enclose the whole type
    if (t.startsWith('(') && t.endsWith(')')) {
      let depth = 0, whole = true;
      for (let k = 0; k < t.length - 1; k++) { depth += t[k] === '(' ? 1 : t[k] === ')' ? -1 : 0; if (!depth) { whole = false; break; } }
      if (whole) t = t.slice(1, -1);
    }
    return t;
  };
  const hoverAt = async (line, character, later) => {
    const r = await ask('textDocument/hover', line, character, later);
    if (!r || !r.contents) return null;
    const c = r.contents;
    return { value: typeof c === 'string' ? c : Array.isArray(c) ? c.map(x => x.value ?? x).join('\n\n') : c.value, range: shift(r.range) };
  };
  return {
    // the text changed (or the box got the focus): check it again, after a short pause
    update(text) {
      last = text;
      clearTimeout(timer);
      timer = setTimeout(async () => { await open(); sync(); }, 250);
    },
    // the hover of the server, with the place where the name is defined
    async hover(text, line, character) {
      await at(text);
      const [h, d] = await Promise.all([hoverAt(line, character), definition(line, character)]);
      if (!h || !h.value) return null;
      const where = !d ? '' : d.builtin ? `\n\n*Defined in Elpi's standard library (${d.file}).*`
        : `\n\n*Defined in ${d.file}, line ${d.line}.*`;
      return { value: h.value.replace(/^```elpi-hover\n/, '```elpi\n') + where, range: h.range };
    },
    // the other occurrences of the name at (line, character) in the box: [{range, kind}]
    async highlights(text, line, character) {
      await at(text);
      const hs = await ask('textDocument/documentHighlight', line, character);
      return (hs || []).filter(h => h.range.start.line >= PREFIX_LINES).map(h => ({ kind: h.kind, range: shift(h.range) }));
    },
    // the types shown inline: [{line, character, label}], the position being the end of the name
    async types(text, cancelled = () => false) {
      await at(text);
      const out = [], seen = new Set();
      // goal: the next name is the predicate of a goal; brackets: the ones open around it,
      // 'goal' for a parenthesis around goals, 'term' otherwise
      let goal = true;
      const brackets = [];
      const lines = text.split('\n');
      for (const [line, l] of lines.entries()) {
        const re = /"(?:[^"\\]|\\.)*"|%.*$|([A-Z][A-Za-z0-9_']*)|([a-z][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[a-z])(\\)?|(=!=>|==>|=>|:-|[,;])|([([{])|([)\]}])|\S/g;
        for (const m of l.matchAll(re)) {
          if (cancelled()) return null;
          const [tok, v, name, binder, sep, opening, closing] = m;
          let want = false;
          if (v && !seen.has(v)) { seen.add(v); want = true; }
          else if (name && !binder && goal) want = true;
          if (want) {
            const character = m.index;
            const h = await hoverAt(line, character, true);
            const type = h && typeOf(h.value);
            // a name: only if it is defined in the page's files (not Elpi's library, nor unknown)
            const d = !v && type && await definition(line, character, true);
            if (type && (v || (d && !d.builtin)))
              out.push({ line, character: character + tok.length, label: type });
          }
          // a goal starts the box, and follows , ; ==> => among goals, or a parenthesis where a goal is expected
          if (sep) goal = !brackets.length || brackets.at(-1) === 'goal';
          else if (opening) { goal = goal && tok === '('; brackets.push(goal ? 'goal' : 'term'); }
          else if (closing) { brackets.pop(); goal = false; }
          else goal = false;
        }
      }
      return out;
    },
  };
}

// The full code of a library file (PATH as in files.json), read only: the server's
// own document file:///elpi/PATH, opened with the files it accumulates. Positions
// are those of the file. Returns {ready, hover, highlights, definition}; one per
// file (the full source and the excerpts of a file share it). Nothing is asked
// of the server before the first request (the first hover, click…).
const views = new Map();
export function file(path) {
  if (!views.has(path)) views.set(path, fileView(path));
  return views.get(path);
}
function fileView(path) {
  const uri = 'file:///elpi/' + path;
  let opening = null;
  const ready = () => opening ??= start().then(list => openFile(list, path));
  const ask = async (method, line, character) => { await ready(); return send(method, { textDocument: { uri }, position: { line, character } }); };
  async function definition(line, character, later) {
    const d = await ask('textDocument/definition', line, character, later);
    const t = Array.isArray(d) ? d[0] : d;
    if (!t || !t.uri) return null;
    if (t.uri.startsWith('elpi-builtin:')) return { builtin: true, file: t.uri.replace(/^.*\//, '') };
    const file = t.uri.replace('file:///elpi/', ''), range = narrow(file, t.range, nameAt(fileTexts.get(path) || '', line, character));
    return { file, line: range.start.line + 1, range };
  }
  return {
    get ready() { return ready(); },
    definition,
    async hover(_text, line, character) {
      // the name of a declaration: the hover made here (the server gives none, or
      // for pred and func only the type, without the name and the comment)
      await ready();
      const own = declHover(path, line, character);
      if (own) return own;
      const [r, d] = await Promise.all([ask('textDocument/hover', line, character), definition(line, character)]);
      const c = r && r.contents;
      const value = !c ? null : typeof c === 'string' ? c : Array.isArray(c) ? c.map(x => x.value ?? x).join('\n\n') : c.value;
      if (!value) return null;
      // the place of the definition is a link (app.js opens it in the viewer)
      const where = !d ? '' : d.builtin ? `\n\n*Defined in Elpi's standard library (${d.file}).*`
        : `\n\n*Defined in [${d.file}, line ${d.line}](file:///elpi/${d.file}#${d.line}).*`;
      return { value: value.replace(/^```elpi-hover\n/, '```elpi\n') + where, range: r.range };
    },
    async highlights(_text, line, character) {
      return (await ask('textDocument/documentHighlight', line, character)) || [];
    },
  };
}

// ---------------------------------------------------------- declarations
// The server (elpi-webrunner 4.1.3) gives no hover on the name of a declaration
// itself (symb fn : …, data term), and only the type on the name of a pred or
// func declaration (no name, no comment): there the hover is made here, from
// the text of the files already opened: the declared type, the comments (the
// lines of % just above, and the one at the end of the line), and for a data
// type its constructors (the symb whose type ends with it).
const DECL = /^(\s*)(symb|data|typeabbrev|pred|func)\s+/;
// the names declared on LINE, with their columns: [{name, start, end, kind, type}]
export function declared(line) {
  const m = DECL.exec(line);
  if (!m) return [];
  const kind = m[2], rest = line.slice(m[0].length), at = m[0].length;
  const body = rest.replace(/\s*%.*$/, '').replace(/\.\s*$/, '');
  if (kind === 'symb') {
    const colon = body.indexOf(' : ');
    if (colon < 0) return [];
    const type = body.slice(colon + 3).trim(), out = [];
    for (const n of body.slice(0, colon).matchAll(/\(([^()\s]+)\)|[^\s,]+/g))
      out.push({ name: n[1] || n[0], start: at + n.index, end: at + n.index + n[0].length, kind, type });
    return out;
  }
  const n = /^[^\s(]+/.exec(body);
  if (!n) return [];
  const type = kind === 'data' ? 'type' : kind === 'typeabbrev' ? body.slice(n[0].length).trim()
    : `${kind} ${body.slice(n[0].length).trim()}`;
  return [{ name: n[0], params: kind === 'data' ? body.slice(n[0].length).trim() : '', start: at, end: at + n[0].length, kind, type }];
}
// the last type of A -> B -> C (outside parentheses): C
function result(type) {
  let depth = 0, last = 0;
  for (let i = 0; i < type.length; i++) {
    const c = type[i];
    if (c === '(') depth++; else if (c === ')') depth--;
    else if (!depth && type.startsWith('->', i)) last = i + 2;
  }
  return type.slice(last).trim();
}
function declHover(path, line, character) {
  const lines = (fileTexts.get(path) || '').split('\n'), l = lines[line] || '';
  const d = declared(l).find(d => d.start <= character && character <= d.end);
  if (!d) return null;
  const docs = [];
  for (let k = line - 1; k >= 0 && /^\s*%/.test(lines[k]); k--) docs.unshift(lines[k].replace(/^\s*%\s?/, ''));
  const tail = /%\s*(.*)$/.exec(l.replace(/"(?:[^"\\]|\\.)*"/g, '""'));
  if (tail) docs.push(tail[1]);
  let sig = d.kind === 'typeabbrev' ? `typeabbrev ${d.name} ${d.type}`
    : d.kind === 'data' ? `${d.name}${d.params ? ' ' + d.params : ''} : type` : `${d.name} : ${d.type}`;
  let extra = '';
  if (d.kind === 'data') {
    const cs = [];
    for (const t of fileTexts.values()) for (const x of t.split('\n'))
      for (const c of declared(x)) if (c.kind === 'symb' && result(c.type).split(/\s+/)[0] === d.name) cs.push(c.name);
    if (cs.length) extra = `\n\nConstructors: ${cs.map(c => '`' + c + '`').join(', ')}.`;
  }
  return { value: '```elpi\n' + sig + '\n```' + (docs.length ? '\n\n' + docs.join(' ') : '') + extra +
      `\n\n*Declared here: ${path}, line ${line + 1}.*`,
    range: { start: { line, character: d.start }, end: { line, character: d.end } } };
}

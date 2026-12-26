// app.js: the page's behaviour (after the nano and Harrison demo pages).
//  - Elpi runs in a Web Worker (worker.js); one query at a time, in order,
//    with a time guard of GUARD_S seconds (past it the worker is restarted
//    and the query is reported as stopped).
//  - Excerpts (<pre class="code" data-src="ID">) are filled from
//    data/excerpts.json (copied from the Rocq files by tools/extract.mjs).
//  - Fixed figures (<div class="fig-slot" data-fig="QUERY">) are drawn at load
//    by draw.js from data/figures.json (computed at build by tools/data.cjs
//    with the same Elpi code); nothing is run for them.
//  - Boxes (<div class="runner" data-main="FILE"><textarea>QUERY</textarea>)
//    get Run and Stop buttons; the answer area is empty until Run. data-expect:
//    a regular expression that the tests (not the page) match against the
//    answer's text (resultText).
//  - The gallery (<div class="gallery" data-gallery="main">) shows the examples
//    of data/galleries.json one at a time: the note on the current example, the
//    line ‹ Previous · Example X / Y: name ▾ · Next ›, the line saying what
//    running it shows, then one box and one answer area.
import { tableFigure, clausesFigure, searchFigure } from './draw.js';
const GUARD_S = 60;
const useJs = new URLSearchParams(location.search).has('js');
const WARM = ['itauto.elpi', 'gallery.elpi'];
const $ = (sel, el = document) => el.querySelector(sel);
const $$ = (sel, el = document) => [...el.querySelectorAll(sel)];
const h = (tag, attrs = {}, ...kids) => {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') e.className = v; else if (k.startsWith('on')) e.addEventListener(k.slice(2), v); else e.setAttribute(k, v);
  }
  for (const k of kids.flat()) if (k != null) e.append(k);
  return e;
};

// ------------------------------------------------------------------ worker
let worker = null, ready = null, nextId = 1;
const pending = new Map(), queue = [];
let busy = false, current = null;
function startWorker() {
  worker = new Worker('worker.js' + (useJs ? '?js' : ''));
  ready = new Promise((res, rej) => {
    worker.onmessage = ev => {
      const d = ev.data;
      if ('warm' in d) return;
      if ('ready' in d) {
        if (d.ready) {
          setStatus(`Elpi ready (${d.backend === 'wasm' ? 'WebAssembly' : 'JavaScript'} build, started in ${(d.ms / 1000).toFixed(1)} s)`, 'ok');
          worker.postMessage({ warm: WARM }); res();
        } else { setStatus('Elpi did not start: ' + d.error, 'bad'); rej(new Error(d.error)); }
        return;
      }
      const p = pending.get(d.id);
      if (p) { pending.delete(d.id); p.resolve(d); }
    };
  });
}
function setStatus(text, kind) { for (const s of $$('.elpi-status')) { s.textContent = text; s.dataset.kind = kind; } }
function elpiRun(main, goal) { return new Promise(resolve => { queue.push({ main, goal, resolve }); pump(); }); }
async function pump() {
  if (busy || !queue.length) return;
  busy = true;
  const job = current = queue.shift();
  try { await ready; } catch (e) { job.resolve({ ok: false, msg: String(e.message || e), bindings: [], out: '', ms: 0 }); busy = false; current = null; pump(); return; }
  const id = nextId++, t0 = performance.now();
  const r = await new Promise(resolve => {
    pending.set(id, { resolve });
    job.stop = why => { pending.delete(id); worker.terminate(); startWorker(); resolve({ ok: false, stopped: why, bindings: [], out: '', msg: '', ms: performance.now() - t0 }); };
    job.timer = setTimeout(() => job.stop('guard'), GUARD_S * 1000);
    worker.postMessage({ id, main: job.main, goal: job.goal });
  });
  clearTimeout(job.timer);
  busy = false; current = null;
  job.resolve(r);
  pump();
}
function stopCurrent() { if (current?.stop) current.stop('button'); }

// ---------------------------------------------------------------- excerpts
const esc = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const hlRocq = s => esc(s).replace(/(\(\*.*?\*\)|\(\*.*$|^.*\*\))/g, '<span class="c">$1</span>')
  .replace(/\b(Theorem|Lemma|Proof|Qed|Definition|Fixpoint|Inductive|Variant|Ltac|match|with|end|if|then|else|let|fun|forall|of)\b(?![^<]*<\/span>)/g, '<span class="k">$1</span>');
async function fillExcerpts() {
  const data = await (await fetch('data/excerpts.json')).json();
  for (const pre of $$('pre.code[data-src]')) {
    const x = data[pre.dataset.src];
    if (!x) { pre.textContent = `(no excerpt ${pre.dataset.src})`; continue; }
    pre.innerHTML = x.lines.map(([n, t]) => `<span class="line"><span class="ln">${n}</span><span class="tx">${hlRocq(t) || ' '}</span></span>`).join('');
    pre.before(h('div', { class: 'excerpt-cap' }, `${x.file}, lines ${x.lines[0][0]}–${x.lines[x.lines.length - 1][0]}`));
  }
  document.body.dataset.excerpts = 'ready';
}

// ----------------------------------------------------------------- figures
async function fillFigures() {
  const figs = await (await fetch('data/figures.json')).json();
  for (const slot of $$('.fig-slot[data-fig]')) {
    const q = slot.dataset.fig, d = figs[q];
    if (!d) { slot.textContent = `(no figure for ${q})`; continue; }
    const f = /draw-table/.test(q) ? tableFigure(d) : /draw-clauses/.test(q) ? clausesFigure(d) : searchFigure(d);
    slot.replaceChildren(f);
  }
  document.body.dataset.figures = 'ready';
}

// ------------------------------------------------------------------ answers
// [resultText r]: the values (X = value, one per line), then what was printed
export const resultText = r => r.bindings.map(([x, v]) => `${x} = ${v}`).join('\n') + '\n' + (r.out || '');
window.resultText = resultText;
const timeText = r => `${(r.ms / 1000).toFixed(2)} s, in your browser`;
// the values of the variables, one per line; a multi-line value in a block
function showBindings(bs) {
  return h('div', { class: 'bindings' }, bs.map(([x, v]) =>
    /\n/.test(v) || v.length > 100
      ? h('div', { class: 'binding' }, h('span', { class: 'var' }, x + ' ='), h('pre', { class: 'value long' }, v))
      : h('div', { class: 'binding' }, h('span', { class: 'var' }, x + ' ='), ' ', h('code', { class: 'value' }, v))));
}
function stoppedMark(r) {
  return h('div', { class: 'mark stop' }, r.stopped === 'guard'
    ? `stopped by the page after ${(r.ms / 1000).toFixed(0)} s (the query did not finish)` : 'stopped');
}
// keep: which variables to show (the formula F of the pigeon-hole queries is left out)
function showResult(panel, r, keep = () => true) {
  panel.replaceChildren();
  if (r.stopped) panel.append(stoppedMark(r));
  else if (r.ok) panel.append(showBindings(r.bindings.filter(([x]) => keep(x))), h('div', { class: 'mark good' }, `✓ succeeds  (${timeText(r)})`));
  else panel.append(h('div', { class: 'mark bad' }, `✗ fails  (${timeText(r)})`), r.msg ? h('pre', { class: 'msg' }, r.msg) : null);
  if (r.out && r.out.trim()) panel.append(h('div', { class: 'outlabel' }, 'printed:'), h('pre', { class: 'out' }, r.out));
}
const fitArea = ta => { const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 2 + 'px'; };
  ta.rows = 1; ta.spellcheck = false; ta.addEventListener('input', fit); addEventListener('resize', fit); requestAnimationFrame(fit); return fit; };

function makeBox(div) {
  const ta = $('textarea', div), main = div.dataset.main;
  fitArea(ta);
  const panel = h('div', { class: 'result' });
  const run = h('button', { class: 'run', type: 'button' }, 'Run');
  const stop = h('button', { class: 'stop', type: 'button', hidden: '' }, 'Stop');
  const go = async () => {
    run.disabled = true; stop.hidden = false;
    panel.replaceChildren(h('div', { class: 'mark wait' }, busy ? 'waiting for the query before it' : 'running'));
    const r = await elpiRun(main, ta.value);
    showResult(panel, r, x => x !== 'F');
    div.lastResult = r;   // read by test/browser.mjs
    run.disabled = false; stop.hidden = true;
  };
  run.addEventListener('click', go);
  stop.addEventListener('click', stopCurrent);
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); go(); } });
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, main), run, stop), panel);
}

// ------------------------------------------------------------------ gallery
function makeGallery(div, g) {
  const n = g.problems.length;
  const items = g.problems.map((p, i) => ({ p, i, result: null, running: false,
    opt: h('li', { class: 'gopt', role: 'option', 'data-i': String(i) }) }));
  const list = h('ul', { class: 'glistbox', role: 'listbox', 'aria-label': 'The examples', hidden: '' }, items.map(it => it.opt));
  const sel = h('button', { class: 'gsel', type: 'button', 'aria-haspopup': 'listbox', 'aria-expanded': 'false', title: 'Choose an example' });
  const prev = h('button', { class: 'stop gprev', type: 'button', 'aria-label': 'Previous example' }, '‹ Previous');
  const next = h('button', { class: 'stop gnext', type: 'button', 'aria-label': 'Next example' }, 'Next ›');
  const note = h('p', { class: 'gnote' });
  const nudge = h('p', { class: 'nudge gnudge' }, 'Running it shows the answer of the search and its steps.');
  const ta = h('textarea', { class: 'gta', 'aria-label': 'The query of the example' });
  const fit = fitArea(ta);
  const run = h('button', { class: 'run', type: 'button' }, 'Run');
  const stop = h('button', { class: 'stop', type: 'button', hidden: '', onclick: stopCurrent }, 'Stop');
  const res = h('div', { class: 'gres' });
  const cur = h('div', { class: 'gitem' }, ta, h('div', { class: 'bar' }, run, stop), res);
  let at = 0, edited = null;
  const entry = it => {
    const s = it.result?.state;
    return [h('span', { class: 'gname' }, `${it.running ? '(running) ' : s === 'correct' ? '✓ ' : s ? '✗ ' : ''}${it.i + 1}. ${it.p.title}`),
      h('span', { class: 'gform' }, it.p.formula)];
  };
  const label = it => {
    const s = it.result?.state;
    it.opt.className = 'gopt' + (s === 'correct' ? ' pass' : s ? ' fail' : '') + (it.i === at ? ' cur' : '');
    it.opt.setAttribute('aria-selected', String(it.i === at));
    it.opt.replaceChildren(...entry(it));
  };
  const open = o => { list.hidden = !o; sel.setAttribute('aria-expanded', String(o)); if (o) items[at].opt.scrollIntoView({ block: 'nearest' }); };
  const answerView = (p, r) => {
    if (r.stopped) return [stoppedMark(r)];
    if (r.ok) return [showBindings(r.bindings.filter(([x]) => x !== 'F')), r.verdict === 'correct'
      ? h('div', { class: 'mark good' }, `✓ succeeds, the answer is correct  (${timeText(r)})`)
      : h('div', { class: 'mark bad' }, `✗ wrong answer, expected ${p.expect}  (${timeText(r)})`),
      h('div', { class: 'gexp' }, `Expected: ${p.expect} (${p.source}).`)];
    return [h('div', { class: 'mark bad' }, `✗ fails  (${timeText(r)})`), ...(r.msg ? [h('pre', { class: 'msg' }, r.msg)] : [])];
  };
  function answer() {
    const it = items[at];
    if (it.running || edited?.running) return [h('div', { class: 'mark wait' }, busy ? 'waiting for the query before it' : 'running')];
    if (edited) { const e = h('div'); showResult(e, edited.r, x => x !== 'F'); return [h('div', { class: 'grec' }, 'Your query (not compared with an expected answer):'), ...e.childNodes]; }
    return it.result ? it.result.view : [];
  }
  function show() {
    const it = items[at], { p } = it;
    items.forEach(label);
    prev.disabled = at === 0; next.disabled = at === n - 1;
    sel.textContent = `Example ${at + 1} / ${n}: ${p.title}`;
    note.textContent = p.note;
    cur.dataset.name = p.name; cur.dataset.state = it.running ? 'running' : it.result?.state || '';
    const running = it.running || !!edited?.running;
    run.disabled = running; stop.hidden = !running;
    res.replaceChildren(...answer());
  }
  async function go(it) {
    if (it.running) return null;
    it.running = true; if (it.i === at) edited = null;
    label(it); if (it.i === at) show();
    const r = await elpiRun(g.main, `${it.p.query}, judge "${it.p.name}" Answer`);
    const state = r.stopped ? 'stopped' : r.ok && r.verdict === 'correct' ? 'correct' : 'wrong';
    it.result = { state, view: answerView(it.p, r), r };
    it.running = false; label(it); if (it.i === at) show();
    return state;
  }
  run.addEventListener('click', async () => {
    const it = items[at], q = ta.value.trim().replace(/\.$/, '');
    if (q === it.p.query) return go(it);
    const e = edited = { running: true };
    show();
    e.r = await elpiRun(g.main, q);
    e.running = false;
    if (edited === e) show();
  });
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); run.click(); } });
  function choose(i) { at = i; edited = null; ta.value = items[i].p.query; requestAnimationFrame(fit); show(); }
  const pick = i => { choose(i); history.replaceState(history.state, '', `#ex/${encodeURIComponent(items[i].p.name)}`); };
  sel.addEventListener('click', () => open(list.hidden));
  list.addEventListener('click', e => { const o = e.target.closest('.gopt'); if (o) { open(false); pick(Number(o.dataset.i)); sel.focus(); } });
  sel.addEventListener('keydown', e => {
    if (e.key === 'ArrowDown' && at < n - 1) { e.preventDefault(); pick(at + 1); }
    else if (e.key === 'ArrowUp' && at > 0) { e.preventDefault(); pick(at - 1); }
    else if (e.key === 'Escape') open(false);
  });
  document.addEventListener('click', e => { if (!list.hidden && !div.contains(e.target)) open(false); });
  prev.addEventListener('click', () => at > 0 && pick(at - 1));
  next.addEventListener('click', () => at < n - 1 && pick(at + 1));
  // Run all: every example, one after the other; a mark in front of each entry
  const summary = h('span', { class: 'gsum' });
  const all = h('button', { class: 'run', type: 'button' }, 'Run all');
  const stopAll = h('button', { class: 'stop', type: 'button', hidden: '' }, 'Stop');
  let stopping = false;
  stopAll.addEventListener('click', () => { stopping = true; stopCurrent(); });
  all.addEventListener('click', async () => {
    all.disabled = true; stopAll.hidden = false; stopping = false;
    let ok = 0, k = 0;
    for (const it of items) {
      if (stopping) break;
      if ((await go(it)) === 'correct') ok++;
      k++; summary.textContent = `${ok} of ${k} correct (${n} examples)`;
    }
    all.disabled = false; stopAll.hidden = true;
    div.dataset.done = 'yes';
  });
  choose(0);
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, `${g.main}, ${n} examples`), all, stopAll, summary),
    h('div', { class: 'gcur' }, note, h('div', { class: 'gpick' }, prev, sel, next), list, nudge, cur));
  div.choose = name => { const i = items.findIndex(it => it.p.name === name); if (i >= 0) choose(i); return i >= 0; };
}

// ------------------------------------------------------------------- start
startWorker();
fillExcerpts();
fillFigures();
for (const div of $$('.runner')) makeBox(div);
fetch('data/galleries.json').then(r => r.json()).then(data => {
  for (const div of $$('.gallery')) makeGallery(div, data[div.dataset.gallery]);
  document.body.dataset.galleries = 'ready';
  const m = /^#ex\/(.+)$/.exec(location.hash), g = $('.gallery');
  if (m && g?.choose(decodeURIComponent(m[1]))) g.scrollIntoView({ block: 'start' });
});

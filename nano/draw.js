// draw.js: the page's drawings, each computed from data, never drawn by hand.
//  - proofFigure(data, prover): from the JSON of the query `draw F D`
//    (demo-nano.elpi, demo-nanoi.elpi): the matrix of F in Otten's
//    two-dimensional notation (a clause is a column, a nested matrix a box
//    in brackets), the connections of the certificate as arcs numbered in
//    its order, the connection tableau of the certificate, and a step bar
//    (each step: its clause, the active path, its connection). For nanoi
//    without a proof: the pairs of literals that a connection could join,
//    each with its prefix equation (data.pairs).
//  - pipelineFigure(spec): the way from a Rocq goal to Qed, from the JSON
//    of index.html (<script type="application/json" class="pipeline">).
// The tree layout follows the Harrison demo's draw.js.
const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const CW = 7.8, SW = 6.6;                 // width of a character: mono 13 px, 11 px
const tw = s => [...s].length * CW, sw = s => [...s].length * SW;
const neg = l => l.startsWith('¬');

// ------------------------------------------------------------------ matrix
// A layout is {w, h, place(x, y, o)}; place writes SVG into o.svg and the
// boxes of the literals (o.lit[id]) and clauses (o.cls[i]) into o, with
// o.chain[id]: the matrices and clauses above the literal.
function layLit(e, chain) {
  const pre = e.pre !== undefined;
  const w = Math.max(tw(e.l), pre ? sw(e.pre) : 0) + 14, h = pre ? 38 : 24;
  return {
    w, h, place(x, y, o, top) {
      o.lit[e.id] = { x, y, w, h, top }; o.chain[e.id] = chain;
      o.svg.push(`<g class="lit ${neg(e.l) ? 'neg' : 'pos'}" data-id="${esc(e.id)}"><rect x="${x}" y="${y}" width="${w}" height="${h}" rx="5"/>` +
        `<text x="${x + w / 2}" y="${y + 16}" text-anchor="middle">${esc(e.l)}</text>` +
        (pre ? `<text class="pre" x="${x + w / 2}" y="${y + 31}" text-anchor="middle">${esc(e.pre || 'ε')}</text>` : '') + `</g>`);
    }
  };
}
function layClause(c, chain) {
  const ch = [...chain, 'C' + c.i];
  const head = c.i + (c.v.length ? ' {' + c.v.join(', ') + '}' : '');
  const kids = c.e.map(e => e.m ? layMatrix(e.c, ch, 'M' + e.m) : layLit(e, ch));
  const P = 6, G = 6, HH = 15;
  const w = Math.max(sw(head) + 8, ...kids.map(k => k.w)) + 2 * P;
  const h = HH + P + kids.reduce((a, k) => a + k.h, 0) + G * (kids.length - 1) + P;
  return {
    w, h, place(x, y, o, top = true) {
      o.cls[c.i] = { x, y, w, h };
      o.svg.push(`<g class="clause" data-i="${esc(c.i)}"><rect x="${x}" y="${y}" width="${w}" height="${h}" rx="7"/></g>`);
      // the header above the arcs, with a background: never hidden by them
      o.top.push(`<g class="chead" data-i="${esc(c.i)}"><rect x="${x + P - 3}" y="${y + 1}" width="${sw(head) + 6}" height="18" rx="3"/>` +
        `<text x="${x + P}" y="${y + 14}">${esc(head)}</text></g>`);
      let yy = y + HH + P;
      kids.forEach((k, i) => { k.place(x + (w - k.w) / 2, yy, o, top && i === 0); yy += k.h + G; });
    }
  };
}
function layMatrix(cs, chain, key) {
  const ch = [...chain, key];
  const kids = cs.map(c => layClause(c, ch));
  const P = 8, G = 8, V = 5;
  const w = kids.reduce((a, k) => a + k.w, 0) + G * (kids.length - 1) + 2 * P;
  const h = Math.max(...kids.map(k => k.h)) + 2 * V;
  return {
    w, h, place(x, y, o, top = true) {
      const b = 5;
      o.svg.push(`<path class="bracket" d="M${x + b},${y} H${x} V${y + h} H${x + b} M${x + w - b},${y} H${x + w} V${y + h} H${x + w - b}"/>`);
      let xx = x + P;
      for (const k of kids) { k.place(xx, y + V, o, top); xx += k.w + G; }
    }
  };
}

// [connectable a b chain]: two literals can be joined by a connection when
// they are in different clauses of a matrix: the last node above both is a
// matrix (Otten: they lie on a common path).
function connectable(o, a, b) {
  const A = o.chain[a], B = o.chain[b];
  let i = 0;
  while (i < A.length && i < B.length && A[i] === B[i]) i++;
  return i > 0 && A[i - 1].startsWith('M');
}

// [arc o a b ...]: the SVG of an arc from the literal a to the literal b,
// above them (beside them when one is under the other); bounds in o.
function arc(o, a, b, cls, label, step, lift) {
  const A = o.lit[a], B = o.lit[b];
  if (!A || !B) return '';
  const ax = A.x + A.w / 2, bx = B.x + B.w / 2;
  let d, lx, ly;
  if (Math.abs(ax - bx) < 12) {
    const x1 = A.x + A.w, x2 = B.x + B.w, y1 = A.y + A.h / 2, y2 = B.y + B.h / 2;
    const cx = Math.max(x1, x2) + 26 + lift;
    d = `M${x1},${y1} C${cx},${y1} ${cx},${y2} ${x2},${y2}`;
    lx = (x1 + 3 * cx + 3 * cx + x2) / 8; ly = (y1 + y2) / 2;
  } else {
    const ay = A.y, by = B.y, cy = Math.min(ay, by) - 30 - Math.min(40, Math.abs(ax - bx) * 0.1) - lift;
    // from the top of a literal with nothing above it, else from its side
    const end = (P, ox) => P.top ? [P.x + P.w / 2, P.y, P.x + P.w / 2]
      : ox > P.x + P.w / 2 ? [P.x + P.w, P.y + P.h / 2, P.x + P.w + 22] : [P.x, P.y + P.h / 2, P.x - 22];
    const [x1, y1, c1] = end(A, bx), [x2, y2, c2] = end(B, ax);
    d = `M${x1},${y1} C${c1},${cy} ${c2},${cy} ${x2},${y2}`;
    lx = (x1 + 3 * c1 + 3 * c2 + x2) / 8; ly = (y1 + 6 * cy + y2) / 8;
  }
  o.minY = Math.min(o.minY, ly - 12); o.maxX = Math.max(o.maxX, lx + 14);
  return `<g class="arc ${cls}" data-step="${step}"><path class="halo" style="stroke:var(--card);stroke-width:5;stroke-dasharray:none" d="${d}"/><path d="${d}"/>` +
    (label ? `<circle cx="${lx}" cy="${ly}" r="9"/><text x="${lx}" y="${ly + 4}" text-anchor="middle">${esc(label)}</text>` : '') + `</g>`;
}

// ------------------------------------------------------------------- steps
// The steps of a certificate, in its order (preorder): each with the
// literals on the active path, its clause, its connection number.
function stepsOf(cert) {
  const steps = [];
  let conn = 0;
  (function walk(n, path) {
    const s = { n, path, k: steps.length };
    if (n.k === 'ext' || n.k === 'red') s.conn = ++conn;
    steps.push(s);
    n.step = s.k; n.conn = s.conn;
    const p2 = n.k === 'ext' ? [...path, n.id] : path;
    for (const c of n.s || []) walk(c, p2);
  })(cert, []);
  return steps;
}
function caption(s, prover, lits) {
  const n = s.n, v = n.v ? ' ' + n.v.trim() : '';
  const eq = n.eq ? `; prefixes ${n.eq}` : '';
  const path = s.path.length ? ` Path: ${s.path.map(i => lits[i]).join(', ')}.` : '';
  const ax = n.s && !n.s.length && n.k !== 'red' && n.k !== 'lem' ? ' Nothing is left of this clause: the axiom (the empty clause is proved) closes the branch.' : '';
  const amb = n.tn > 1 ? ` (${n.tn} literals of that clause fit the certificate; the first is drawn.)` : '';
  switch (n.k) {
    case 'start': return `<b>Start</b>: clause ${esc(n.i)}${esc(v)}; each of its elements must be closed.${ax}`;
    case 'dec': return `<b>Decomposition</b>: clause ${esc(n.i)}${esc(v)} of a nested matrix; each of its elements must be closed.${esc(path)}${ax}`;
    case 'ext': return `<b>Extension ${s.conn}</b>: ${esc(n.l)} connected to ${esc(n.q)} in clause ${esc(n.i)}${esc(v)}` +
      (n.c ? `, copy ${n.c}` : '') + `${esc(eq)}.${esc(path)}${esc(amb)}${ax}`;
    case 'red': return `<b>Reduction ${s.conn}</b>: ${esc(n.l)} connected to ${esc(n.q)}, on the path${esc(eq)}.${esc(path)}`;
    case 'lem': return `<b>Lemma</b>: ${esc(n.l)} was closed before, by an earlier element of this clause or of a clause above it: a lemma, no new connection.${esc(path)}`;
  }
  return '';
}

// -------------------------------------------------------------------- tree
// The connection tableau: a literal under the start clause or under an
// extension; an extension's first child is the literal it connects to.
const NH = 26, GX = 14, GY = 52;
function tableau(cert) {
  const lit = (t, step, extra = {}) => ({ t, k: neg(t) ? 'neg' : 'pos', s: step, ...extra });
  const conv = n => {
    switch (n.k) {
      case 'start': return { t: 'clause ' + n.i, k: 'cls', s: 0, c: (n.s || []).map(conv) };
      case 'dec': return { t: 'clause ' + n.i, k: 'cls', s: n.step, c: (n.s || []).map(conv) };
      case 'ext': return lit(n.l, n.step, { c: [lit(n.q, n.step, { m: '✕ ' + n.conn, conn: true }), ...(n.s || []).map(conv)] });
      case 'red': return lit(n.l, n.step, { m: '✕ ' + n.conn + ' (path)' });
      case 'lem': return lit(n.l, n.step, { m: 'lemma' });
    }
  };
  const root = conv(cert);
  const measure = n => { n.w = Math.max(30, tw(n.t) + 14); (n.c || []).forEach(measure); };
  const shift = (n, d) => { n.x += d; (n.c || []).forEach(c => shift(c, d)); };
  const place = (n, x0) => {
    const cs = n.c || [];
    if (!cs.length) { n.span = Math.max(n.w, n.m ? sw(n.m) : 0); n.x = x0 + n.span / 2; return; }
    let x = x0;
    for (const c of cs) { place(c, x); x += c.span + GX; }
    const inner = x - GX - x0;
    n.span = Math.max(n.w, inner);
    if (n.span > inner) cs.forEach(c => shift(c, (n.span - inner) / 2));
    n.x = (cs[0].x + cs[cs.length - 1].x) / 2;
  };
  measure(root); place(root, 0);
  const depth = n => 1 + Math.max(0, ...(n.c || []).map(depth));
  const H = (depth(root) - 1) * GY + NH + 24, W = root.span;
  let edges = '', nodes = '';
  const walk = (n, d, parent) => {
    const y = 4 + d * GY;
    if (parent) {
      const py = 4 + (d - 1) * GY + NH, my = (py + y) / 2;
      edges += `<path class="edge${n.conn ? ' conn' : ''}" data-step="${n.s}" d="M${parent.x},${py} C${parent.x},${my} ${n.x},${my} ${n.x},${y}"/>`;
    }
    nodes += `<g class="node k-${n.k}" data-step="${n.s}"><rect x="${n.x - n.w / 2}" y="${y}" width="${n.w}" height="${NH}" rx="7"/>` +
      `<text x="${n.x}" y="${y + 17}" text-anchor="middle">${esc(n.t)}</text>` +
      (n.m ? `<text class="tmark" x="${n.x}" y="${y + NH + 13}" text-anchor="middle">${esc(n.m)}</text>` : '') + `</g>`;
    (n.c || []).forEach(c => walk(c, d + 1, n));
  };
  walk(root, 0, null);
  return `<svg class="tableau" viewBox="-4 0 ${W + 8} ${H}" style="max-width:${Math.round((W + 8) * 1.15)}px">${edges}${nodes}</svg>`;
}

// ------------------------------------------------------------------ figure
// focus: the kind of step shown first (start, ext, red, dec, lem, or axiom:
// the first step whose clause has nothing left); otherwise the whole proof.
export function proofFigure(data, prover, focus) {
  const L = layMatrix(data.matrix, [], 'M');
  const o = { svg: [], top: [], lit: {}, cls: {}, chain: {}, minY: 0, maxX: L.w };
  L.place(0, 0, o);
  const lits = {};
  (function f(cs) { for (const c of cs) for (const e of c.e) if (e.m) f(e.c); else lits[e.id] = e.l; })(data.matrix);
  const fig = document.createElement('figure');
  fig.className = 'fig proof';
  let arcs = '', steps = [], seen = {};
  const lift = (a, b) => { const k = [a, b].sort().join('|'); seen[k] = (seen[k] ?? -1) + 1; return seen[k] * 12; };
  if (data.cert) {
    steps = stepsOf(data.cert);
    for (const s of steps)
      if (s.conn) arcs += arc(o, s.n.id, s.n.to, s.n.k, String(s.conn), s.k, lift(s.n.id, s.n.to));
  } else if (data.pairs) {
    data.pairs = data.pairs.filter(p => connectable(o, p.a, p.b));
    data.pairs.forEach((p, i) => { arcs += arc(o, p.a, p.b, p.ok ? 'try ok' : 'try ko', p.ok ? '✓' : '✗', 0, lift(p.a, p.b)); });
  }
  const top = Math.floor(o.minY) - 4, W = Math.ceil(Math.max(o.maxX, L.w)) + 4;
  const msvg = `<svg class="matrix" viewBox="-4 ${top} ${W + 4} ${L.h - top + 4}" style="max-width:${Math.round((W + 4) * 1.25)}px">` +
    o.svg.join('') + arcs + o.top.join('') + `</svg>`;
  const cap = data.cert
    ? `The matrix (each clause a column, a nested matrix in brackets, the clause's number and variables on top` +
      (prover === 'nanoi' ? ', each literal with its prefix' : '') + `) and ${prover}'s proof: ` +
      `the connections numbered in the order of the certificate (dashed: reductions); below, the connection tableau, where ✕ n closes a branch by the connection n.`
    : data.pairs
      ? `No proof. The matrix with each pair of literals that a connection could join (in different clauses of a matrix, ` +
        `opposite signs, the same atom), each taken alone: ` +
        data.pairs.map(p => `${esc(lits[p.a])} and ${esc(lits[p.b])}: ${esc(p.eq)} ${p.ok ? 'has a solution' : 'has no solution'}`).join('; ') + '.'
      : data.only ? `The matrix (each clause a column, a nested matrix in brackets, the clause's number and variables on top` +
        (prover === 'nanoi' ? ', each literal with its prefix' : '') + `).` : 'No proof: the matrix.';
  fig.innerHTML = `<div class="figscroll">${msvg}</div>` + (data.cert ? `<div class="figscroll">${tableau(data.cert)}</div>` : '') +
    `<figcaption>${cap}</figcaption>`;
  if (steps.length) stepper(fig, steps, prover, lits, focus);
  return fig;
}

// [stepper fig steps]: Back / Next over the steps: the arcs and tableau
// nodes up to the step, its clause, its literal and the active path.
function stepper(fig, steps, prover, lits, focus) {
  const bar = document.createElement('div');
  bar.className = 'stepbar';
  bar.innerHTML = `<button type="button" class="reset">⟲ Start</button><button type="button" class="prev">‹ Back</button>` +
    `<button type="button" class="next">Next step ›</button><button type="button" class="all">All</button><span class="count"></span>`;
  const cap = document.createElement('div'); cap.className = 'stepcap';
  fig.insertBefore(cap, fig.querySelector('figcaption')); fig.insertBefore(bar, cap);
  // k = 0 … n - 1: the step k; k = n: the whole proof
  const n = steps.length;
  let k = n;
  const show = i => {
    k = i;
    const fin = k === n, s = steps[fin ? n - 1 : k], cur = s.n;
    for (const e of fig.querySelectorAll('[data-step]')) {
      const st = +e.dataset.step;
      e.classList.toggle('hidden-step', st > k);
      e.classList.toggle('cur', st === k && k < n);
    }
    const on = (sel, cls, yes) => fig.querySelectorAll(sel).forEach(e => e.classList.toggle(cls, yes(e)));
    on('.lit', 'path', e => !fin && s.path.includes(e.dataset.id));
    on('.lit', 'curlit', e => !fin && e.dataset.id === cur.id);
    on('.lit', 'connlit', e => !fin && e.dataset.id === cur.to);
    on('.clause', 'curcls', e => !fin && (cur.k === 'start' || cur.k === 'dec' || cur.k === 'ext') && e.dataset.i === cur.i);
    cap.innerHTML = fin ? `<b>The whole proof</b>: ${steps.filter(t => t.conn).length} connections; every path through the matrix contains one. ` +
      `Step through it with <i>Start</i> and <i>Next step</i>.` : caption(s, prover, lits);
    bar.querySelector('.count').textContent = fin ? `${n} steps` : `step ${k + 1} of ${n}`;
    bar.querySelector('.prev').disabled = k === 0;
    bar.querySelector('.next').disabled = k === n;
  };
  bar.querySelector('.reset').onclick = () => show(0);
  bar.querySelector('.prev').onclick = () => show(Math.max(0, k - 1));
  bar.querySelector('.next').onclick = () => show(Math.min(n, k + 1));
  bar.querySelector('.all').onclick = () => show(n);
  const f = steps.findIndex(t => focus === 'axiom' ? t.n.s && !t.n.s.length && t.n.k !== 'red' && t.n.k !== 'lem' : t.n.k === focus);
  show(f >= 0 ? f : n);
}

// ---------------------------------------------------------------- pipeline
// spec: {steps: [{t, f, k}], routes: [{t, f, ax}], end: {t, k}}; k: goal,
// elpi (not checked) or rocq (checked by Rocq).
export function pipelineFigure(spec) {
  const box = s => `<div class="pbox k-${s.k || 'rocq'}"><div class="pt">${esc(s.t)}</div>` +
    (s.f ? `<div class="pf">${esc(s.f)}</div>` : '') + (s.ax ? `<div class="pax">axioms: ${esc(s.ax)}</div>` : '') + `</div>`;
  const arrow = t => `<div class="parrow"><span>${esc(t || '')}</span></div>`;
  return `<div class="pipeline">` + spec.steps.map((s, i) => (i ? arrow(s.a) : '') + box(s)).join('') +
    arrow(spec.fork) + `<div class="proutes">${spec.routes.map(box).join('')}</div>` + arrow(spec.end.a) + box(spec.end) + `</div>`;
}

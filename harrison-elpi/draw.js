// draw.js: the drawings of the page.
//  - tree(spec): a tidy tree as SVG. spec = {tree, flip?, gx?, gy?}; a node is
//    {t: label, k: kind (pos neg var sub cls bad good op plain), s: step at which it
//    appears, e: edge label, ek: edge kind, m: mark under the node ("x" closed, "ok"),
//    ms: step of the mark, mt: text written under the mark (from step ms), c: children}.
//    flip draws the root at the bottom.
//  - stepper(figure): the elements with data-step="k" appear at step k, those with
//    data-until="k" disappear at step k; captions from <ol class="captions">.
const NS = 'http://www.w3.org/2000/svg';
const esc = s => String(s).replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));
const CW = 7.9, NH = 28;

function measure(n) {
  n.w = Math.max(30, [...n.t].length * CW + 18);
  n.nw = n.mt ? Math.max(...n.mt.split('\n').map(l => [...l].length * 6.8 + 10)) : 0;
  (n.c || []).forEach(measure);
}
function place(n, x0, gx) {
  const cs = n.c || [];
  if (!cs.length) { n.span = Math.max(n.w, n.nw); n.x = x0 + n.span / 2; return; }
  let x = x0;
  cs.forEach((c, i) => { place(c, x, gx); x += c.span + gx; });
  const inner = x - gx - x0;
  n.span = Math.max(n.w, n.nw, inner);
  const shift = (n.span - inner) / 2;
  if (shift > 0) cs.forEach(c => shiftTree(c, shift));
  n.x = (cs[0].x + cs[cs.length - 1].x) / 2;
}
function shiftTree(n, d) { n.x += d; (n.c || []).forEach(c => shiftTree(c, d)); }
function depth(n) { return 1 + Math.max(0, ...(n.c || []).map(depth)); }

export function tree(spec) {
  const root = spec.tree, gx = spec.gx ?? 18, gy = spec.gy ?? 62;
  measure(root); place(root, 0, gx);
  const notes = []; (function f(n) { if (n.mt) notes.push(n); (n.c || []).forEach(f); })(root);
  const D = depth(root), H = (D - 1) * gy + NH + 34 + (notes.length ? 34 : 0), W = root.span;
  const y = d => spec.flip ? H - 26 - NH / 2 - d * gy : 14 + NH / 2 + d * gy;
  let edges = '', nodes = '', labels = '', lo = -6, hi = W + 6;   // lo, hi: the drawing's extent, edge labels included
  const walk = (n, d, parent) => {
    const s = n.s ?? 0, cy = y(d), es = Math.max(s, parent ? parent.s ?? 0 : 0);
    if (parent) {
      const py = y(d - 1), dir = spec.flip ? -1 : 1;
      const y1 = py + dir * NH / 2, y2 = cy - dir * NH / 2, my = (y1 + y2) / 2;
      edges += `<path class="edge ${n.ek ? 'k-' + n.ek : ''}" data-step="${es}" d="M${parent.x},${y1} C${parent.x},${my} ${n.x},${my} ${n.x},${y2}"/>`;
      if (n.e) {
        const vertical = Math.abs(n.x - parent.x) < 4;
        const lx = vertical ? n.x + 9 : (parent.x + n.x) / 2 + (n.x > parent.x ? 8 : -8), ly = my + 4;
        const anchor = vertical || n.x > parent.x ? 'start' : 'end';
        const lw = [...n.e].length * 6.7 + 6, rx = anchor === 'start' ? lx - 3 : lx - lw + 3;
        lo = Math.min(lo, rx - 2); hi = Math.max(hi, rx + lw + 2);
        labels += `<g data-step="${es}"><rect class="lbg" x="${rx}" y="${ly - 11}" width="${lw}" height="15" rx="3"/>` +
          `<text class="elabel" x="${lx}" y="${ly}" text-anchor="${anchor}">${esc(n.e)}</text></g>`;
      }
    }
    nodes += `<g class="node k-${n.k || 'plain'}" data-step="${s}"><rect x="${n.x - n.w / 2}" y="${cy - NH / 2}" width="${n.w}" height="${NH}" rx="8"/>` +
      `<text x="${n.x}" y="${cy + 4.5}" text-anchor="middle">${esc(n.t)}</text></g>`;
    if (n.m) {
      const my = cy + (spec.flip ? -NH / 2 - 8 : NH / 2 + 19);
      nodes += `<text class="${n.m === 'x' ? 'mark-bad' : 'mark-good'}" data-step="${n.ms ?? s}" x="${n.x}" y="${my}" text-anchor="middle">${n.m === 'x' ? '✕' : '✓'}</text>`;
    }
    if (n.mt) {
      const lines = n.mt.split('\n'), ty = cy + NH / 2 + (n.m ? 36 : 16);
      nodes += `<text class="t-small mnote" data-step="${n.ms ?? s}" x="${n.x}" y="${ty}" text-anchor="middle">` +
        lines.map((l, i) => `<tspan x="${n.x}" dy="${i ? 14 : 0}">${esc(l)}</tspan>`).join('') + `</text>`;
    }
    (n.c || []).forEach(c => walk(c, d + 1, n));
  };
  walk(root, 0, null);
  return `<svg xmlns="${NS}" viewBox="${lo} 0 ${hi - lo} ${H}" style="max-width:${Math.max(hi - lo, 200) * 1.3}px;margin:0 auto">${edges}${labels}${nodes}</svg>`;
}

// Build the trees of a container: <script type="application/json" class="tree">.
export function buildTrees(scope = document) {
  for (const s of scope.querySelectorAll('script.tree')) {
    const spec = JSON.parse(s.textContent);
    s.insertAdjacentHTML('afterend', tree(spec));
    s.remove();
  }
}

export function stepper(fig, { auto = false, loop = false, delay = 1300, capEl = null, dim = false } = {}) {
  const els = [...fig.querySelectorAll('[data-step],[data-until]')];
  const caps = [...fig.querySelectorAll('ol.captions > li')].map(li => li.innerHTML);
  const n = Math.max(caps.length - 1, ...els.map(e => +(e.dataset.step || 0)), ...els.map(e => +(e.dataset.until || 0) - 1), 0);
  let k = auto ? 0 : 0, timer = null;
  let bar, cap = capEl, pips;
  if (!auto) {
    bar = document.createElement('div');
    bar.className = 'stepbar';
    bar.innerHTML = `<button class="reset" title="Back to the start">⟲ Start</button><button class="prev">‹ Back</button>` +
      `<button class="next">Next step ›</button><button class="play">▶ Play</button><span class="pips">${'<i></i>'.repeat(n + 1)}</span>`;
    cap = document.createElement('div'); cap.className = 'stepcap';
    const fc = fig.querySelector('figcaption');
    fig.insertBefore(bar, fc); fig.insertBefore(cap, fc);
    pips = [...bar.querySelectorAll('.pips i')];
    bar.querySelector('.reset').onclick = () => { stop(); show(0); };
    bar.querySelector('.prev').onclick = () => { stop(); show(Math.max(0, k - 1)); };
    bar.querySelector('.next').onclick = () => { stop(); show(Math.min(n, k + 1)); };
    bar.querySelector('.play').onclick = () => {
      if (timer) { stop(); return; }
      if (k >= n) show(0);
      bar.querySelector('.play').textContent = '❚❚ Pause';
      timer = setInterval(() => { if (k >= n) stop(); else show(k + 1); }, delay);
    };
  }
  function stop() { if (timer) clearInterval(timer); timer = null; if (bar) bar.querySelector('.play').textContent = '▶ Play'; }
  function show(i) {
    k = i;
    for (const e of els) {
      const s = +(e.dataset.step || 0), u = e.dataset.until === undefined ? Infinity : +e.dataset.until;
      e.classList.toggle(dim ? 'dim-step' : 'hidden-step', !(s <= k && k < u));
    }
    if (cap) cap.innerHTML = caps[k] ?? caps[caps.length - 1] ?? '';
    if (bar) {
      bar.querySelector('.prev').disabled = k === 0;
      bar.querySelector('.next').disabled = k === n;
      pips.forEach((p, j) => p.classList.toggle('on', j <= k));
    }
  }
  show(0);
  if (auto) {
    timer = setInterval(() => { if (k >= n) { if (loop) show(0); } else show(k + 1); }, delay);
  }
  return { show };
}

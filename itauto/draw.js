// draw.js: the page's drawings, from the JSON data computed by the Elpi
// predicates of draw.elpi (draw-table, draw-clauses, draw-search).
//   tableFigure(d)    the numbered table: one box per node, arrows to the nodes it points to
//   clausesFigure(d)  the clauses, grouped by the node they come from
//   searchFigure(d)   the search as a tree: steps top to bottom, cases side by side
const NS = 'http://www.w3.org/2000/svg';
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
// width of a text in the figures' font (Noto Sans Mono 13px: 7.8 px a character)
const CW = 7.8, LH = 17;
const textW = s => [...s].reduce((w, c) => w + (c.charCodeAt(0) < 128 ? CW : 9.6), 0);

function svg(w, h, body, label) {
  return `<svg xmlns="${NS}" viewBox="0 0 ${w} ${h}" style="max-width:${w}px" role="img" aria-label="${esc(label)}">${body}</svg>`;
}
const arrowDef = `<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" class="ahead"/></marker></defs>`;

// ------------------------------------------------------------- the table
// rows by height: the goal at the top, the atoms at the bottom
export function tableFigure(d) {
  const nodes = d.nodes, level = [];
  for (const n of nodes) level[n.id] = n.kids.length ? 1 + Math.max(...n.kids.map(k => level[k])) : 0;
  const top = Math.max(...level), rows = [];
  for (const n of nodes) (rows[top - level[n.id]] ??= []).push(n);
  const label = n => `#${n.id}  ${n.text}`;
  const bw = n => textW(label(n)) + 18, BH = 28, GAP = 14, VG = 46;
  const W = Math.max(...rows.map(r => r.reduce((s, n) => s + bw(n), 0) + GAP * (r.length - 1))) + 20;
  const pos = [];
  rows.forEach((r, i) => {
    let x = (W - (r.reduce((s, n) => s + bw(n), 0) + GAP * (r.length - 1))) / 2;
    for (const n of r) { pos[n.id] = { x, y: 10 + i * (BH + VG), w: bw(n) }; x += bw(n) + GAP; }
  });
  const H = 10 + rows.length * (BH + VG) - VG + 10;
  let edges = '', boxes = '';
  for (const n of nodes) for (const k of n.kids) {
    const a = pos[n.id], b = pos[k];
    edges += `<line class="tedge" x1="${a.x + a.w / 2}" y1="${a.y + BH}" x2="${b.x + b.w / 2}" y2="${b.y - 2}" marker-end="url(#ah)"/>`;
  }
  for (const n of nodes) {
    const p = pos[n.id];
    boxes += `<g class="tnode k-${n.kind}${n.id === d.goal ? ' goal' : ''}"><title>#${n.id} means ${esc(n.formula)}</title>` +
      `<rect x="${p.x}" y="${p.y}" width="${p.w}" height="${BH}" rx="7"/>` +
      `<text x="${p.x + 9}" y="${p.y + 19}"><tspan class="num">#${n.id}</tspan>  ${esc(n.text)}</text></g>`;
  }
  return figure(svg(W, H, arrowDef + edges + boxes, 'the table of nodes'), 'table');
}

// ------------------------------------------------------------- the clauses
export function clausesFigure(d) {
  const f = document.createElement('figure');
  f.className = 'fig clauses';
  const start = `<div class="cstart"><span class="tag k-units">start</span> hypotheses: ${d.hyps.map(h => `<code>${esc(h)}</code>`).join(', ') || 'none'}; goal <code>${esc(d.goal)}</code></div>`;
  const groups = d.groups.map(g => `<div class="cgroup ${g.role}"><div class="chead">${g.role === 'use' ? 'using' : 'proving'} <code>${esc(g.node)}</code> gives</div>` +
    g.clauses.map(c => `<div class="cl"><code>${esc(c)}</code></div>`).join('') +
    (g.aside ? `<div class="cl aside">and <code>${esc(g.node)}</code> is set aside, to try later by a sub-search</div>` : '') + '</div>').join('');
  f.innerHTML = start + `<div class="cgroups">${groups}</div>`;
  return f;
}

// ------------------------------------------------------------- the search
// a tree: each node a box of lines; the children of a node side by side
// under it (one child: straight below)
export function searchFigure(d) {
  const PADX = 8, PADY = 6, HG = 16, VG = 22;
  const size = n => {
    n.w = Math.max(40, ...n.lines.map(textW)) + 2 * PADX;
    n.h = n.lines.length ? n.lines.length * LH + 2 * PADY : 0;
    n.kids = n.kids.filter(k => k.kind !== 'end');
    n.kids.forEach(size);
    const kw = n.kids.reduce((s, k) => s + k.tw, 0) + HG * Math.max(0, n.kids.length - 1);
    n.tw = Math.max(n.w, kw);
  };
  size(d.tree);
  let H = 0, body = '';
  const place = (n, x0, y) => {
    n.x = x0 + (n.tw - n.w) / 2; n.y = y; H = Math.max(H, y + n.h);
    const kw = n.kids.reduce((s, k) => s + k.tw, 0) + HG * Math.max(0, n.kids.length - 1);
    let x = x0 + (n.tw - kw) / 2;
    for (const k of n.kids) { place(k, x, y + n.h + VG); x += k.tw + HG; }
  };
  place(d.tree, 10, 10);
  const draw = n => {
    for (const k of n.kids)
      body += `<path class="sedge${k.kind === 'skipped' ? ' skip' : ''}${k.kind === 'sub' ? ' sub' : ''}" d="M${n.x + n.w / 2},${n.y + n.h} C${n.x + n.w / 2},${n.y + n.h + VG / 2} ${k.x + k.w / 2},${k.y - VG / 2} ${k.x + k.w / 2},${k.y - 2}" marker-end="url(#ah)"/>`;
    body += `<g class="snode k-${n.kind}"><rect x="${n.x}" y="${n.y}" width="${n.w}" height="${n.h}" rx="7"/>` +
      n.lines.map((l, i) => `<text x="${n.x + PADX}" y="${n.y + PADY + 13 + i * LH}">${esc(l)}</text>`).join('') + '</g>';
    n.kids.forEach(draw);
  };
  draw(d.tree);
  const W = d.tree.tw + 20;
  return figure(svg(W, H + 10, arrowDef + body, 'the search tree'), 'search');
}

function figure(inner, kind) {
  const f = document.createElement('figure');
  f.className = 'fig ' + kind;
  f.innerHTML = inner;
  return f;
}

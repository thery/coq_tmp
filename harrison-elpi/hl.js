// hl.js: a small Elpi highlighter (comments, strings, keywords, attributes,
// variables, numbers, the operators :- ==> =!=> \ ). highlight(text) -> HTML.
const KW = new Set(['pred', 'func', 'data', 'symb', 'kind', 'type', 'typeabbrev', 'pi', 'sigma', 'accumulate', 'namespace',
  'mode', 'macro', 'is', 'not', 'if', 'std.findall', 'std.map', 'std.forall', 'std.mem', 'std.fold', 'fail', 'true']);
const esc = s => s.replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));
const TOKEN = /(%[^\n]*)|("(?:[^"\\]|\\.)*")|(:[a-z][a-z-]*\b)|(\b[A-Z_][A-Za-z0-9_']*)|(\b\d+(?:\.\d+)?\b)|(:-|=!=>|==>|=>|\\|\|\||&&|-->|<-->|\{|\}|!)|([a-z][A-Za-z0-9_.'-]*[A-Za-z0-9_'])|(\s+|.)/g;

export function highlight(text) {
  let out = '', m;
  TOKEN.lastIndex = 0;
  while ((m = TOKEN.exec(text))) {
    const [t, com, str, attr, v, num, op, id] = m;
    if (com) out += `<span class="hl-com">${esc(com)}</span>`;
    else if (str) out += `<span class="hl-str">${esc(str)}</span>`;
    else if (attr) out += `<span class="hl-attr">${esc(attr)}</span>`;
    else if (v) out += `<span class="hl-var">${esc(v)}</span>`;
    else if (num) out += `<span class="hl-num">${num}</span>`;
    else if (op) out += `<span class="hl-op">${esc(op)}</span>`;
    else if (id) out += KW.has(id) ? `<span class="hl-kw">${esc(id)}</span>` : esc(id);
    else out += esc(t);
  }
  return out;
}

// One <span class="ln"> per line (line numbers by CSS counter, or NUMBERS[i] for
// line i when given: the real numbers of the lines of an excerpt, '' for a gap).
export function withLines(html, numbers) {
  // close and reopen the spans that cross a line break
  const lines = [];
  let open = [];
  for (const raw of html.split('\n')) {
    let line = open.join('') + raw;
    const re = /<span[^>]*>|<\/span>/g; let m;
    const st = [...open];
    while ((m = re.exec(raw))) { if (m[0] === '</span>') st.pop(); else st.push(m[0]); }
    line += '</span>'.repeat(st.length);
    open = st;
    const n = numbers ? ` data-n="${numbers[lines.length] ?? ''}"` : '';
    lines.push(`<span class="ln"${n}>${line || ' '}</span>`);
  }
  return lines.join('');
}

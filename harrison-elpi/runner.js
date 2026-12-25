// runner.js: Elpi (the API of the npm package elpi-webrunner, elpi-api.js)
// behind a tiny API, shared by the page's Web Worker (worker.js) and the Node
// test (test/run-all.cjs).
//   HRunner.init(load, getText)  starts Elpi (load is elpiApi.load), reads every
//                                file of files.json into a virtual file system
//   HRunner.run(main, goal)      compiles main (once) and runs goal against it
//     -> {ok, out, err, msg, answer, ms, loadMs}
//   HRunner.judge(result)        reads the values and the verdict of a gallery query
// The files are at /elpi/PATH, PATH as in files.json (e.g. prop.elpi,
// tests/prop-examples.elpi). accumulate looks for a file next to the file that
// accumulates it (so relative paths work), then in /elpi/, as `elpi -I .` does.
// main can be a path or the bare name of a file (prop-examples.elpi).
(function () {
  const ROOT = '/elpi/';
  let A = null, elpi = null, out = '', err = '';
  const files = new Map(), progs = new Map();
  const now = () => performance.now();

  // a/b/../c -> a/c
  function normalize(p) {
    const parts = [];
    for (const x of p.split('/')) {
      if (x === '..') parts.pop();
      else if (x !== '.' && x !== '') parts.push(x);
    }
    return '/' + parts.join('/');
  }
  function resolve(unit, cwd) {
    const u = unit.endsWith('.elpi') ? unit : unit + '.elpi';
    const dirs = u.startsWith('/') ? [''] : [cwd || ROOT, ROOT];
    for (const d of dirs) {
      const p = normalize(d + '/' + u);
      if (files.has(p)) return p;
    }
    throw new Error(`accumulate ${unit}: no file ${u} in ${cwd || ROOT} or ${ROOT}`);
  }
  function pathOf(main) {
    if (files.has(ROOT + main)) return ROOT + main;
    const all = [...files.keys()].filter(p => p.endsWith('/' + main));
    if (all.length === 1) return all[0];
    throw new Error(`no file ${main}`);
  }

  async function init(load, getText) {
    A = await load();
    A.Setup.setStdFormatter(s => { out += s; });
    A.Setup.setErrFormatter(s => { err += s; });
    const list = JSON.parse(await getText('files.json'));
    const texts = await Promise.all(list.map(getText));
    list.forEach((f, i) => files.set(ROOT + f, texts[i]));
    elpi = A.Setup.init({ fileResolver: resolve, fileReader: p => files.get(normalize(p)) ?? null });
    return A.backend;
  }

  function program(main) {
    const path = pathOf(main);
    if (!progs.has(path)) {
      const fail = e => new Error(`compiling ${main} failed: ${e.text || e.message}`);
      const ast = A.Parse.programFrom(elpi, files.get(path), { source: path });
      if (ast.errors.length) throw fail(ast.errors[0]);
      const p = A.Compile.program(elpi, ast.program);
      if (p.errors.length) throw fail(p.errors[0]);
      progs.set(path, p.program);
    }
    return progs.get(path);
  }

  // the values of the query's variables, one per line (not _X, nor X_); the line
  // breaks of Elpi's printer become spaces (the page wraps long lines)
  const answer = as => Object.entries(as).filter(([x]) => !/^[_%]|_$/.test(x))
    .map(([x, v]) => `${x} = ${v.replace(/\n\s*/g, ' ')}\n`).join('');

  function run(main, goal) {
    const t0 = now();
    const prog = program(main);
    const t1 = now();
    out = ''; err = '';
    const res = (ok, msg = '', ans = '') => ({ ok, out, err, msg, answer: ans, ms: now() - t1, loadMs: t1 - t0 });
    try {
      const g = A.Parse.query(elpi, goal.trim().replace(/\.$/, ''));
      if (g.error) return res(false, g.error.text);
      const q = A.Compile.query(prog, g.query);
      if (q.error) return res(false, q.error.text);
      const r = A.Execute.once(A.Compile.optimize(q.query));
      if (r.outcome === 'success') return res(true, '', answer(r.assignments));
      return res(false, r.outcome === 'noMoreSteps' ? 'no more steps' : '');
    } catch (e) {
      return res(false, e.text || e.message || String(e));
    }
  }
  // The result of a gallery query (the goal written by tools/queries.mjs): its lines
  // "@@Var = value" are the values of the query's variables (bindings), "@@correct" or
  // "@@wrong" the comparison with the expected values (verdict; "@@unbound": a variable
  // was left without a value); they are taken out of the output.
  //   -> the result with {bindings, verdict, correct}
  function judge(r) {
    const bindings = [], keep = [];
    let verdict = null;
    for (const l of (r.out || "").split("\n")) {
      const m = /^@@(.*)$/.exec(l);
      if (!m) keep.push(l);
      else if (/^(correct|wrong|unbound)$/.test(m[1])) verdict = m[1];
      else bindings.push(m[1]);
    }
    return { ...r, out: keep.join("\n"), bindings, verdict, correct: r.ok && verdict === "correct" };
  }
  const api = { init, run, program, judge };
  globalThis.HRunner = api;
  if (typeof module !== 'undefined') module.exports = api;
})();

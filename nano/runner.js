// runner.js: Elpi (the API of the npm package elpi-webrunner, elpi-api.js)
// behind a small API, shared by the page's Web Worker (worker.js) and the
// Node test (test/run-all.cjs). Adapted from the Harrison demo's runner.
//   NRunner.init(load, getText)  starts Elpi (load is elpiApi.load), reads the
//                                files of files.json into a virtual file system
//   NRunner.run(main, goal)      compiles main (once) and runs goal against it
//     -> {ok, out, err, msg, bindings: [[X, value]...], verdict, ms, loadMs}
// The values of the query's variables are kept as Elpi prints them, line
// breaks included (the page shows long values in a scrolling block). A line
// "@@correct" or "@@wrong" printed by the gallery's check is taken out of
// the output and becomes the verdict.
(function () {
  const ROOT = '/elpi/';
  let A = null, elpi = null, out = '', err = '';
  const files = new Map(), progs = new Map();
  const now = () => performance.now();

  function resolve(unit, cwd) {
    const u = unit.endsWith('.elpi') ? unit : unit + '.elpi';
    if (files.has(ROOT + u)) return ROOT + u;
    throw new Error(`accumulate ${unit}: no file ${u}`);
  }

  async function init(load, getText) {
    A = await load();
    A.Setup.setStdFormatter(s => { out += s; });
    A.Setup.setErrFormatter(s => { err += s; });
    const list = JSON.parse(await getText('files.json'));
    const texts = await Promise.all(list.map(getText));
    list.forEach((f, i) => files.set(ROOT + f, texts[i]));
    elpi = A.Setup.init({ fileResolver: resolve, fileReader: p => files.get(p) ?? null });
    return A.backend;
  }

  function program(main) {
    const path = ROOT + main;
    if (!files.has(path)) throw new Error(`no file ${main}`);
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

  // the query's variables, in the order of the query, without _X and X_
  function bindings(goal, as) {
    const order = [...goal.matchAll(/\b[A-Z][A-Za-z0-9_']*/g)].map(m => m[0]);
    const names = Object.keys(as).filter(x => !/^[_%]|_$/.test(x));
    names.sort((a, b) => order.indexOf(a) - order.indexOf(b));
    return names.map(x => [x, as[x]]);
  }

  function run(main, goal) {
    const t0 = now();
    const prog = program(main);
    const t1 = now();
    out = ''; err = '';
    const res = (ok, msg = '', bs = []) => {
      const keep = [], marks = [];
      for (const l of out.split('\n')) { if (/^@@(correct|wrong)\s*$/.test(l)) marks.push(l.trim().slice(2)); else keep.push(l); }
      return { ok, out: keep.filter((l, i, a) => i < a.length - 1 || l !== '').join('\n'), err, msg,
               bindings: bs, verdict: marks[0] || null, ms: now() - t1, loadMs: t1 - t0 };
    };
    try {
      const g = A.Parse.query(elpi, goal.trim().replace(/\.$/, ''));
      if (g.error) return res(false, g.error.text);
      const q = A.Compile.query(prog, g.query);
      if (q.error) return res(false, q.error.text);
      const r = A.Execute.once(A.Compile.optimize(q.query));
      if (r.outcome === 'success') return res(true, '', bindings(goal, r.assignments));
      return res(false, r.outcome === 'noMoreSteps' ? 'no more steps' : '');
    } catch (e) {
      return res(false, e.text || e.message || String(e));
    }
  }
  const api = { init, run, program };
  globalThis.NRunner = api;
  if (typeof module !== 'undefined') module.exports = api;
})();

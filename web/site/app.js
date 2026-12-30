"use strict";
{
const { parse, ghost, render, esc, clip, plural } = Output;
const $ = (s) => document.querySelector(s);
const store = {
  get(k) { try { return localStorage.getItem("maude:" + k); } catch { return null; } },
  set(k, v) { try { v == null ? localStorage.removeItem("maude:" + k) : localStorage.setItem("maude:" + k, v); } catch {} },
};
const TIME_LIMIT = 10000;

/* ---------- documents ---------- */
let lib = {}, groups = [], library = new Map(), title = new Map(), file = "tour";
const saved = (n) => store.get("doc:" + n);
const textOf = (n) => saved(n) ?? library.get(n) ?? "";
const scratch = () => (store.get("scratch") || "").split("\n").filter(Boolean);
const known = (n) => library.has(n) || scratch().includes(n);

function fillPicker() {
  const opt = (n) => `<option value="${esc(n)}">${esc(title.get(n) || n)}${library.has(n) && saved(n) != null ? " (edited)" : ""}</option>`;
  const group = (label, ns) => (ns.length ? `<optgroup label="${esc(label)}">${ns.map(opt).join("")}</optgroup>` : "");
  $("#file").innerHTML = groups.map((g) => group(g.group, g.files.map((f) => f.name))).join("") + group("Yours", scratch());
  $("#file").value = file;
  $("#reset").hidden = !(library.has(file) && saved(file) != null);
  const names = [...library.keys()], next = names[names.indexOf(file) + 1];
  $("#next").hidden = !library.has(file) || !next;
  $("#next").dataset.file = next || "";
  $("#next").title = next ? title.get(next) : "";
}

/* ---------- interpreter ---------- */
let worker = null, wasm = null, ready = false, runId = 0, stopped = null, beat = 0;
let results = [], live = [], running = false, reached = 0, startedAt = 0, sentSrc = "", sentLines = [];

function boot() {
  ready = false;
  worker?.terminate();
  worker = new Worker("worker.js");
  worker.onmessage = onWorker;
  worker.onerror = (e) => { status("The interpreter failed to load"); console.error(e.message); };
  worker.postMessage({ type: "init", wasm: wasm.slice(0), lib });
}

function run() {
  if (!wasm) return;
  const src = view.state.doc.toString();
  if (stopped && stopped.src === src) return;
  stopped = null;
  // A command that is still busy with an older text cannot be interrupted: restart.
  if (running && ready && performance.now() - beat > 400) boot();
  sentSrc = src; live = []; reached = 0; running = true; startedAt = beat = performance.now();
  sentLines = [0]; for (let i = src.indexOf("\n"); i >= 0; i = src.indexOf("\n", i + 1)) sentLines.push(i + 1);
  runId++;
  if (ready) worker.postMessage({ type: "run", id: runId, src });
}

const lineFrom = (n) => sentLines[Math.min(Math.max(n, 1), sentLines.length) - 1];
const lineTo = (n) => (n < sentLines.length ? sentLines[n] - 1 : sentSrc.length);

// Add to an error what most often is behind it.
function hint(e, c) {
  if (!/no parse|does not end/i.test(e.text)) return;
  const src = sentSrc.slice(c.start, c.stop);
  if (/^\s*(red|reduce|rew|rewrite|search|match|parse|srew|srewrite)\b/.test(src)) {
    const m = /\n[ \t]*(red|reduce|rew|rewrite|frew|frewrite|search|match|xmatch|srew|srewrite|parse|show|fmod|mod|smod)\s/.exec(src);
    if (m) e.text += `\nA new “${m[1]}” begins before this command has ended. Commands end with a space and a period.`;
    else if (/[^\s.]\.\s*$/.test(src)) e.text += "\nThe period needs a space before it.";
  }
}

function onWorker({ data }) {
  if (data.type === "ready") {
    ready = true;
    beat = performance.now();
    if (running) worker.postMessage({ type: "run", id: runId, src: sentSrc });
    else run();
  } else if (data.type === "results") {
    if (data.id !== runId) return;
    beat = performance.now();
    for (const item of data.out) {
      const view = parse(item), start = lineFrom(item.line), stop = lineTo(item.stop);
      const c = { item, view, start: start + /^\s*/.exec(sentSrc.slice(start, stop))[0].length, stop };
      for (const e of view.errors) { e.start = lineFrom(e.line); e.stop = lineTo(e.line); hint(e, c); }
      live.push(c);
      reached = stop;
    }
    if (data.end) { running = false; show(true); }
    else if (performance.now() - startedAt > 250) show(false);
  } else if (data.type === "crash") halt(data.text);
}

// Stop the current run and pin the reason to the command that was running.
function halt(text) {
  let start = reached;
  // skip blank lines and comments
  for (let m; (m = /^\s*(?:(?:\*\*\*|---)\s*\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|(?:\*\*\*|---)[^\n]*)|^\s+/.exec(sentSrc.slice(start))) && m[0];) start += m[0].length;
  let stop = sentSrc.indexOf("\n", start); if (stop < 0) stop = sentSrc.length;
  const item = { key: "", line: 0, stop: 0, out: [], steps: [], rules: 0, others: 0 };
  live.push({ item, start, stop, view: { key: "", errors: [{ kind: "error", start, stop, text }], results: [], end: "", echo: "", raw: "" } });
  running = false; stopped = { src: sentSrc };
  boot();
  show(true);
}

setInterval(() => {
  if (!running || !ready) return;
  const t = performance.now();
  if (t - beat > TIME_LIMIT) halt("Stopped after 10 seconds. This command may never end. (Try a limit, such as rewrite [20] or search [1, 10].)");
  else if (t - startedAt > 250) { status("Running…"); $("#stop").hidden = false; pending(); }
}, 200);

/* ---------- the language ---------- */
const { EditorView, EditorState, StateField, StateEffect, Decoration, WidgetType } = CM;
const words = (s) => new Set(s.split(" "));
// Words that count as keywords only where a statement or command begins,
// since any of them may also be somebody's operator.
const START = words("fmod mod smod fth th sth omod oth view endfm endm endsm endfth endth endsth endom endoth endv protecting pr including inc extending ex using us generated-by gb sort sorts subsort subsorts op ops var vars mb cmb eq ceq cq rl crl strat strats sd csd reduce red rewrite rew frewrite frew srewrite srew dsrewrite dsrew search match xmatch parse continue cont select show set trace load sload in");
const HEAD = words("fmod mod smod fth th sth omod oth view"), LINE = words("load sload in"), COND = words("ceq cq crl cmb csd search match xmatch");
const ATTR = words("assoc comm idem id: iter ctor memo ditto prec gather strat frozen format poly special owise otherwise nonexec label metadata print variant left right");
const IF = words("if then else fi");

const maude = CM.StreamLanguage.define({
  name: "maude",
  startState: () => ({ paren: 0, vars: {}, decl: 0, fresh: true, key: "", square: 0, attrs: false }),
  copyState: (s) => ({ ...s, vars: { ...s.vars } }),
  token(st, s) {
    if (s.paren) {
      while (!st.eol() && s.paren) { const c = st.next(); if (c === "`") st.next(); else if (c === "(") s.paren++; else if (c === ")") s.paren--; }
      return "comment";
    }
    if (st.sol() && LINE.has(s.key)) { s.key = ""; s.fresh = true; }
    if (st.eatSpace()) return null;
    if (st.match(/^(\*\*\*|---)/)) {
      if (st.match(/^\s*\(/)) { s.paren = 1; return "comment"; }
      const heading = st.column() < 4 && st.match(/^\s\d+\. /, false);
      st.skipToEnd();
      return heading ? "heading" : "comment";
    }
    if (s.fresh) {
      const m = st.match(/^[^\s()[\]{},]+/, false);
      if (m && START.has(m[0])) {
        st.match(m[0]); s.key = m[0]; s.fresh = m[0].startsWith("end"); s.attrs = false; s.square = 0; s.decl = /^vars?$/.test(m[0]) ? 1 : 0;
        if (HEAD.has(m[0])) s.vars = {};
        return "keyword";
      }
      if (m && m[0] !== ".") { s.fresh = false; s.key = ""; }
    }
    if (st.eat("[")) { s.square++; s.attrs = /^(ops?|c?eq|ceq|c?mb|c?rl|strats?|c?sd)$/.test(s.key); return "bracket"; }
    if (st.eat("]")) { s.square = Math.max(0, s.square - 1); return "bracket"; }
    if (st.match(/^[(){},]/)) return "bracket";
    if (st.match(/^"(?:[^"\\]|\\.)*"/)) return "string";
    const m = st.match(/^[^\s()[\]{},]+/);
    if (!m) { st.next(); return null; }
    const w = m[0];
    if (w === ".") { s.fresh = true; s.key = ""; return "operator"; }
    if (w === "is" && HEAD.has(s.key)) { s.fresh = true; return "keyword"; }
    if (HEAD.has(s.key)) return s.key === "view" && /^(from|to)$/.test(w) ? "keyword" : w === "::" ? "operator" : "namespace";
    if (s.decl === 1) { if (w === ":") { s.decl = 0; return "operator"; } s.vars[w] = 1; return "variableName"; }
    if (s.square && s.attrs && ATTR.has(w)) return "attributeName";
    if (s.vars[w] || /^[^\s:"']+:\[?[A-Z][\w`$]*$/.test(w)) return "variableName";
    if (IF.has(w) || (COND.has(s.key) && /^(such|that)$/.test(w)) || (/^d?srew/.test(s.key) && w === "using")) return "keyword";
    if (/^-?\d+(\/\d+|\.\d+(e[-+]?\d+)?)?$/.test(w)) return "number";
    if (/^'./.test(w)) return "string";
    if (/^(=|=>|=>[1*+!#]|->|~>|<|:|::|:=|\/\\|<=\?)$/.test(w)) return "operator";
    return null;
  },
  languageData: { commentTokens: { line: "***" } },
});
const T = CM.tags;
const colours = CM.HighlightStyle.define([
  { tag: T.keyword, color: "var(--kw)", fontWeight: "600" }, { tag: T.attributeName, color: "var(--kw)" }, { tag: T.namespace, fontWeight: "600" },
  { tag: T.comment, color: "var(--prose)" }, { tag: T.heading, color: "var(--hot)", fontWeight: "700" },
  { tag: T.variableName, color: "var(--ok)" }, { tag: [T.number, T.string], color: "var(--lit)" }, { tag: [T.operator, T.bracket], color: "var(--mute)" },
]);

/* ---------- editor ---------- */
class Ghost extends WidgetType {
  constructor(text, cls) { super(); this.text = text; this.cls = cls; }
  eq(o) { return o.text === this.text && o.cls === this.cls; }
  toDOM() { const s = document.createElement("span"); s.className = "cm-ghost " + this.cls; s.textContent = this.text; return s; }
}
const setMarks = StateEffect.define(), marks = StateField.define({
  create: () => Decoration.none,
  update(v, tr) { v = v.map(tr.changes); for (const e of tr.effects) if (e.is(setMarks)) v = e.value; return v; },
  provide: (f) => EditorView.decorations.from(f),
});

const SNIPS = [
  ["fmod", "fmod ${NAME} is\n  sort ${Sort} .\n  op ${c} : -> ${Sort} [ctor] .\nendfm", "functional module"],
  ["mod", "mod ${NAME} is\n  sort ${State} .\n  ops ${a b} : -> ${State} [ctor] .\n  rl [${step}] : a => b .\nendm", "system module"],
  ["search", "search ${start} =>* ${goal} .", "every future"],
  ["op", "op ${name} : ${Sort} -> ${Sort} .", "operator"],
].map(([label, t, detail]) => CM.snippetCompletion(t, { label, detail, type: "text", boost: 1 }));
const complete = (cx) => {
  const w = cx.matchBefore(/[^\s()[\],{}_]+/);
  if (!w || (w.to - w.from < 2 && !cx.explicit)) return null;
  if (/^\s*(\*\*\*|---)/.test(cx.state.doc.lineAt(cx.pos).text)) return null;
  const names = new Map();
  for (const { item: { module: m } } of results) if (m) {
    names.set(m.name, "class");
    for (const s of m.sorts) names.set(s, "type");
    for (const o of m.ops) for (const t of o.n.split(/[\s_[\](),{}]+/)) if (t.length > 1) names.set(t, "function");
  }
  return { from: w.from, options: [...SNIPS, ...[...START, ...ATTR].filter((k) => !SNIPS.some((s) => s.label === k)).map((label) => ({ label, type: "keyword" })), ...[...names].map(([label, type]) => ({ label, type }))], validFor: /^[^\s()[\],{}_]*$/ };
};

let timer = 0;
const makeState = (doc) => EditorState.create({
  doc,
  extensions: [
    CM.lineNumbers(), CM.lintGutter(), CM.history(), CM.drawSelection(), CM.highlightActiveLine(), CM.highlightActiveLineGutter(),
    CM.bracketMatching(), CM.highlightSelectionMatches(), CM.autocompletion({ override: [complete] }),
    maude, CM.syntaxHighlighting(colours), CM.indentUnit.of("  "), EditorView.lineWrapping, marks,
    CM.keymap.of([...CM.completionKeymap, ...CM.searchKeymap, ...CM.historyKeymap, ...CM.lintKeymap, CM.indentWithTab, ...CM.defaultKeymap]),
    EditorView.contentAttributes.of({ "aria-label": "Maude source", autocapitalize: "off", autocorrect: "off", spellcheck: "false" }),
    EditorView.updateListener.of((u) => {
      if (u.docChanged) {
        const now = u.state.doc.toString(), was = saved(file) != null;
        store.set("doc:" + file, library.has(file) && now === library.get(file) ? null : now);
        if ((saved(file) != null) !== was) fillPicker();
        results = results.map((c) => shift(c, u.changes)); // keep positions honest until the new run lands
        clearTimeout(timer); timer = setTimeout(run, 80);
      }
      if (u.selectionSet || u.docChanged) renderHere();
    }),
  ],
});
const shift = (c, ch) => {
  const move = (o) => ({ ...o, start: ch.mapPos(Math.min(o.start, ch.length), 1), stop: ch.mapPos(Math.min(o.stop, ch.length), -1) });
  return { ...move(c), view: { ...c.view, errors: c.view.errors.map(move) } };
};
const view = new EditorView({ parent: $("#ed"), state: makeState("") });

/* ---------- output ---------- */
const status = (s) => { if ($("#status").textContent !== s) $("#status").textContent = s; };

function pending() {
  const doc = view.state.doc, from = Math.min(reached, doc.length), out = [];
  for (let n = doc.lineAt(from).number + (from ? 1 : 0); n <= doc.lines; n++) out.push(Decoration.line({ class: "cm-pending" }).range(doc.line(n).from));
  view.dispatch({ effects: setMarks.of(Decoration.set([...ghosts(), ...out], true)) });
}

function ghosts() {
  const doc = view.state.doc, out = [], used = new Set();
  for (const c of results) {
    const g = ghost(c.item, c.view); if (!g) continue;
    // an error stands where it is, a result after the command
    const line = doc.lineAt(Math.min(c.view.errors.length ? c.view.errors[0].stop : c.stop, doc.length));
    if (used.has(line.number)) continue;
    used.add(line.number);
    out.push(Decoration.widget({ widget: new Ghost(...g), side: 1 }).range(line.to));
  }
  return out;
}

function show(end) {
  if (view.state.doc.toString() !== sentSrc) return;
  results = live.slice();
  const errs = results.flatMap((c) => c.view.errors), bad = errs.filter((e) => e.kind === "error").length;
  const done = results.filter((c) => c.view.echo).length;
  view.dispatch({ effects: setMarks.of(Decoration.set(ghosts(), true)) });
  view.dispatch(CM.setDiagnostics(view.state, errs.map((e) => ({ from: e.start, to: Math.max(e.stop, e.start), severity: e.kind, message: e.text }))));
  if (end) {
    $("#stop").hidden = true;
    status(bad ? plural(bad, "problem") : done ? `${plural(done, "command")} run` : "Ready");
  } else pending();
  renderHere(); renderAll();
}

let hereKey = "", seen = null;
function current() {
  const doc = view.state.doc, line = doc.lineAt(view.state.selection.main.head);
  // the command that touches the cursor's line, else the last one before it
  return results.find((c) => c.start <= line.to && c.stop >= line.from) || results.filter((c) => c.stop < line.from).pop() || null;
}
function renderHere() {
  const c = current(), n = c ? view.state.doc.lineAt(Math.min(c.start, view.state.doc.length)).number : 0;
  const html = `<h2>At the cursor<span>${c ? "line " + n : ""}</span></h2>` + (c ? render(c.item, c.view) : `<p class="meta">Nothing here yet. Put the cursor on a command, or on a module.</p>`);
  if (html !== hereKey) { $("#here").innerHTML = hereKey = html; seen = c; if (!running) $("#info").scrollTop = 0; }
  const i = String(results.indexOf(c));
  for (const b of document.querySelectorAll("#all button[data-c]")) b.setAttribute("aria-current", b.dataset.c === i);
}
function renderAll() {
  const doc = view.state.doc, rows = [], text = doc.toString();
  const button = (pos, cls, body, c) => ({ pos, html: `<button ${c != null ? `data-c="${c}" ` : ""}data-pos="${pos}" class="${cls}"><span class="ln">${cls === "head" ? "" : doc.lineAt(pos).number}</span><span>${body}</span></button>` });
  for (const m of text.matchAll(/^\*\*\* (\d+\. .+)$/gm)) rows.push(button(m.index, "head", esc(m[1])));
  let count = 0;
  results.forEach((c, i) => {
    for (const e of c.view.errors) { rows.push(button(Math.min(e.start, doc.length), e.kind === "error" ? "bad" : "warn", esc(e.text), i)); count++; }
    const g = !c.view.errors.length && ghost(c.item, c.view);
    if (g) { rows.push(button(Math.min(c.start, doc.length), "", `${esc(clip(text.slice(c.start, c.stop).replace(/\s*(\*\*\*|---).*$/gm, "").replace(/\s\.\s*$/, ""), 160))}\n<em>${esc(g[0])}</em>`, i)); count++; }
  });
  rows.sort((a, b) => a.pos - b.pos);
  $("#all").innerHTML = `<h2>All output<span>${count}</span></h2>` + (rows.map((r) => r.html).join("") || `<p class="meta">Add a reduce command to see a result.</p>`);
  renderHere();
}

/* ---------- controls ---------- */
const COMMANDS = /^\s*(red|reduce|rew|rewrite|search|srew|srewrite|match|parse) /m;
const firstCommand = () => { const t = view.state.doc.toString(), m = COMMANDS.exec(t); return m ? m.index + /^\s*/.exec(m[0])[0].length : 0; };
function openFile(n) {
  file = n; store.set("file", n);
  history.replaceState(null, "", "#" + encodeURIComponent(n));
  results = []; stopped = null; hereKey = "";
  view.setState(makeState(textOf(n)));
  view.dispatch({ selection: { anchor: firstCommand() } });
  view.scrollDOM.scrollTop = 0;
  status("Running…"); fillPicker(); renderAll(); run();
}
$("#file").onchange = (e) => openFile(e.target.value);
$("#next").onclick = (e) => openFile(e.currentTarget.dataset.file);
addEventListener("hashchange", () => { const n = decodeURIComponent(location.hash.slice(1)); if (n !== file && known(n)) openFile(n); });
$("#new").onclick = () => {
  let i = 1; while (scratch().includes("untitled-" + i)) i++;
  const n = "untitled-" + i;
  store.set("scratch", [...scratch(), n].join("\n"));
  if (!scratch().includes(n)) { status("This browser blocks saving, so new documents are off"); return; }
  store.set("doc:" + n, "fmod HELLO is\n  sort Greeting .\n  ops hello world : -> Greeting [ctor] .\n  op reply : Greeting -> Greeting .\n  eq reply(hello) = world .\nendfm\n\nreduce reply(hello) .\n");
  openFile(n); view.focus();
};
$("#reset").onclick = () => { // undoable, like any other edit
  view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: library.get(file) } }); view.focus();
};
$("#copy").onclick = async (e) => {
  const b = e.currentTarget;
  try { await navigator.clipboard.writeText(view.state.doc.toString()); b.textContent = "Copied"; } catch { b.textContent = "Copy blocked"; }
  setTimeout(() => (b.textContent = "Copy"), 1400);
};
$("#stop").onclick = () => halt("Stopped.");
$("#all").onclick = (e) => {
  const b = e.target.closest("button"); if (!b) return;
  const pos = Math.min(+b.dataset.pos, view.state.doc.length);
  view.dispatch({ selection: { anchor: pos }, effects: EditorView.scrollIntoView(pos, { y: b.classList.contains("head") ? "start" : "center" }) });
  view.focus(); $("#info").scrollTop = 0;
};
const pick = (e) => {
  const g = e.target.closest(".node"); if (!g || !seen) return;
  if (e.type === "keydown") { if (e.key !== "Enter" && e.key !== " ") return; e.preventDefault(); }
  const n = seen.item.graph.nodes.find((n) => n.i === +g.dataset.state);
  for (const x of document.querySelectorAll(".node.on")) x.classList.remove("on");
  g.classList.add("on");
  $("#here .pick").innerHTML = `<b>State ${n.i}</b> <code>${esc(n.t)}</code>` + (n.a.length ? `<br>${n.a.map(([j, l]) => `${esc(l || "a rule")} → ${j}`).join(", ")}` : "<br>Nothing can happen here.");
};
$("#here").addEventListener("click", pick);
$("#here").addEventListener("keydown", pick);
{
  const g = $("#grip"), m = $("main"), set = (p) => { p = Math.max(25, Math.min(75, p)); m.style.setProperty("--w", p + "%"); store.set("w", p); };
  if (+store.get("w")) set(+store.get("w"));
  g.onpointerdown = (e) => { g.setPointerCapture(e.pointerId); g.onpointermove = (v) => set((v.clientX / innerWidth) * 100); };
  g.onpointerup = g.onpointercancel = () => (g.onpointermove = null);
  g.onkeydown = (e) => { const d = { ArrowLeft: -3, ArrowRight: 3 }[e.key]; if (d) set((+store.get("w") || 56) + d); };
}

/* ---------- start ---------- */
async function bytes(url, label) {
  const r = await fetch(url); if (!r.ok) throw new Error(url + " " + r.status);
  const parts = []; let n = 0;
  for (const rd = r.body.getReader(); ;) { const { done, value } = await rd.read(); if (done) break; parts.push(value); n += value.length; status(`${label} ${(n / 1e6).toFixed(1)} MB`); }
  return new Uint8Array(await new Blob(parts).arrayBuffer());
}
(async () => {
  try {
    const data = await (await fetch("library.json")).json();
    lib = data.lib; groups = data.groups;
    for (const g of groups) for (const f of g.files) { library.set(f.name, f.text); title.set(f.name, f.title); }
    const wanted = decodeURIComponent(location.hash.slice(1)), last = store.get("file");
    openFile(known(wanted) ? wanted : last && known(last) ? last : "tour");
    status("Loading Maude…");
    wasm = await bytes("engine/maude.wasm", "Loading Maude…");
    status("Starting…"); boot(); run();
  } catch (e) { console.error(e); status("Could not load the interpreter. Reload to try again."); }
})();
}

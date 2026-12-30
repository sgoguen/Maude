/* Turns what the interpreter reports for one command into HTML.
   Uses no state of the page, so that it can also be tested in Node. */
"use strict";
const Output = (() => {
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
const clip = (s, n = 70) => { s = s.replace(/\s+/g, " "); return s.length > n ? s.slice(0, n - 1) + "…" : s; };
const plural = (n, w) => `${n.toLocaleString("en")} ${w}${n === 1 ? "" : "s"}`;
const COMMAND = /^(reduce|rewrite|frewrite|search|srewrite|dsrewrite|match|xmatch)\b/;

/* ---------- reading Maude's text ---------- */
const bindings = (lines) => {
  const out = [];
  for (const l of lines) {
    const m = /^(\S+) --> (.*)$/.exec(l);
    if (m) out.push([m[1], m[2]]);
    else if (out.length && l && !/^(states|rewrites): /.test(l)) out[out.length - 1][1] += "\n" + l; // a term on several lines
  }
  return out;
};
function parse(item) {
  const plain = item.out.filter(([err]) => !err).map(([, t]) => t).join("");
  const errors = item.out.filter(([err]) => err).map(([, t]) => {
    const kind = /^Advisory/.test(t) ? "warning" : "error";
    let text = t.trim().replace(/^(Warning|Advisory): /, ""), line = item.line;
    const m = /^(?:document, )?line (\d+): /.exec(text);
    if (m) { line = +m[1]; text = text.slice(m[0].length); }
    return { kind, line, text: text[0].toUpperCase() + text.slice(1) };
  });
  const v = { key: item.key, errors, results: [], end: "", echo: "", raw: "", rewrites: null, states: null };
  let text = plain;
  if (COMMAND.test(text)) { const i = text.indexOf("\n"); v.echo = text.slice(0, i); text = text.slice(i + 1); }
  const last = [...text.matchAll(/^(?:states: (\d+) {2})?rewrites: (\d+)/gm)].pop();
  if (last) { v.rewrites = +last[2]; if (last[1]) v.states = +last[1]; }
  for (const part of text.split(/\n(?=(?:Solution|Matcher) \d+|No (?:more )?solution|No match)/)) {
    const lines = part.replace(/^\n+|\n+$/g, "").split("\n"), head = lines[0];
    const m = /^(Solution|Matcher) (\d+)(?: \(state (\d+)\))?$/.exec(head);
    if (/^No (more )?(solutions?|match)\.$/.test(head)) { v.end = head; continue; }
    const at = lines.findIndex((l) => /^result (.+?): /.test(l) || /^result \(sort not calculated\): /.test(l));
    if (!m && at < 0) { const rest = lines.filter((l) => l && !/^rewrites: /.test(l)).join("\n"); if (rest) v.raw += rest + "\n"; continue; }
    const r = { n: m ? +m[2] : 0, state: m && m[3] != null ? +m[3] : null, bind: [], portion: "" };
    if (at >= 0) { const [, sort, term] = /^result (.+?): ([^]*)$/.exec(lines.slice(at).join("\n")); r.sort = sort; r.term = term; }
    else {
      const p = lines.find((l) => l.startsWith("Matched portion = "));
      if (p) r.portion = p.slice(18);
      r.bind = bindings(lines.slice(1).filter((l) => l !== p && l !== "empty substitution"));
    }
    v.results.push(r);
  }
  return v;
}

/* A counterexample of the model checker: two lists of {state, rule}. */
function story(term) {
  const top = /^counterexample\(([^]*)\)$/.exec(term);
  if (!top) return null;
  const split = (s) => { // at the commas outside all brackets
    const out = []; let depth = 0, from = 0, quote = false;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (c === '"' && s[i - 1] !== "\\") quote = !quote;
      if (quote) continue;
      if ("([{".includes(c)) depth++; else if (")]}".includes(c)) depth--;
      else if (c === "," && !depth) { out.push(s.slice(from, i).trim()); from = i + 1; }
    }
    return [...out, s.slice(from).trim()];
  };
  const steps = (s) => {
    const out = []; let depth = 0, from = 0;
    for (let i = 0; i < s.length; i++) {
      if ("([{".includes(s[i])) { if (!depth++) from = i; }
      else if (")]}".includes(s[i]) && !--depth) { const p = split(s.slice(from + 1, i)); const rule = p.pop(); out.push([p.join(", "), rule.replace(/^'/, "")]); }
    }
    return out;
  };
  const parts = split(top[1]);
  return parts.length === 2 ? { way: steps(parts[0]), loop: steps(parts[1]) } : null;
}

/* ---------- one line for the editor ---------- */
function ghost(item, v) {
  const e = v.errors.find((e) => e.kind === "error") || v.errors[0];
  if (e) return [clip(e.text.replace(/\n/g, "; ")), e.kind === "error" ? "err" : "wrn"];
  const r = v.results[0];
  if (r && !r.n) return ["⟶ " + (story(r.term) ? "no, there is a counterexample" : clip(r.term, 48)), ""];
  if (/^(search|match|xmatch|srew|dsrew)/.test(v.echo) || v.results.length) {
    if (!v.results.length) return ["⟶ " + (v.end || "nothing").replace(/^N/, "n").replace(/\.$/, ""), ""];
    if (v.results.length === 1) {
      const path = item.graph && item.graph.paths[0];
      const text = r.term != null ? clip(r.term, 48) : r.bind.length ? clip(r.bind.map(([x, t]) => `${x.replace(/:.*/, "")} = ${t}`).join(", "), 48) : v.key.includes("match") ? "it matches" : "found";
      return ["⟶ " + text + (path && path.length > 1 ? `, ${plural(path.length - 1, "step")} away` : ""), ""];
    }
    return ["⟶ " + plural(v.results.length, v.key.includes("match") ? "match" : "solution").replace(/matchs$/, "matches"), ""];
  }
  if (v.raw) return ["⟶ " + clip(v.raw.trim(), 48), ""];
  return null;
}

/* ---------- pieces ---------- */
const ladder = (states, loop) => `<ol class="path">${states.map(([rule, t], i) =>
  `<li${loop != null && i >= loop ? ' class="loop"' : ""}>${i ? `<span class="rule">${esc(rule || "a rule without a name")}</span>` : ""}<span class="st">${esc(t)}</span></li>`).join("")}</ol>`;
const binds = (bs) => bs.length ? `<dl class="bind">${bs.map(([x, t]) => `<dt>${esc(x)}</dt><dd>${esc(t)}</dd>`).join("")}</dl>` : "";
const pathOf = (graph, path) => { const by = new Map(graph.nodes.map((n) => [n.i, n])); return path.map((i) => [by.get(i).l, by.get(i).t]); };

function steps(item) {
  const total = item.rules + item.others;
  if (!item.steps.length) return "";
  const list = item.steps.slice(0, 100), more = total - list.length;
  return `<h3>How it got there</h3><ol class="steps">${list.map((s) => `<li><div>${esc(s.f)} <b>${s.k === "mb" ? "is a" : s.k === "rl" ? "⇒" : "⟶"}</b> ${esc(s.t)}
    <span class="eq">${s.q ? esc(s.q) : "built in"}</span>${s.s.length ? `<span class="sb">${s.s.map((x) => esc(x.replace(" --> ", " = "))).join("<br>")}</span>` : ""}</div></li>`).join("")}</ol>
    ${more > 0 ? `<p class="meta">${plural(more, "more rewrite")} not shown.</p>` : ""}`;
}

/* The state graph, in layers by distance from the start. */
function drawGraph(g) {
  if (g.size > 40 || g.size < 2 || g.nodes.length < g.size) return "";
  const depth = [], layers = [];
  for (const n of g.nodes) { depth[n.i] = n.i ? depth[n.p] + 1 : 0; (layers[depth[n.i]] ||= []).push(n.i); }
  const pos = [], W = 52, H = 58, wide = Math.max(...layers.map((l) => l.length));
  layers.forEach((l, d) => {
    if (d) l.sort((a, b) => pos[g.nodes[a].p][0] - pos[g.nodes[b].p][0] || a - b);
    l.forEach((i, k) => (pos[i] = [(k - (l.length - 1) / 2) * W * Math.min(1.6, wide / l.length) + (wide * W) / 2, d * H + 20]));
  });
  const goal = new Set(g.found), way = new Set(), R = 13;
  if (g.paths[0]) g.paths[0].forEach((i, k, p) => k && way.add(p[k - 1] + ">" + i));
  const lines = [], width = wide * W + 40;
  for (const n of g.nodes) for (const [j, label] of n.a) {
    const [x1, y1] = pos[n.i], [x2, y2] = pos[j], hot = way.has(n.i + ">" + j) ? " hot" : "";
    const tip = `<title>${esc(`${n.i} to ${j}${label ? ": " + label : ""}`)}</title>`;
    if (j === n.i) { lines.push(`<path class="arc" d="M${x1 + 9} ${y1 - 9}c14 -12 14 28 1 19" marker-end="url(#tip)">${tip}</path>`); continue; }
    const dx = x2 - x1, dy = y2 - y1, len = Math.hypot(dx, dy), ux = dx / len, uy = dy / len;
    const down = depth[j] === depth[n.i] + 1, bend = down ? 0 : Math.min(34, 12 + len / 7);
    const mx = (x1 + x2) / 2 - uy * bend, my = (y1 + y2) / 2 + ux * bend;
    const a = Math.atan2(my - y1, mx - x1), b = Math.atan2(my - y2, mx - x2);
    lines.push(`<path class="arc${hot}" d="M${(x1 + R * Math.cos(a)).toFixed(1)} ${(y1 + R * Math.sin(a)).toFixed(1)}Q${mx.toFixed(1)} ${my.toFixed(1)} ${(x2 + (R + 4) * Math.cos(b)).toFixed(1)} ${(y2 + (R + 4) * Math.sin(b)).toFixed(1)}" marker-end="url(#${hot ? "tiphot" : "tip"})">${tip}</path>`);
  }
  const dots = g.nodes.map((n) => `<g class="node${goal.has(n.i) ? " goal" : ""}${n.a.length ? "" : " stuck"}" data-state="${n.i}" tabindex="0" role="button" aria-label="state ${n.i}"><title>${esc(n.t)}</title><circle cx="${pos[n.i][0].toFixed(1)}" cy="${pos[n.i][1]}" r="${R}"/><text x="${pos[n.i][0].toFixed(1)}" y="${pos[n.i][1] + 4.5}">${n.i}</text></g>`);
  const tip = (id) => `<marker id="${id}" viewBox="0 0 8 8" refX="6" refY="4" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 0L8 4L0 8z"/></marker>`;
  return `<h3>All ${g.size} states</h3><div class="graph"><svg viewBox="-20 0 ${width} ${layers.length * H - 14}" style="width:${width}px" role="group" aria-label="Graph of ${g.size} states"><defs>${tip("tip")}${tip("tiphot")}</defs>${lines.join("")}${dots.join("")}</svg></div>
    <p class="pick meta" aria-live="polite">Click a state to see it. ${goal.size ? "Filled states are solutions. " : ""}${g.nodes.some((n) => !n.a.length) ? "A dashed ring means that nothing can happen there." : ""}</p>`;
}

/* ---------- the panel ---------- */
const big = (t) => `<p class="big${t.length > 160 || t.includes("\n") ? " long" : ""}">${esc(t)}</p>`;
const meta = (v, extra = "") => `<p class="meta">${[extra, v.states != null ? plural(v.states, "state") : "", v.rewrites != null ? plural(v.rewrites, "rewrite") : ""].filter(Boolean).join(", ")}</p>`;

function moduleView(m) {
  const row = (k, xs) => (xs.length ? `<dt>${k}</dt><dd>${xs.map((x) => `<div>${x}</div>`).join("")}</dd>` : "");
  const op = (o) => `${esc(o.n)} : ${o.d.length ? esc(o.d.join(" ")) + " " : ""}→ ${esc(o.r)}${o.a ? ` <i>${esc(o.a)}</i>` : ""}`;
  const kind = { fmod: "functional module", mod: "system module", smod: "strategy module", fth: "functional theory", th: "system theory", sth: "strategy theory" }[m.key] || m.key;
  const counts = [m.eqs && plural(m.eqs, "equation"), m.mbs && plural(m.mbs, "membership axiom"), m.rls && plural(m.rls, "rule")].filter(Boolean).join(", ");
  return `<p class="big">${esc(m.name)}</p><p class="meta">${kind}${counts ? " with " + counts : ""}</p><dl>${row("parameters", m.params.map(esc))}${row("imports", m.imports.map(esc))}
    ${row("sorts", m.sorts.length ? [esc(m.sorts.join("  "))] : [])}${row("subsorts", m.subsorts.map(esc))}
    ${row("data", m.ops.filter((o) => o.c).map(op))}${row("operators", m.ops.filter((o) => !o.c).map(op))}${row("strategies", m.strats.map(esc))}</dl>`;
}

function render(item, v) {
  let h = v.errors.map((e) => `<p class="msg ${e.kind === "error" ? "bad" : "warn"}">${esc(e.text)}</p>`).join("");
  if (item.module) h += moduleView(item.module);
  if (v.echo) h += `<p class="in">${esc(v.echo.replace(/ \.$/, ""))}</p>`;
  if (v.raw) h += `<p class="msg">${esc(v.raw.trimEnd())}</p>`;
  const r = v.results[0], g = item.graph;
  if (r && !r.n) { // reduce and rewrite
    const s = story(r.term);
    if (s) {
      const all = [...s.way, ...s.loop], end = all.map(([t], i) => [i ? all[i - 1][1] : "", t]);
      h += `<p class="big">No. This story breaks the formula:</p>${meta(v)}${ladder(end, s.way.length)}
        <p class="meta">${s.loop.length > 1 || all.at(-1)[1] !== "deadlock" ? `The marked part repeats for ever${all.at(-1)[1] ? `, by <b>${esc(all.at(-1)[1])}</b>` : ""}.` : "Nothing more can happen there."}</p>`;
    } else {
      h += big(r.term) + meta(v, /^\(/.test(r.sort) ? "" : `sort ${esc(r.sort)}`);
      if (item.states && item.states.length > 1) h += `<h3>${item.states.length > 25 ? "The states on the way" : "Step by step"}</h3>` + ladder(item.states);
      h += steps(item);
    }
  } else if (v.results.length || v.end) {
    if (!v.results.length) h += `<p class="big">${esc(v.end)}</p>` + meta(v, g ? "all looked at" : "");
    else {
      const what = v.key.includes("match") ? "Match" : "Solution";
      h += meta(v, plural(v.results.length, what.toLowerCase()).replace(/matchs/, "matches") + (v.end ? ", and no more" : ""));
      h += v.results.slice(0, 50).map((r, i) => {
        const path = g && g.paths[i], way = path && path.length > 1 ? ladder(pathOf(g, path)) : "";
        return `<div class="sol"><h3>${what} ${r.n}${r.state != null ? `<span>state ${r.state}</span>` : ""}</h3>${r.portion ? `<p class="meta">in the part ${esc(r.portion)}</p>` : ""}${r.term != null ? `<p class="big long">${esc(r.term)}</p><p class="meta">sort ${esc(r.sort)}</p>` : binds(r.bind) || (way ? "" : `<p class="meta">It fits, with nothing to fill in.</p>`)}
          ${way ? `<details${i === 0 ? " open" : ""}><summary>The way there, ${plural(path.length - 1, "step")}</summary>${way}</details>` : ""}</div>`;
      }).join("");
      if (v.results.length > 50) h += `<p class="meta">${v.results.length - 50} more not shown.</p>`;
    }
    if (g) h += drawGraph(g);
  }
  return h || `<p class="meta">${esc(item.key)}: done, nothing to show.</p>`;
}
return { parse, story, ghost, render, esc, clip, plural };
})();
if (typeof module !== "undefined") module.exports = Output;

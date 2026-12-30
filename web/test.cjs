#!/usr/bin/env node
/* Runs every lesson through the built interpreter in Node, and compares the
   answers with those of the C++ version of Maude, stored in tests/expected.

     node test.cjs                  after build.sh
     node test.cjs --record MAUDE   store the answers of the binary MAUDE anew

   Counts of rewrites, and the order of bindings, are not compared. */
const fs = require("fs"), path = require("path"), { execFileSync } = require("child_process");
const here = (...p) => path.join(__dirname, ...p), expected = (n) => here("tests/expected", n + ".txt");
const Output = require("./site/output.js");
const library = JSON.parse(fs.readFileSync(here("dist/library.json"), "utf8"));
const files = library.groups.flatMap((g) => g.files);

// one line for each answer
function answers(text) {
  const out = [];
  for (const block of text.split(/\n\n|={42}\n|\n(?=result )/)) {
    const keep = block.split("\n").filter((l) => !/^(states: |rewrites: |Decision time|Bye|(reduce|rewrite|frewrite|search|srewrite|dsrewrite|x?match) .*\.$)/.test(l.trim()) && l.trim());
    if (keep.length) out.push([keep[0], ...keep.slice(1).sort()].map((l) => l.trim().replace(/^result \(sort not calculated\): /, "result ?: ")).join(" ; "));
  }
  return out;
}
const same = (a, b) => a === b || (a.startsWith("result ?: ") && a.slice(10) === b.replace(/^result .*?: /, ""));

if (process.argv[2] === "--record") {
  const maude = path.resolve(process.argv[3]);
  for (const f of files) {
    // the text of "parse" and "show" can't be told from the answer before it
    const source = fs.readFileSync(here("examples", f.name + ".maude"), "utf8").replace(/^(parse|show) .*$/gm, "");
    const text = execFileSync(maude, ["-no-banner", "-no-advise", "-no-wrap"],
      { input: source, timeout: 60000, encoding: "utf8", env: { ...process.env, MAUDE_LIB: path.dirname(maude) }, stdio: ["pipe", "pipe", "inherit"] });
    fs.writeFileSync(expected(f.name), answers(text).join("\n") + "\n");
  }
  process.exit(0);
}

process.on("unhandledRejection", (e) => { console.error(String(e?.stack || e)); process.exit(1); });

(async () => {
  const M = await require("./dist/engine/maude.js")({ wasmBinary: fs.readFileSync(here("dist/engine/maude.wasm")) });
  const call = (fn, ret, ...a) => M.ccall(fn, ret, a.map(() => "string"), a);
  call("w_load", "number");
  for (const [n, t] of Object.entries(library.lib)) call("w_add", "number", n, t);
  if (!call("w_start", "number")) throw new Error("no start: " + call("w_step", "string"));
  let failed = 0;
  for (const f of files) {
    const t0 = Date.now(), problems = [], items = [];
    call("w_source", "number", f.text);
    for (let s; (s = call("w_step", "string")); ) items.push(JSON.parse(s));
    // cut the document short, put the rest back: the answers must be the same
    const lines = f.text.split("\n"), rest = () => { const a = []; for (let s; (s = call("w_step", "string")); ) a.push(s); return a; };
    call("w_source", "number", f.text); const fresh = rest().join("\n");
    for (const part of [0.3, 0.6, 0.9]) {
      call("w_source", "number", lines.slice(0, Math.floor(lines.length * part)).join("\n")); rest();
      call("w_source", "number", f.text);
      if (rest().join("\n") !== fresh) problems.push(`other answers after an edit at ${part * 100}%`);
    }
    let text = "";
    for (const item of items) {
      const v = Output.parse(item);
      for (const e of v.errors) problems.push(`line ${e.line}: ${e.text}`);
      const html = Output.render(item, v);
      if (/undefined|NaN|\[object/.test(html) && !JSON.stringify(item).includes("undefined")) problems.push(`line ${item.line}: bad HTML`);
      if (v.echo && !Output.ghost(item, v)) problems.push(`line ${item.line}: no result shown`);
      if (/^rew/.test(item.key) && !item.states) problems.push(`line ${item.line}: no list of states`);
      if (!/^(parse|show)$/.test(item.key)) text += "\n\n" + item.out.map(([, t]) => t).join("");
    }
    const got = answers(text), want = fs.readFileSync(expected(f.name), "utf8").trim().split("\n");
    for (let i = 0; i < Math.max(got.length, want.length); i++)
      if (!same(want[i] ?? "", got[i] ?? "")) { problems.push(`answer ${i + 1}: expected "${want[i]}", got "${got[i]}"`); break; }
    console.log(`${problems.length ? "FAIL" : "ok  "} ${f.name}: ${items.length} items, ${got.length} answers, ${Date.now() - t0} ms`);
    for (const p of problems) console.log("     " + p);
    failed += problems.length;
  }
  process.exit(failed ? 1 : 0);
})();

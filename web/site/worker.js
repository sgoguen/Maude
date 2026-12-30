// Runs the Lean interpreter off the main thread, one Maude command at a time.
importScripts("engine/maude.js");
let M = null, job = null;
const call = (fn, ret, ...args) => M.ccall(fn, ret, args.map(() => "string"), args);

onmessage = async ({ data }) => {
  try {
    if (data.type === "init") {
      M = await createMaude({ wasmBinary: data.wasm, print() {}, printErr() {} });
      let ok = call("w_load", "number");
      for (const [name, text] of Object.entries(data.lib)) ok &&= call("w_add", "number", name, text);
      if (!ok || !call("w_start", "number")) throw new Error("the interpreter did not start");
      postMessage({ type: "ready" });
    } else if (data.type === "run") {
      const idle = !job;
      job = { id: data.id, src: data.src, fresh: true };
      if (idle) pump();
    }
  } catch (e) { crash(e); }
};

function crash(e) {
  job = null;
  const deep = e instanceof RangeError || /stack|recursion|unreachable|memory access/i.test(String(e && e.message));
  postMessage({ type: "crash", text: deep ? "Ran out of stack: this command nests too deeply, or never ends." : String((e && e.message) || e) });
}

// Work in slices of about 25 ms so that a newer document can take over.
function pump() {
  if (!job) return;
  const j = job;
  try {
    if (j.fresh) { if (call("w_source", "number", j.src) < 0) throw new Error("the document could not be read"); j.fresh = false; }
    const t0 = performance.now();
    let end = false;
    do {
      const s = call("w_step", "string");
      if (!s) { end = true; break; }
      // at once, since the next command may never end
      postMessage({ type: "results", id: j.id, out: [JSON.parse(s)], end });
    } while (performance.now() - t0 < 25);
    if (end) postMessage({ type: "results", id: j.id, out: [], end });
    if (end && job === j) { job = null; return; }
  } catch (e) { crash(e); return; }
  setTimeout(pump, 0);
}

# Maude live editor

A browser editor for Maude with live output beside the code, and a course for
people who have never seen the language. It runs the Lean 4 version of Maude
in `../lean`, compiled to WebAssembly, so nothing is sent to a server.

    web/build.sh          # writes web/dist, a static site
    web/build.sh serve    # and serves it at http://localhost:8000
    node web/test.cjs     # runs every lesson and checks the answers

- Results appear next to each command as you type. The state after every
  command is kept, so only the commands from the edit onward run again.
- The panel shows how a result was reached: the equations used with their
  bindings, the states that `rewrite` went through, the way to each solution of
  a `search`, the graph of all states (up to 40), and counterexamples of the
  model checker as a story with a loop.
- A command that runs for ten seconds is stopped.
- `#name` in the address opens a lesson, for example `#09-search`.

## Lessons

They are ordinary Maude files in `examples/`: a tour, thirteen lessons on one
feature each, and eight larger programs. `index.json` gives their order and
titles. A comment of the form `*** 2. Title` is a heading.

`tests/expected` holds the answers of the C++ version, Maude 3.5.1. After
changing a lesson, record them again:

    node web/test.cjs --record /path/to/maude

The recording also shows the warnings of the C++ version. It is stricter: it
reports ambiguous statements, where the Lean version takes one reading.

## Building

It needs Lean, at the version in `lean/lean-toolchain`, Emscripten 4.0.9 or
near it, Node with npm, Python 3 and git. The first build compiles the parts of
Lean's core library and runtime that are used, which takes several minutes.
Intermediate files go to `web/.work`, or to `$MAUDE_WEB_WORK`.

| File | Contents |
|------|----------|
| `../lean/Maude/Web.lean` | entry points: load a document, run the next command, return JSON |
| `glue.c` | C functions that JavaScript calls |
| `lean-runtime.patch`, `uv_stub.h` | small changes that let Lean's runtime build without libuv and threads, and on 32 bits |
| `modules.py` | lists the core modules to compile |
| `library.py` | packs the lessons and the prelude into `library.json` |
| `site/` | the page, its script, the output panel and the worker that runs the interpreter |
| `editor/` | the CodeMirror 6 bundle |

`.github/workflows/web.yml` builds and tests every pull request, and publishes
`master` on GitHub Pages. For that, set Settings > Pages > Source to "GitHub
Actions" once.

## Limits

What the Lean version leaves out is listed in `../lean/README.md`: among other
things the metalevel, unification, narrowing and object-oriented modules.
Browsers give WebAssembly a small stack, so recursion that nests a few thousand
levels deep stops with a message. Only `model-checker` can be loaded.

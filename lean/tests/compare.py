#!/usr/bin/env python3
"""Compare the Lean version with the expected transcripts of the C++ version.

usage: compare.py [-v] [-j N] [NAME ...]

Each `tests/DIR/X.maude` is fed to the Lean binary on standard input, as the
original test scripts do.  Output is split into one block per command (the
line of `=` signs) and blocks are compared in order.  A block that differs
only in its counts of rewrites is reported as `counts`.  Blocks of commands
that the Lean version does not have are `missing`; output of `show` commands
is part of the block before it and is ignored in the comparison of results.
"""
import concurrent.futures, difflib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
MAUDE = os.path.join(ROOT, "lean", ".lake", "build", "bin", "maude")
BAR = "=" * 42
META = re.compile(r"META-|metaRed|unify|narrow|variant|SOCKET|\bFILE\b|smt|SMT|omod|PROCESS|LOOP-MODE|\bTIME\b|DIRECTORY")

# commands whose output is compared
KINDS = ("reduce", "rewrite", "frewrite", "search", "match", "xmatch", "srewrite", "dsrewrite")


def blocks(text):
    out = []
    for part in text.split(BAR + "\n")[1:]:
        lines = part.split("\n")
        # keep the lines that belong to the command's own answer
        keep = []
        warn = False
        for l in lines:
            if warn and l.startswith("    "):
                continue
            warn = False
            if re.match(r"(Warning|Advisory|Bye|f?mod |f?th |view |sort |op |endf?m|Maude>)", l):
                if re.match(r"(Warning|Advisory)", l):
                    warn = True
                    continue
                break
            keep.append(l)
        text = "\n".join(keep).rstrip()
        out.append(text)
    return out


def strip_counts(b):
    b = re.sub(r"(states: \d+  )?rewrites: \d+.*", "rewrites", b)
    return b


def kind(b):
    w = b.split(" ", 1)[0]
    return w


def run(path):
    base = path[:-6]
    with open(path, "rb") as f:
        src = f.read()
    env = dict(os.environ, MAUDE_LIB=os.path.join(ROOT, "src", "Main"))
    try:
        p = subprocess.run([MAUDE], input=src, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           cwd=os.path.dirname(path), env=env, timeout=TIMEOUT)
        got = p.stdout.decode("latin-1")
        note = "" if p.returncode == 0 else f"exit {p.returncode}"
    except subprocess.TimeoutExpired as e:
        got = (e.stdout or b"").decode("latin-1")
        note = "timeout"
    with open(base + ".expected", "rb") as f:
        exp = f.read().decode("latin-1")
    res = {"same": 0, "counts": 0, "differ": 0, "missing": 0}
    diffs = []
    eb = [b for b in blocks(exp) if kind(b) in KINDS]
    gb = [b for b in blocks(got) if kind(b) in KINDS]
    # line the two sequences up by the text of the command
    head = lambda b: strip_counts(b).split("\nrewrites")[0]
    sm = difflib.SequenceMatcher(None, [strip_counts(b) for b in eb], [strip_counts(b) for b in gb], autojunk=False)
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            for a, b in zip(eb[i1:i2], gb[j1:j2]):
                if a == b:
                    res["same"] += 1
                else:
                    res["counts"] += 1
                    diffs.append(("counts", a, b))
        else:
            js = list(range(j1, j2))
            for a in eb[i1:i2]:
                m = [j for j in js if head(gb[j]) == head(a)] or [j for j in js if kind(gb[j]) == kind(a)]
                if m:
                    js.remove(m[0])
                    res["differ"] += 1
                    diffs.append(("differ", a, gb[m[0]]))
                else:
                    res["missing"] += 1
                    diffs.append(("missing", a, ""))
    return os.path.relpath(base, os.path.join(ROOT, "tests")), res, diffs, note


args = sys.argv[1:]
verbose = "-v" in args
if verbose:
    args.remove("-v")
jobs = 4
if "-j" in args:
    i = args.index("-j")
    jobs = int(args[i + 1])
    del args[i:i + 2]
TIMEOUT = 40
allfiles = []
for d, _, fs in sorted(os.walk(os.path.join(ROOT, "tests"))):
    for f in sorted(fs):
        p = os.path.join(d, f)
        if f.endswith(".maude") and os.path.exists(p[:-6] + ".expected"):
            allfiles.append(p)
if args:
    files = [p for p in allfiles if any(a in os.path.relpath(p, os.path.join(ROOT, "tests")) for a in args)]
else:
    files = [p for p in allfiles if not META.search(open(p, encoding="latin-1").read())]
total = {"same": 0, "counts": 0, "differ": 0, "missing": 0}
with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
    for name, res, diffs, note in ex.map(run, files):
        if sum(res.values()) == 0 and not note:
            continue
        for k in res:
            total[k] += res[k]
        ok = res["same"] == sum(res.values())
        print(f"{'ok  ' if ok and not note else '    '}{name:45s} same {res['same']:3d}  counts {res['counts']:3d}  differ {res['differ']:3d}  missing {res['missing']:3d}  {note}")
        if verbose:
            for k, a, b in diffs:
                print(f"--- {k}\n< " + a.replace("\n", "\n< ") + ("\n> " + b.replace("\n", "\n> ") if b else ""))
print(f"commands: {sum(total.values())}  " + "  ".join(f"{k} {v}" for k, v in total.items()))

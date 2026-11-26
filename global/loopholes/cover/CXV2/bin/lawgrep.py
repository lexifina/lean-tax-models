#!/usr/bin/env python3
"""lawgrep.py CC REGEX [--ctx N] [--after N] [--skip K] [--max M] [--files RX]: search held law texts (and CXV/src) of a country."""
import os, re, sys, glob, argparse
ap = argparse.ArgumentParser()
ap.add_argument("cc"); ap.add_argument("rx")
ap.add_argument("--ctx", type=int, default=160); ap.add_argument("--max", type=int, default=8)
ap.add_argument("--after", type=int, default=0); ap.add_argument("--skip", type=int, default=0)
ap.add_argument("--files", default=""); ap.add_argument("-i", action="store_true")
a = ap.parse_args()
G = os.path.expanduser("global")
cc = a.cc.lower()
dirs = [os.path.expanduser(f"global/loopholes/cover/CXV2/src/{cc}")] + [d for d in glob.glob(f"{G}/*/{cc}/law") + glob.glob(f"{G}/*/*/{cc}/law") if "loopholes" not in d]
rx = re.compile(a.rx, re.I if a.i else 0)
n = 0; skip = a.skip
for d in dirs:
    for root, _, fs in os.walk(d):
        for f in sorted(fs):
            if not f.endswith((".txt", ".md", ".tsv")):
                continue
            if a.files and not re.search(a.files, f):
                continue
            p = os.path.join(root, f)
            try:
                t = re.sub(r"\s+", " ", open(p, encoding="utf-8", errors="replace").read())
            except Exception:
                continue
            for m in rx.finditer(t):
                if skip > 0:
                    skip -= 1; continue
                if a.after:
                    s, e = m.start(), min(len(t), m.start() + a.after)
                else:
                    s, e = max(0, m.start() - a.ctx), min(len(t), m.end() + a.ctx)
                print(f"## {os.path.relpath(p, G)} @{m.start()}: " + t[s:e])
                n += 1
                if n >= a.max:
                    sys.exit(0)
if n == 0:
    print("NO MATCH in", dirs)

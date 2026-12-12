#!/usr/bin/env python3
"""lawgrep.py <cc> [-n N] [-w W] <regex>...: search the held law texts of a country (world/*/<cc>/law,
global/*/<cc>/law, */<cc>/law; .txt, .md and html stripped) and print N snippets of W chars per regex."""
import glob, os, re, sys, html
a = sys.argv[1:]
cc = a.pop(0).lower()
N, W = 3, 500
while a and a[0] in ("-n", "-w"):
    if a[0] == "-n":
        N = int(a[1])
    else:
        W = int(a[1])
    a = a[2:]
H = os.path.expanduser("~/cmp20")
files = []
for pat in (f"{H}/world/*/{cc}/law/**/*", f"{H}/global/*/{cc}/law/**/*", f"{H}/*/{cc}/law/**/*"):
    files += [f for f in glob.glob(pat, recursive=True) if os.path.isfile(f)]
seen = set()
txts = []
for f in sorted(set(files)):
    if f.endswith((".pdf", ".tsv", ".json", ".gz", ".zip", ".png", ".jpg")):
        continue
    if f.endswith((".html", ".htm")) and os.path.exists(re.sub(r"\.html?$", ".txt", f)):
        continue
    try:
        t = open(f, errors="ignore").read()
    except Exception:
        continue
    if f.endswith((".html", ".htm")) or "<html" in t[:2000].lower():
        t = html.unescape(re.sub(r"<[^>]+>", " ", t))
    t = re.sub(r"\s+", " ", t)
    txts.append((f, t))
print("files:", len(txts), "|", " ".join(os.path.basename(f) for f, _ in txts)[:600])
for rx in a:
    k = 0
    for f, t in txts:
        for m in re.finditer(rx, t, flags=re.I):
            key = (f, m.start() // 300)
            if key in seen:
                continue
            seen.add(key)
            print(f">> [{os.path.basename(f)}] /{rx}/: ...{t[max(0, m.start() - W // 3):m.start() + W]}...")
            k += 1
            if k >= N:
                break
        if k >= N:
            break

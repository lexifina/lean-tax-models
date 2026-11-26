#!/usr/bin/env python3
"""append evidence: for each item {cc, region, exe, concept, provision, line, strip:[keys], note} run the model's current
exe on the line with the concept keys and without them (both --global) and append one line per item to
cover/CXX/evidence.jsonl (net, byOecd, total of the charges)."""
import json, os, sys, subprocess, copy

G = os.path.expanduser("global")
OUT = os.path.join(G, "loopholes/cover/CXX/evidence.jsonl")


def strip(o, keys):
    if isinstance(o, dict):
        return {k: strip(v, keys) for k, v in o.items() if k not in keys}
    if isinstance(o, list):
        return [strip(v, keys) for v in o]
    return o


def run(exe, line):
    p = subprocess.run([exe, "--global"], input=(json.dumps(line) + "\n").encode(), capture_output=True, timeout=300)
    try:
        j = json.loads(p.stdout.decode().splitlines()[0])
    except Exception:
        return {"raw": p.stdout.decode()[:300]}
    tot = sum(v for k, v in (j.get("byOecd") or {}).items())
    return {"net": j.get("net"), "taxTotal": tot, "byOecd": j.get("byOecd"), "error": j.get("error")}


items = [json.loads(s) for s in open(sys.argv[1]) if s.strip()]
with open(OUT, "a") as f:
    for it in items:
        exe = os.path.join(G, it["region"], "lean/.lake/build/bin", it["exe"])
        line = it["line"]
        base = strip(copy.deepcopy(line), set(it["strip"]))
        a, b = run(exe, base), run(exe, line)
        rec = {"concept": it["concept"], "country": it["cc"].upper(), "provision": it["provision"], "year": line.get("year"),
               "line_with": line, "without": a, "with": b, "changes": a != b, "note": it.get("note", "")}
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        print(it["cc"], it["concept"], line.get("year"), "without", a.get("taxTotal"), "with", b.get("taxTotal"), "changes" if a != b else "SAME")

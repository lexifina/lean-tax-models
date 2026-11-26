#!/usr/bin/env python3
"""CX2 registry lines (append only, under flock cover/registry/.lock). usage: reg2.py <lines.json>
Each entry: a new concept line (checked not to exist) or an "extends" line. Skips a line already appended by CX2."""
import json, os, sys, fcntl
R = os.path.expanduser("global/loopholes/cover/registry")
new = json.load(open(sys.argv[1]))
lk = open(f"{R}/.lock", "w")
fcntl.flock(lk, fcntl.LOCK_EX)
have = [json.loads(l) for l in open(f"{R}/inputs.jsonl") if l.strip()]
keys = {h["key"] for h in have if not h.get("extends")}
mine = {json.dumps(h, sort_keys=True) for h in have if h.get("by") == "CX2"}
out = []
for e in new:
    e = {**e, "since": "concept-1", "by": "CX2", "concept": True}
    if not e.get("extends") and e["key"] in keys:
        sys.exit(f"key exists: {e['key']} (use an extends line)")
    if e.get("extends") and e["key"] not in keys:
        sys.exit(f"extends a missing key: {e['key']}")
    if json.dumps(e, sort_keys=True) in mine:
        continue
    out.append(json.dumps(e, ensure_ascii=False))
with open(f"{R}/inputs.jsonl", "a") as f:
    for l in out:
        f.write(l + "\n")
print(f"appended {len(out)} lines")

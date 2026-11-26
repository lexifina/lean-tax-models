#!/usr/bin/env python3
"""addp.py CC RULES.json | --restore CC: merge CX3 rules for CC into cover/CXE/params.json (under flock
params.json.lock). RULES.json: {"rules": {...2025 rules...}, "y2026": {...} (optional)}. Existing rules of CC are kept;
a rule already present is not overwritten (exit 2). The previous entry is saved in CX3/backup/params/<CC>.prev.json."""
import json, os, sys, fcntl, time
COVER = os.path.expanduser("global/loopholes/cover")
P = f"{COVER}/CXE/params.json"
BK = f"{COVER}/CX3/backup/params"
os.makedirs(BK, exist_ok=True)
lk = open(P + ".lock", "a"); fcntl.flock(lk, fcntl.LOCK_EX)
d = json.load(open(P))
if sys.argv[1] == "--restore":
    cc = sys.argv[2]
    prev = json.load(open(f"{BK}/{cc}.prev.json"))
    if prev is None: d.pop(cc, None)
    else: d[cc] = prev
    print(f"{cc}: params restored")
else:
    cc, f = sys.argv[1], sys.argv[2]
    new = json.load(open(f))
    cur = d.get(cc)
    json.dump(cur, open(f"{BK}/{cc}.prev.json", "w"), ensure_ascii=False)
    json.dump(cur, open(f"{BK}/{cc}.{int(time.time())}.json", "w"), ensure_ascii=False)
    e = dict(cur or {})
    clash = [r for r in new["rules"] if r in e]
    if clash:
        print(f"{cc}: rules already present: {clash}"); sys.exit(2)
    e.update(new["rules"])
    if new.get("y2026"):
        y = dict(e.get("y2026") or {})
        for r, v in new["y2026"].items():
            y[r] = v
        e["y2026"] = y
    d[cc] = e
    print(f"{cc}: params now has {sorted(k for k in e if k != 'y2026')} y2026 {sorted((e.get('y2026') or {}))}")
tmp = P + ".cx3tmp"
json.dump(d, open(tmp, "w"), ensure_ascii=False, indent=None)
os.replace(tmp, P)

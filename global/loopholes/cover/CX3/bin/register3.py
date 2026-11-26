#!/usr/bin/env python3
"""register3.py [--dry]: append "extends" lines (by CX3) to cover/registry/inputs.jsonl for the concept keys read by the
rules CX3 wired (CX3/rules/<CC>.json, wired = CX3/compat/<CC>.txt byte-identical). Keys already listed for a country
by any agent are skipped. Statute text per country from the rule (CXE/bin/register.py reads())."""
import json, os, sys, fcntl, glob
COVER = os.path.expanduser("global/loopholes/cover")
sys.path.insert(0, f"{COVER}/CXE/bin")
import register as R  # noqa: E402  (CXE's key list and reads())
REG = f"{COVER}/registry/inputs.jsonl"
dry = "--dry" in sys.argv
wired = {}
for f in sorted(glob.glob(f"{COVER}/CX3/rules/*.json")):
    cc = os.path.basename(f)[:-5]
    c = f"{COVER}/CX3/compat/{cc}.txt"
    if not (os.path.exists(c) and "RESULT: byte-identical" in open(c).read()):
        continue
    rules = json.load(open(f))["rules"]
    R.PARAMS[cc] = rules                      # only CX3's rules for this country
    wired[cc] = R.reads(cc)
lk = open(f"{COVER}/registry/.lock", "a"); fcntl.flock(lk, fcntl.LOCK_EX)
have = {}
for l in open(REG):
    try: r = json.loads(l)
    except Exception: continue
    if r.get("key") in R.CONCEPTS:
        have.setdefault(r["key"], set()).update(r.get("read_by", []))
lines = []
for k in R.CONCEPTS:
    new = {cc: st[k] for cc, st in wired.items() if k in st and cc not in have.get(k, set())}
    if new:
        lines.append({"key": k, "extends": True, "record": R.CONCEPTS[k]["record"], "read_by": sorted(new), "since": "concept-1",
                      "by": "CX3", "concept": True, "statute": dict(sorted(new.items()))})
if dry:
    for l in lines: print(json.dumps(l, ensure_ascii=False)[:400])
else:
    with open(REG, "a") as f:
        for l in lines: f.write(json.dumps(l, ensure_ascii=False) + "\n")
fcntl.flock(lk, fcntl.LOCK_UN)
print(f"{len(lines)} lines {'(dry)' if dry else 'appended'}; countries {' '.join(sorted(wired))}")

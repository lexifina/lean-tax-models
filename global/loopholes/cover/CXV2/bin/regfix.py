#!/usr/bin/env python3
"""CXV2: append a registry line where a corrected spec cites a different statute for a concept key (append only, under
flock registry/.lock). Usage: python3 bin/regfix.py CC [CC ...]"""
import os, sys, json, fcntl
COVER = os.path.expanduser("global/loopholes/cover")
sys.path.insert(0, os.path.join(COVER, "CXH", "bin"))
from reg import keys_of
REG = os.path.join(COVER, "registry/inputs.jsonl")
defs = json.load(open(os.path.join(COVER, "CXH", "bin", "concepts.json")))
with open(os.path.join(COVER, "registry/.lock"), "w") as lk:
    fcntl.flock(lk, fcntl.LOCK_EX)
    rows = [json.loads(l) for l in open(REG) if l.strip()]
    out = []
    for cc in sys.argv[1:]:
        ks = keys_of(open(os.path.join(COVER, "CXH", "specs", cc + ".lean")).read())
        for k, st in ks.items():
            if k not in defs:
                continue
            last = None
            for r in rows:
                if r.get("key") == k and isinstance(r.get("statute"), dict) and cc in r["statute"]:
                    last = r["statute"][cc]
            if last is not None and last != st:
                out.append({"key": k, "extends": True, "concept": True, "read_by": [cc], "since": "concept-1", "by": "CXV2",
                            "statute": {cc: st}, "note": "statute corrected after a check against the law text"})
    with open(REG, "a") as f:
        for l in out:
            f.write(json.dumps(l, ensure_ascii=False) + "\n")
print(len(out), "lines:", " ".join(f"{l['key']}/{list(l['statute'])[0]}" for l in out))

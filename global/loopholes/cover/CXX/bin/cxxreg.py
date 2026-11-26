#!/usr/bin/env python3
"""append CXX concept lines to the registry (run under flock cover/registry/.lock).
usage: cxxreg.py concept <json-file-of-concept-lines> | extend <key> <record> <CC,CC,...>
A concept line is appended once (key+record+concept by CXX); later countries are appended as "extends": true lines."""
import json, os, sys

REG = os.path.expanduser("global/loopholes/cover/registry/inputs.jsonl")
rows = [json.loads(s) for s in open(REG) if s.strip()]


def have(key, record):
    return any(r.get("key") == key and r.get("record") == record and r.get("concept") and r.get("by") == "CXX"
               and not r.get("extends") for r in rows)


def read_by(key, record):
    s = set()
    for r in rows:
        if r.get("key") == key and r.get("record") == record and r.get("by") == "CXX":
            s.update(r.get("read_by") or [])
    return s


out = []
if sys.argv[1] == "concept":
    for s in open(sys.argv[2]):
        if not s.strip():
            continue
        c = json.loads(s)
        if have(c["key"], c["record"]):
            print("already registered:", c["key"], c["record"])
            continue
        c.update({"since": "concept-1", "by": "CXX", "concept": True})
        out.append(c)
else:
    key, record, ccs = sys.argv[2], sys.argv[3], [x for x in sys.argv[4].split(",") if x]
    new = [c for c in ccs if c not in read_by(key, record)]
    if new:
        out.append({"key": key, "record": record, "extends": True, "read_by": new, "since": "concept-1", "by": "CXX",
                    "concept": True, "description": f"{key}: also read by {', '.join(new)}"})
with open(REG, "a") as f:
    for c in out:
        f.write(json.dumps(c, ensure_ascii=False) + "\n")
        print("appended:", c["key"], c["record"], c.get("read_by"))

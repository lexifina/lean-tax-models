#!/usr/bin/env python3
"""addfix.py <cc> <spec.json>: merge MF2 fixes into cover/MF2/work/cfg/<cc>.json (started from MF's cfg when there is
one). spec: {doc2, fixes: [...]}; fixes with the same id are replaced; every fix gets by=MF2."""
import json, os, sys
C = os.path.expanduser("global/loopholes/cover")
cc, sp = sys.argv[1], json.load(open(sys.argv[2]))
p2 = os.path.join(C, "MF2", "work", "cfg", f"{cc}.json"); p1 = os.path.join(C, "MF", "work", "cfg", f"{cc}.json")
cfg = json.load(open(p2)) if os.path.exists(p2) else (json.load(open(p1)) if os.path.exists(p1) else {"doc": "", "fixes": []})
ids = {f["id"] for f in sp["fixes"]}
cfg["fixes"] = [f for f in cfg["fixes"] if f.get("id") not in ids] + [dict(f, by="MF2") for f in sp["fixes"]]
d2 = cfg.get("doc2", "")
if sp.get("doc2") and sp["doc2"] not in d2:
    cfg["doc2"] = (d2 + "\n" + sp["doc2"]).strip()
if sp.get("_extra_lines"):
    cfg["_extra_lines"] = cfg.get("_extra_lines", []) + sp["_extra_lines"]
json.dump(cfg, open(p2, "w"), indent=1, ensure_ascii=False)
print(cc, "fixes", len(cfg["fixes"]), "MF2", sum(1 for f in cfg["fixes"] if f.get("by") == "MF2"))

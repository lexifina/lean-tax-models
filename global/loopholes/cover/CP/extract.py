#!/usr/bin/env python3
"""collect cover/2 scenario JSON from the witness files (scenario fields only) into CP/regress/scen.jsonl"""
import json, glob, os, collections
C = os.path.expanduser("global/loopholes/cover")
out, src, stats = [], [], collections.Counter()
def is_comp(s):
    return isinstance(s, dict) and (s.get("schema") != "global/2.0") and \
        any(k in s for k in ("entities", "flows", "household", "years"))
for f in sorted(glob.glob(f"{C}/*/express.jsonl")):
    ag = f.split("/")[-2]
    for n, l in enumerate(open(f)):
        try:
            j = json.loads(l)
        except Exception:
            stats["badline"] += 1
            continue
        for fld in ("scenario_plain", "scenario_loophole"):
            s = j.get(fld)
            if isinstance(s, str):
                try:
                    s = json.loads(s)
                except Exception:
                    stats["str"] += 1
                    continue
            ss = s if isinstance(s, list) else [s]
            for k, x in enumerate(ss):
                if is_comp(x):
                    y = dict(x)
                    y["id"] = f"r{len(out):04d}"
                    out.append(y)
                    src.append(f"{ag}:{n + 1}:{fld[9]}:{k}")
                    stats["comp:" + ag] += 1
                elif isinstance(x, dict):
                    stats["kernel:" + ag] += 1
                else:
                    stats["none"] += 1
for t in ("v1", "v2", "v3"):
    for n, l in enumerate(open(f"{C}/CH/tests/{t}.jsonl")):
        if l.strip():
            y = json.loads(l)
            y["id"] = f"t{t}_{n:02d}"
            out.append(y)
            src.append(f"CH/tests/{t}:{n + 1}")
            stats["test"] += 1
os.makedirs(f"{C}/CP/regress", exist_ok=True)
with open(f"{C}/CP/regress/scen.jsonl", "w") as fo:
    for y in out:
        fo.write(json.dumps(y, ensure_ascii=False) + "\n")
with open(f"{C}/CP/regress/src.txt", "w") as fo:
    fo.write("\n".join(f"{y['id']}\t{s}" for y, s in zip(out, src)) + "\n")
print(dict(stats), len(out))

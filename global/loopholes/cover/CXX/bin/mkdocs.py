#!/usr/bin/env python3
"""regenerate cover/CXX/CONCEPTS.md sections 2-3 from the registry (CXX concept lines and extends) and evidence.jsonl"""
import json, os, collections
C = os.path.expanduser("global/loopholes/cover")
X = os.path.join(C, "CXX")
rows = [json.loads(s) for s in open(os.path.join(C, "registry/inputs.jsonl")) if s.strip()]
con = collections.OrderedDict()
for r in rows:
    if r.get("by") == "CXX" and r.get("concept"):
        k = (r["key"], r["record"])
        if not r.get("extends"):
            con[k] = dict(r, read=set(r.get("read_by") or []))
        elif k in con:
            con[k]["read"] |= set(r.get("read_by") or [])
ev = collections.defaultdict(dict)
for s in open(os.path.join(X, "evidence.jsonl")):
    e = json.loads(s)
    for c in e["concept"].split("+"):
        ev[c].setdefault(e["country"], e["provision"])
doc = open(os.path.join(X, "CONCEPTS.md")).read()
head = doc.split("## 2. Survey")[0]
out = [head.rstrip(), "", "## 2. Survey (countries whose statute has the rule, with the provision wired)", ""]
total = 0
for (k, rec), r in con.items():
    out.append(f"### `{k}` ({rec}): {len(r['read'])} countries")
    out.append("")
    out.append(f"subsumes: `{json.dumps(r.get('subsumes') or {}, ensure_ascii=False)}`")
    out.append("")
    prov = ev.get(k, {})
    for cc in sorted(r["read"]):
        out.append(f"* {cc}: {prov.get(cc, '(see the registry description)')}")
    out.append("")
    total += len(r["read"])
out += ["## 3. Wiring", "", "| concept | record | countries (2025 model and 2026 key) |", "|---|---|---|"]
for (k, rec), r in con.items():
    out.append(f"| `{k}` | {rec} | {len(r['read'])}: {' '.join(sorted(r['read']))} |")
out += ["", f"Concept x country pairs: {total}. Compat evidence: `compat/<cc>.txt` (every cycle byte-identical on lines without the new keys, both years, `--global` and legacy). Evidence pairs: `evidence.jsonl`.", ""]
extra = os.path.join(X, "CONCEPTS_TAIL.md")
if os.path.exists(extra):
    out.append(open(extra).read())
open(os.path.join(X, "CONCEPTS.md"), "w").write("\n".join(out) + "\n")
print(len(con), total)

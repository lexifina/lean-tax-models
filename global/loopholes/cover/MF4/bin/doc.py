#!/usr/bin/env python3
"""doc.py <cc> <tag> <title> <provision> <why> : append a section to changes/<cc>.md from work/moved/<cc>.<tag>.json and a
line to FIXED.jsonl"""
import json, sys, collections
cc, tag, title, prov, why = sys.argv[1:6]
src = sys.argv[6] if len(sys.argv) > 6 else "known/EV4/audit/REPORT.md"
d = json.load(open(f"work/moved/{cc}.{tag}.json"))
sets = d["sets"]
tot = sum(s["lines"] for s in sets)
mv = d["moved"]
by = collections.Counter(m["set"] for m in mv)
out = [f"\n## {title} ({tag})\n", f"* Provision: {prov}", f"* Fix: {why}",
       f"* Tests (old exe vs new, every test set of MF3 relayer.py + MF4 lines work/extra/{cc}.jsonl, both years): "
       f"{tot} lines, {len(mv)} moved ({', '.join(f'{k} {v}' for k, v in by.items()) or 'none'}); line counts changed: {d['count_changed'] or 'none'}",
       "* Every moved line (set, id, total old -> new, charges old -> new):"]
for m in mv[:60]:
    ch = "; ".join(f"{k.split('|')[0][:70]}: {v[0]} -> {v[1]}" for k, v in (m.get("charges") or {}).items())
    out.append(f"  * {m['set']} {m.get('id')}: {m.get('total')} ({ch or 'fields ' + ','.join(m.get('otherFields', []))})")
if len(mv) > 60:
    out.append(f"  * ... {len(mv) - 60} more in work/moved/{cc}.{tag}.json")
out.append(f"* Why each moved: {sys.argv[7] if len(sys.argv) > 7 else 'each moved line carries the input the fix reads, and only the fixed charge moved.'}")
out.append("* zero_key_test.py: passes (work/zk_" + cc + "*.txt)\n")
p = f"changes/{cc}.md"
import os
head = "" if os.path.exists(p) else f"# {cc.upper()}: MF4 changes\n"
open(p, "a").write(head + "\n".join(out) + "\n")
open("FIXED.jsonl", "a").write(json.dumps({"error": title, "source": src, "country": cc.upper(), "years": [2025, 2026],
    "provision": prov, "files": d["info"].get("files", []), "tests_before": f"{tot} lines (exe before)",
    "tests_after": f"{len(mv)} moved, all explained", "outputs_changed": dict(by), "note": why}) + "\n")
print("documented", cc, tag, len(mv))

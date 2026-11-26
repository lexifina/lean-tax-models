#!/usr/bin/env python3
"""after the fold2 batch: check every moved line carries a record of a folded kind, run zero_key_test, document"""
import json, sys, subprocess, os
sys.argv = ["x"]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mf4cycle as M
R = M.R
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "work")
rels = json.load(open(f"{W}/fold2_rels.json"))
IK = {"interest": ("interest",), "dividend": ("dividend", "dividends"), "rent": ("rent", "rentalIncome")}
for cc, region, ks in rels:
    p = f"{W}/moved/{cc.lower()}.{cc.lower()}fold.json"
    if not os.path.exists(p):
        print(cc, "no moved file"); continue
    d = json.load(open(p))
    kinds = set(k2 for k in ks for k2 in IK[k])
    sets = {n: data for n, a, data in R.test_sets(region, cc)}
    sets["mf4_extra"] = open(f"{W}/extra/{cc.lower()}.jsonl").read(); sets["mf4_extra@2026"] = sets["mf4_extra"]
    bad = []
    for m in d["moved"]:
        if m["set"] not in sets: bad.append(m["set"]); continue
        line = json.loads([l for l in sets[m["set"]].splitlines() if l.strip()][m["line"] - 1])
        if not any(r.get("kind") in kinds for r in line.get("incomes", [])): bad.append((m["set"], m.get("id")))
    zk = subprocess.run(["nice", "timeout", "900", "python3", f"{R.COVER}/MF3/zero_key_test.py", cc, "--out", f"{W}/zk_{cc.lower()}fold"],
                        capture_output=True, text=True).returncode
    print(cc, "moved", len(d["moved"]), "without a record:", len(bad), bad[:3], "zk", zk)
    if not bad and zk == 0:
        subprocess.run(["python3", "bin/doc.py", cc.lower(), f"{cc.lower()}fold",
            f"{cc}: incomes[] {', '.join(ks)} records bear no tax (the household aggregates do)",
            "the model's own income-tax rules for the household aggregates (unchanged)",
            "MF.lean withMF (hand edit): the household the income tax sees (route) adds the incomes[] records of those kinds to the aggregates (foldRecords); no family of the model read them",
            "blind5/BS9/MODEL_ERRORS.md 9; MF4 records scan (work/records_scan2.json)",
            "every moved line carries such a record (checked); the income-tax rows grow as for the same aggregate."],
            cwd=os.path.join(W, ".."), check=True)

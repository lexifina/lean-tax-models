#!/usr/bin/env python3
"""CXH: CONCEPTS.md = CONCEPTS.head.md + the per-concept survey of wired countries (from specs and compat files)."""
import os, sys, json, re, collections
CXH = os.path.expanduser("global/loopholes/cover/CXH")
sys.path.insert(0, os.path.join(CXH, "bin"))
import reg

defs = json.load(open(os.path.join(CXH, "bin", "concepts.json")))
main = [k for k in defs if defs[k]["record"] in ("adult", "household", "child", "disposals[]") and k not in
        ("businessCosts", "simplifiedRegime", "businessActivity", "homeLoanBalance", "companyCarEngineCc", "employeeShareScheme",
         "childEmployedByParent", "marketValueAtDisposal", "valueWhenAcquired", "priorOwnerCost")]
wired = sorted(f[:-4] for f in os.listdir(os.path.join(CXH, "compat")) if f.endswith(".txt"))
by = collections.defaultdict(dict)
for cc in wired:
    spec = open(os.path.join(CXH, "specs", cc + ".lean")).read()
    for k, st in reg.keys_of(spec).items():
        by[k][cc] = st
ev = collections.defaultdict(dict)
for l in open(os.path.join(CXH, "evidence.jsonl")):
    e = json.loads(l)
    if e["year"] == 2026:
        ev[e["concept"]][e["country"]] = e["difference"]
out = [open(os.path.join(CXH, "CONCEPTS.head.md")).read().rstrip(), "",
       f"### Survey ({len(wired)} models wired; concept x country = {sum(len(by[k]) for k in main)})", "",
       "| Concept | Countries | Dev entries |", "|---|---|---|"]
devs = {"businessRevenue": 3, "companyCarListPrice": 2, "terminationPayment": 2, "employerPensionContribution": 7,
        "retirementLumpSum": 7, "homeLoanInterest": 7, "investmentLoanInterest": 3, "farmIncome": 1, "employeeShareBenefit": 4,
        "childInvestmentIncome": 2, "childEarnings": 1, "tuitionPaid": 3, "acquiredBy": 4, "buyerConnected": 3,
        "donatedToCharity": 2, "employerHousingValue": 3}
for k in sorted(main, key=lambda k: -(len(by[k]) + devs.get(k, 0))):
    out.append(f"| `{k}` | {len(by[k])}: {' '.join(sorted(by[k]))} | {devs.get(k, 0)} |")
out.append("")
for k in sorted(main, key=lambda k: -(len(by[k]) + devs.get(k, 0))):
    out.append(f"#### `{k}`")
    out.append("")
    for cc in sorted(by[k]):
        d = ev[k].get(cc)
        out.append(f"* {cc}: {by[k][cc]}" + (f" (evidence 2026: {d:+})" if isinstance(d, int) else ""))
    out.append("")
open(os.path.join(CXH, "CONCEPTS.md"), "w").write("\n".join(out) + "\n")
print(f"{len(wired)} models, {sum(len(by[k]) for k in main)} concept x country")

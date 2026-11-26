#!/usr/bin/env python3
"""CX2 item 2: RO micro-enterprise (alias), PL notional interest (art. 15cb), LI (alias to the model's own NID),
UK limits shared with associated companies, PH income tax holiday. Engine: an alias passes no `false` flag."""
import json, os, fcntl, sys
CXE = os.path.expanduser("global/loopholes/cover/CXE")

eng = f"{CXE}/bin/engine.lean"
s = open(eng, encoding="utf-8").read()
old = '''    if has c q.1 && !has c q.2 then c.setObjVal! q.2 (c.getObjValD q.1) else c) co0'''
new = '''    if has c q.1 && !has c q.2 && c.getObjValD q.1 != Json.bool false then c.setObjVal! q.2 (c.getObjValD q.1) else c) co0'''
if new not in s:
    if s.count(old) != 1:
        sys.exit("alias pattern not found")
    open(eng, "w", encoding="utf-8").write(s.replace(old, new))

path = f"{CXE}/params.json"
lk = open(path + ".lock", "w")
fcntl.flock(lk, fcntl.LOCK_EX)
P = json.load(open(path))

ro = P["RO"]
ro["alias"] = [a for a in (ro.get("alias") or []) if a[0] != "turnoverRegime"] + [["turnoverRegime", "microEnterprise"]]

pl = P["PL"]
pl["nid"] = {"rateBp": 675, "capAbs": 250000,
             "statute": "ustawa o CIT art. 15cb (koszt uzyskania przychodów: stopa referencyjna NBP z ostatniego dnia roboczego "
                        "roku poprzedzającego, powiększona o 1 punkt procentowy, od dopłat i zysku przekazanego na kapitał "
                        "rezerwowy lub zapasowy, w roku wniesienia i w dwóch kolejnych latach; nie więcej niż 250 000 zł; "
                        "2025: 5,75 % + 1 = 6,75 %)"}
pl.setdefault("y2026", {})["nid"] = {"rateBp": 500, "capAbs": 250000,
             "statute": "ustawa o CIT art. 15cb (as for 2025; stopa referencyjna NBP 4,00 % from 4 December 2025, uchwała "
                        "RPP nr 12/2025 z 3 grudnia 2025: 4,00 % + 1 = 5,00 %; nie więcej niż 250 000 zł)"}

P["LI"] = {"alias": [["qualifyingEquity", "modifiedEquity"]]}

uk = P["UK"]
uk["assoc"] = {"bands": [[50000, 1900], [250000, 2650], [-1, 2500]],
               "tax": "Small profits limits shared with associated companies",
               "statute": "CTA 2010 ss. 18A-18D (small profits rate 19 % up to the lower limit, marginal relief to the upper "
                          "limit, main rate 25 %: marginal rates 19 %, 26.5 %, 25 %; s. 18D: lower limit GBP 50,000 and upper "
                          "limit GBP 250,000, divided by one plus the number of associated companies in the accounting period)"}

ph = P["PH"]
ph["hol"] = {"sched": [[1, 7, 10000]],
             "statute": "NIRC s. 294 (A) and s. 296 (A)-(B) as amended by RA 12066 ss. 17 and 20 (income tax holiday of "
                        "four to seven years for a registered business enterprise, by location and industry priorities; "
                        "the period granted bounds the years; the SCIT of 5 % on gross income or enhanced deductions that "
                        "follow are not modelled)"}

tmp = path + ".tmp"
json.dump(P, open(tmp, "w"), indent=1, ensure_ascii=False)
os.replace(tmp, path)
x = os.path.expanduser("global/loopholes/cover/CX2/extra_evidence.json")
json.dump({"turn": [], "hol": ["PH"], "alias": ["RO", "LI"]}, open(x, "w"))
print("params updated: RO PL LI UK PH; engine alias skips false")

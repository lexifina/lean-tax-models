import json, os
H = os.path.expanduser("global")
X = os.path.join(H, "loopholes/cover/CXX")
specs = {
 "jp": ("asiapac/jp", [("JpGlobal/Cover.lean", [
   ['(intField j "recipientYearsAbroad" 0 > 10 || !(boolField j "recipientNational" true)) && intField j "donorYearsAbroad" 0 > 10',
    '(intField j "heirYearsNonResident" (intField j "recipientYearsAbroad" 0) > 10 || !(boolField j "recipientNational" true))\n'
    '      && intField j "donorYearsNonResident" (intField j "donorYearsAbroad" 0) > 10']])]),
 "au": ("asiapac/au", [("AuGlobal/Cover.lean", [
   ['natField j "heldDays" 45 ≥ 45', 'natField j "dividendHoldingDays" (natField j "heldDays" 45) ≥ 45']])]),
}
for cc, (r, files) in specs.items():
    json.dump({"root": f"{H}/{r}/lean", "edits": [{"file": f, "replace": reps} for f, reps in files]},
              open(f"{X}/specs/alias2_{cc}.json", "w"), ensure_ascii=False)
jp_t = {"kind": "inheritance", "value": 300000000, "relation": "child", "foreignAsset": True}
au_i = {"kind": "frankedDividend", "amount": 70000, "person": 0}
ex = {
 "jp": [(dict(jp_t, donorYearsNonResident=15, heirYearsNonResident=15), "concept"), (dict(jp_t, donorYearsAbroad=15, recipientYearsAbroad=15), "alias")],
 "au": [(dict(au_i, dividendHoldingDays=10), "concept"), (dict(au_i, heldDays=10), "alias")],
}
for cc, ls in ex.items():
    with open(f"{X}/specs/alias2_{cc}.extra.jsonl", "w") as f:
        for y in (2025, 2026):
            for k, (rec, t) in enumerate(ls):
                l = {"id": f"{cc}-{t}{k}-{y}", "year": y, "household": {"adults": [{"age": 60, "wages": 9000000 if cc == "jp" else 120000}], "married": False, "children": []}, "cxx": t}
                l["transfers" if cc == "jp" else "incomes"] = [rec]
                f.write(json.dumps(l) + "\n")
print("ok")

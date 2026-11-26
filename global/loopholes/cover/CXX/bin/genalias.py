import json, os
H = os.path.expanduser("global")
X = os.path.join(H, "loopholes/cover/CXX")
specs = {
 "es": ("europe/es", [("EsGlobal/Cover.lean", [
   ['(adultsOf g).any (fun a => boolField a "impatriateRegime")', '(adultsOf g).any (fun a => boolField a "impatriateRegime" || boolField a "inboundRegimeElected")'],
   ['def impatriate (y : Nat) (a : Json) : Bool := boolField a "impatriateRegime" && intField a "yearsSinceArrival" 0 ≤ 5',
    '/-- concepts `inboundRegimeElected`, `yearsResident` (aliases `impatriateRegime`, `yearsSinceArrival`) and\n`yearsNonResidentBefore` (art. 93.1 a: not resident in Spain in the five previous tax periods; absent: taken as met) -/\n'
    'def impatriate (y : Nat) (a : Json) : Bool := (boolField a "impatriateRegime" || boolField a "inboundRegimeElected")\n'
    '  && intField a "yearsResident" (intField a "yearsSinceArrival" 0) ≤ 5 && intField a "yearsNonResidentBefore" 5 ≥ 5']])]),
 "za": ("R4/za", [("ZaGlobal/Cover.lean", [
   ['let f := pos (intField a "foreignEmploymentIncome")', 'let f := pos (intField a "wagesForWorkAbroad" (intField a "foreignEmploymentIncome"))'],
   ['if intField a "daysAbroad" 0 ≥ 183 then', 'if intField a "daysOutsideCountry" (intField a "daysAbroad" 0) ≥ 183 then']])]),
}
for cc, (r, files) in specs.items():
    json.dump({"root": f"{H}/{r}/lean", "edits": [{"file": f, "replace": reps} for f, reps in files]},
              open(f"{X}/specs/alias_{cc}.json", "w"), ensure_ascii=False)
ex = {
 "es": [({"age": 40, "wages": 200000, "inboundRegimeElected": True, "yearsResident": 1, "yearsNonResidentBefore": 10}, "concept"),
        ({"age": 40, "wages": 200000, "inboundRegimeElected": True, "yearsResident": 1, "yearsNonResidentBefore": 3}, "concept"),
        ({"age": 40, "wages": 200000, "impatriateRegime": True, "yearsSinceArrival": 1}, "alias")],
 "za": [({"age": 40, "wages": 300000, "wagesForWorkAbroad": 2000000, "daysOutsideCountry": 200}, "concept"),
        ({"age": 40, "wages": 300000, "foreignEmploymentIncome": 2000000, "daysAbroad": 200}, "alias")],
}
for cc, ls in ex.items():
    with open(f"{X}/specs/alias_{cc}.extra.jsonl", "w") as f:
        for y in (2025, 2026):
            for k, (a, t) in enumerate(ls):
                f.write(json.dumps({"id": f"{cc}-{t}{k}-{y}", "year": y, "household": {"adults": [a], "married": False, "children": []}, "cxx": t}) + "\n")
print("ok")

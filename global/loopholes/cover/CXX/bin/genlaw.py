import json, os
H = os.path.expanduser("global")
EXPR = 'strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))'
DOC = '/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/\n'
OLD = 'def lawDate (g : CanonGlobal) : String := strField g.raw "lawDate" "9999-12-31"'
NEW = DOC + 'def lawDate (g : CanonGlobal) : String :=\n  ' + EXPR
helper = {"au": ("asiapac/au", "AuGlobal/Cover.lean"), "in": ("asiapac/in", "InGlobal/Cover.lean"),
          "jp": ("asiapac/jp", "JpGlobal/Cover.lean"), "kr": ("asiapac/kr", "KrGlobal/Cover.lean"),
          "nz": ("asiapac/nz", "NzGlobal/Cover.lean"), "sg": ("asiapac/sg", "SgGlobal/Cover.lean"),
          "gh": ("R4/gh", "GhGlobal/Cover.lean"), "za": ("R4/za", "ZaGlobal/Cover.lean")}
for cc, (r, f) in helper.items():
    spec = {"root": f"{H}/{r}/lean", "edits": [{"file": f, "replace": [[OLD, NEW]]}]}
    json.dump(spec, open(f"specs/law_{cc}.json", "w"), ensure_ascii=False)
inline = {"id": ("asiapac/id", "IdGlobal/Cover.lean"), "zm": ("R4/zm", "ZmGlobal/Cover.lean")}
for cc, (r, f) in inline.items():
    spec = {"root": f"{H}/{r}/lean", "edits": [{"file": f, "replace": [['strField g.raw "lawDate" "9999-12-31"', '(' + EXPR + ')']]}]}
    json.dump(spec, open(f"specs/law_{cc}.json", "w"), ensure_ascii=False)
print("ok")

EV = {
 "au": ("2016-06-30", {"household": {"adults": [{"age": 40, "wages": 90000}]}, "incomes": [{"kind": "rentalExpense", "sort": "travel", "amount": 4000, "person": 0}]}),
 "in": ("2019-06-30", {"household": {"adults": [{"age": 40, "wages": 1500000}], "dividends": 2000000}}),
 "jp": ("2021-06-30", {"household": {"adults": [{"age": 50, "wages": 8000000}]}, "incomes": [{"kind": "insurancePolicyTransfer", "assetValue": 10000000, "surrenderValue": 3000000, "paid": 0, "person": 0}]}),
 "kr": ("2020-06-30", {"household": {"adults": [{"age": 55, "wages": 80000000}]}, "homesOwned": 2, "assets": [{"kind": "home", "value": 2000000000, "assessed": 1500000000}, {"kind": "home", "value": 1500000000, "assessed": 1000000000, "heldInTrust": True}]}),
 "nz": ("2017-01-01", {"household": {"adults": [{"age": 40, "wages": 90000}]}, "incomes": [{"kind": "employeeShares", "valueAtTaxingDate": 100000, "valueAtAcquisition": 60000, "paid": 10000, "person": 0}]}),
 "sg": ("2022-01-01", {"household": {"adults": [{"age": 45, "wages": 150000}]}, "purchases": [{"kind": "home", "price": 2000000, "buyerProfile": "trust", "beneficiaryProfile": "citizen1"}]}),
 "gh": ("2015-06-30", {"entity": "company", "company": {"turnover": 50000000, "profit": 10000000, "otherAreaLoss": 4000000}}),
 "za": ("2019-06-30", {"household": {"adults": [{"age": 40, "wages": 300000, "foreignEmploymentIncome": 2000000, "daysAbroad": 200}]}}),
 "id": ("2022-06-30", {"household": {"adults": [{"age": 40, "wages": 200000000, "benefitsInKind": 50000000}]}}),
 "zm": ("2007-06-30", {"entity": "company", "company": {"turnover": 100000000, "profit": 20000000, "royaltyRateBp": 600, "mineralMarketValue": 100000000, "mineralSales": 70000000}}),
}
for cc, (d, l) in EV.items():
    with open(f"specs/law_{cc}.extra.jsonl", "w") as f:
        for y in (2025, 2026):
            a = dict(l, id=f"{cc}-law-concept-{y}", year=y, lawAsOf=d, cxx="concept")
            b = dict(l, id=f"{cc}-law-alias-{y}", year=y, lawDate=d, cxx="alias")
            f.write(json.dumps(a) + "\n" + json.dumps(b) + "\n")
print("extra ok")

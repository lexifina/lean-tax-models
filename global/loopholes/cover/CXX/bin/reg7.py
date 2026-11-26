import json, os
H = os.path.expanduser("global")
X = os.path.join(H, "loopholes/cover/CXX")
json.dump({"root": f"{H}/europe/de/lean", "edits": [{"file": "DeGlobal/Cover.lean", "replace": [
    ['(num j "holdingDaysAroundDividend" < 45', '(intField j "dividendHoldingDays" (num j "holdingDaysAroundDividend") < 45']]}]},
    open(f"{X}/specs/alias2_de.json", "w"), ensure_ascii=False)
co = {"turnover": 2000000, "profit": 500000, "dividendsReceived": 100000, "kapEStWithheld": 26375, "minValueRiskBp": 9000}
with open(f"{X}/specs/alias2_de.extra.jsonl", "w") as f:
    for y in (2025, 2026):
        f.write(json.dumps({"id": f"de-concept-{y}", "year": y, "entity": "company", "company": dict(co, dividendHoldingDays=10), "cxx": "concept"}) + "\n")
        f.write(json.dumps({"id": f"de-alias-{y}", "year": y, "entity": "company", "company": dict(co, holdingDaysAroundDividend=10), "cxx": "alias"}) + "\n")
C = [
 {"key": "donorYearsNonResident", "record": "transfers[]", "type": "count", "class": "person-attribute", "substitutes_for": None, "unit": "years",
  "read_by": ["JP"], "subsumes": {"donorYearsAbroad": True}, "path": "transfers[i].donorYearsNonResident",
  "description": "years since the donor or deceased last had a domicile or residence in the country (scope of gift and inheritance tax on assets abroad): JP 相続税法 1条の3, 1条の4 (more than 10 years)"},
 {"key": "heirYearsNonResident", "record": "transfers[]", "type": "count", "class": "person-attribute", "substitutes_for": None, "unit": "years",
  "read_by": ["JP"], "subsumes": {"recipientYearsAbroad": True}, "path": "transfers[i].heirYearsNonResident",
  "description": "years since the recipient last had a domicile or residence in the country: JP 相続税法 1条の3, 1条の4 (more than 10 years)"},
 {"key": "dividendHoldingDays", "record": "incomes[]", "type": "count", "class": "asset-attribute", "substitutes_for": None, "unit": "days",
  "read_by": ["AU"], "subsumes": {"heldDays": True}, "path": "incomes[i].dividendHoldingDays",
  "description": "days the shares were held at risk around the dividend date: AU ITAA 1997 s. 207-145 (1) (a), ITAA 1936 former s. 160APHO (45 days for the franking credit; small shareholder exemption s. 160APHT)"},
 {"key": "dividendHoldingDays", "record": "company", "type": "count", "class": "asset-attribute", "substitutes_for": None, "unit": "days",
  "read_by": ["DE"], "subsumes": {"holdingDaysAroundDividend": True}, "path": "company.dividendHoldingDays",
  "description": "days the company held the shares within 45 days before and after the dividend date: DE EStG § 36a (1) (45 days, 70 % value risk, dividends of EUR 20,000 or more: three fifths of the withheld tax not credited)"},
]
open(f"{X}/tmp/c_misc.jsonl", "w").write("".join(json.dumps(c, ensure_ascii=False) + "\n" for c in C))
items = []
for cc, r, exe, concept, prov, fid, strip in (
        ("jp", "asiapac/jp", "jpglobal", "donorYearsNonResident+heirYearsNonResident", "相続税法 1条の3, 1条の4 (assets abroad outside the scope when donor and heir have been non-resident more than 10 years)", "alias2_jp", ["donorYearsNonResident", "heirYearsNonResident"]),
        ("au", "asiapac/au", "auglobal", "dividendHoldingDays", "ITAA 1997 s. 207-145 (1) (a); ITAA 1936 former s. 160APHO (45 days)", "alias2_au", ["dividendHoldingDays"]),
        ("de", "europe/de", "deglobal", "dividendHoldingDays", "EStG § 36a (1)-(3) (45 days around the dividend date)", "alias2_de", ["dividendHoldingDays"])):
    for s in open(f"{X}/specs/{fid}.extra.jsonl"):
        l = json.loads(s)
        if l.get("cxx") == "concept" and l["year"] == 2025:
            l.pop("cxx")
            items.append({"cc": cc, "region": r, "exe": exe, "concept": concept, "provision": prov, "line": l, "strip": strip})
            break
open(f"{X}/tmp/ev_misc.jsonl", "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))
print("ok")

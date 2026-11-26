import json, os
X = os.path.expanduser("global/loopholes/cover/CXX")
B = {"uk": ("europe/uk", "ukglobal", "FA 2003 Sch. 9A (non-resident purchaser, 2 %)", 2025),
     "au": ("asiapac/au", "auglobal", "Duties Act 1997 (NSW) s. 104J, 104N (surcharge purchaser duty, foreign person)", 2025),
     "ca": ("americas/ca", "caglobal", "Land Transfer Tax Act (Ontario) s. 9.2 (first-time purchaser refund: citizens and permanent residents)", 2025),
     "my": ("asiapac/my", "myglobal", "Stamp Act 1949 First Schedule item 32 (a) (non-citizen buyer, 4 %)", 2026),
     "sg": ("asiapac/sg", "sgglobal", "Stamp Duties Act 1929 First Schedule Art. 3 (bf) (ABSD, foreigner 60 %)", 2025),
     "il": ("R5/il", "ilglobal", "Real Estate Taxation Law art. 9 (ג1ו) (foreign resident: additional-dwelling rates)", 2025)}
C = {"key": "purchaserStatus", "record": "purchases[]", "type": "enum", "values": ["citizen", "permanentResident", "foreignResident", "nonResidentCitizen", "nonResident"],
     "class": "person-attribute", "substitutes_for": None, "unit": None, "read_by": sorted(c.upper() for c in B),
     "subsumes": {"nonResident": "nonResident"}, "path": "purchases[i].purchaserStatus",
     "description": "the buyer's residence and citizenship status for the statute's purchase rules (surcharges, refunds and rates for non-resident or foreign buyers; each country maps the statuses to its own test): " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in B.items())}
open(os.path.join(X, "tmp/c_buy.jsonl"), "w").write(json.dumps(C, ensure_ascii=False) + "\n")
items = []
for cc, (r, exe, prov, y) in B.items():
    for s in open(os.path.join(X, f"specs/buy_{cc}.extra.jsonl")):
        l = json.loads(s)
        if l["id"] == f"{cc}-buy-nonResident-{y}":
            l.pop("cxx")
            items.append({"cc": cc, "region": r, "exe": exe, "concept": "purchaserStatus", "provision": prov, "line": l, "strip": ["purchaserStatus"]})
open(os.path.join(X, "tmp/ev_buy.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))

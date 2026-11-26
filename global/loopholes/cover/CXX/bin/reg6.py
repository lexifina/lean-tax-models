import json, os, subprocess
X = os.path.expanduser("global/loopholes/cover/CXX")
NR = {"vn": ("asiapac/vn", "Law on Personal Income Tax 04/2007/QH12 Article 25 (20 %)"), "id": ("asiapac/id", "UU PPh art. 26 ayat (1) (20 %)"),
      "tw": ("asiapac/tw", "Income Tax Act art. 73, 88; Standards for Withholding Rates art. 3 (18 %)"), "br": ("americas/br", "Lei 9.779/1999 art. 7 (25 %)"),
      "mx": ("americas/mx", "LISR art. 154 (0 / 15 / 30 %)"), "pe": ("americas/pe", "LIR art. 54 e), art. 76 (30 %)"),
      "mt": ("europe/mt", "ITA Cap. 123 art. 56 (1) (c) (non-resident rates)"), "fi": ("europe/fi", "Lähdeverolaki 627/1978 7 § (35 %, EUR 510 a month deducted)")}
items = []
for cc, (r, prov) in NR.items():
    for s in open(os.path.join(X, f"specs/wire_{cc}.extra.jsonl")):
        l = json.loads(s)
        if l["id"] == f"{cc}-nonres-2025":
            l.pop("cxx")
            items.append({"cc": cc, "region": r, "exe": cc + "global", "concept": "taxResident", "provision": prov, "line": l, "strip": ["taxResident"]})
for s in open(os.path.join(X, "specs/wire_il.extra.jsonl")):
    l = json.loads(s)
    if l["id"] == "il-exit-2025":
        l.pop("cxx")
        items.append({"cc": "il", "region": "R5/il", "exe": "ilglobal", "concept": "departureDate", "provision": "Income Tax Ordinance s. 100A, s. 91 (b) (1) (25 %)", "line": l, "strip": ["departureDate"]})
for s in open(os.path.join(X, "specs/wire_fi.extra.jsonl")):
    l = json.loads(s)
    if l["id"] == "fi-abroad-short-2025":
        l.pop("cxx")
        items.append({"cc": "fi", "region": "europe/fi", "exe": "figlobal", "concept": "daysOutsideCountry+wagesForWorkAbroad", "provision": "Tuloverolaki 77 § (six months abroad)", "line": l, "strip": ["wagesForWorkAbroad"]})
open(os.path.join(X, "tmp/ev_nr2.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))

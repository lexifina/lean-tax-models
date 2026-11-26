import json, os
X = os.path.expanduser("global/loopholes/cover/CXX")
REG = os.path.expanduser("global/loopholes/cover/registry/inputs.jsonl")
NR = {"jp": ("asiapac/jp", "jpglobal", "所得税法 212条, 213条 (20 %) + 復興特別所得税 2.1 %: 20.42 % flat"),
      "sg": ("asiapac/sg", "sgglobal", "Income Tax Act 1947 s. 40B (15 % or resident rates, whichever higher)"),
      "my": ("asiapac/my", "myglobal", "Income Tax Act 1967 Sch. 1 Pt. I para. 1A (30 %)"),
      "es": ("europe/es", "esglobal", "TRLIRNR art. 24.1, 25.1 a) (24 %; 19 % EU/EEA residents)"),
      "pt": ("europe/pt", "ptglobal", "CIRS art. 71.º n.º 4 a) (25 % final)"),
      "au": ("asiapac/au", "auglobal", "Income Tax Rates Act 1986 Sch. 7 Pt. II (30/37/45 %, no tax-free threshold, no Medicare levy)")}
EX = {"jp": ("asiapac/jp", "jpglobal", "所得税法 60条の2 (5 of 10 years; ¥100 million; 15.315 %)"),
      "es": ("europe/es", "esglobal", "LIRPF art. 95 bis (10 of 15 years; EUR 4 million or EUR 1 million with > 25 %; savings scale)"),
      "au": ("asiapac/au", "auglobal", "ITAA 1997 s. 104-160 (CGT event I1), s. 115-25 (50 % discount)"),
      "de": ("europe/de", "deglobal", "AStG § 6 (7 of 12 years; EStG § 17 holdings of 1 %; 60 % at the scale)"),
      "fr": ("europe/fr", "frglobal", "CGI art. 167 bis (6 of 10 years; 50 % or EUR 800,000; 30 %)"),
      "at": ("europe/at", "atglobal", "EStG 1988 § 27 Abs. 6 Z 1 lit. a, § 27a (27.5 %)"),
      "ca": ("americas/ca", "caglobal", "ITA s. 128.1 (4) (b), s. 38 (a) (one half at the scale)"),
      "za": ("R4/za", "zaglobal", "Income Tax Act s. 9H (2); Eighth Schedule para. 10 (40 % inclusion)"),
      "pl": ("europe/pl", "plglobal", "Ustawa o PIT art. 30da (19 %; above PLN 4,000,000)")}
C = [
 {"key": "taxResident", "record": "adult", "type": "flag", "class": "person-attribute", "substitutes_for": None, "unit": None,
  "read_by": sorted(c.upper() for c in NR), "subsumes": {"resident": True}, "path": "household.adults[i].taxResident",
  "description": "the adult is resident for income tax (default true); false: the employment income is taxed under the non-resident rules (the residence country given by residenceCountry where the rate depends on it): " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in NR.items())},
 {"key": "departureDate", "record": "adult", "type": "date", "class": "person-attribute", "substitutes_for": None, "unit": "ISO date",
  "read_by": sorted(c.upper() for c in EX), "subsumes": {}, "path": "household.adults[i].departureDate",
  "description": "the day the adult ceases to be resident (emigration); in that tax year the holdings in assets[] (value, cost, stakeBp, person) are taken as disposed of at market value where the statute says so, with yearsResident as the years of residence before: " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in EX.items())},
]
open(os.path.join(X, "tmp/c_nrex.jsonl"), "w").write("".join(json.dumps(c, ensure_ascii=False) + "\n" for c in C))
# supporting attributes of a holding (not concepts): appended once
rows = [json.loads(s) for s in open(REG) if s.strip()]
sup = []
for k, desc in (("cost", "acquisition cost of the holding (with value: the unrealised gain, read on departure by the departureDate rules)"),
                ("stakeBp", "share of the company's capital the holding represents, basis points (departureDate thresholds)")):
    if not any(r.get("key") == k and r.get("record") == "assets[]" for r in rows):
        sup.append({"key": k, "record": "assets[]", "type": "amount" if k == "cost" else "bp", "class": "asset-attribute", "substitutes_for": None,
                    "unit": "local currency" if k == "cost" else "bp", "read_by": sorted(c.upper() for c in EX), "since": "concept-1", "by": "CXX",
                    "path": f"assets[i].{k}", "description": desc})
open(os.path.join(X, "tmp/sup_nrex.jsonl"), "w").write("".join(json.dumps(c, ensure_ascii=False) + "\n" for c in sup))
items = []
for typ, D, strip, idk in (("taxResident", NR, ["taxResident"], "nonres"), ("departureDate", EX, ["departureDate"], "exit")):
    for cc, (r, exe, prov) in D.items():
        for s in open(os.path.join(X, f"specs/wire_{cc}.extra.jsonl")):
            l = json.loads(s)
            if l["id"] == f"{cc}-{idk}-2025":
                l.pop("cxx")
                items.append({"cc": cc, "region": r, "exe": exe, "concept": typ, "provision": prov, "line": l, "strip": strip})
open(os.path.join(X, "tmp/ev_nrex.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))
print(len(items), len(sup))

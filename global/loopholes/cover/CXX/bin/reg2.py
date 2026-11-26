import json, os
X = os.path.expanduser("global/loopholes/cover/CXX")
INB = {"it": ("europe/it", "itglobal", "D.Lgs. 209/2023 art. 5 (50 %, EUR 600,000; 3 years before; 5 periods); D.Lgs. 147/2015 art. 16 (70 %, transfers 2020-2023)"),
       "fr": ("europe/fr", "frglobal", "CGI art. 155 B, I-1 (30 % premium; 5 years before; to the 8th year after)"),
       "se": ("europe/se", "seglobal", "Inkomstskattelagen 11 kap. 22-23 §§ (25 % not taxed; 5 years before; 7 years; 1.5 x prisbasbelopp a month or Forskarskattenämnden)"),
       "dk": ("europe/dk", "dkglobal", "Kildeskatteloven § 48 E-F (27 % after 8 % AM-bidrag; 10 years before; 84 months; pay threshold)"),
       "at": ("europe/at", "atglobal", "EStG 1988 § 103 Abs. 1a, 2 (30 % tax-free amount; five years; more than five years since leaving)"),
       "cy": ("R5/cy", "cyglobal", "Income Tax Law 118(I)/2002 art. 8 (23A), (23), (21A), (21)"),
       "pl": ("europe/pl", "plglobal", "Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 39 (PLN 85,528; 3 years before; 4 years)"),
       "pt": ("europe/pt", "ptglobal", "EBF art. 58.º-A (IFICI 20 %); CIRS art. 16.º (8)-(12), 72.º (10) (NHR 20 %)"),
       "gr": ("europe/gr", "grglobal", "ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ (50 %; 7 years; 5 of 6 years before)"),
       "lu": ("europe/lu", "luglobal", "L.I.R. art. 115, n° 13b (50 % of remuneration up to EUR 400,000; EUR 75,000 minimum; 5 years before; to the 8th year after)"),
       "ie": ("europe/ie", "ieglobal", "TCA 1997 s. 825C (SARP: 30 % between EUR 100,000 and EUR 1,000,000; 5 years)"),
       "nl": ("europe/nl", "nlglobal", "Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec (30 %, 60 months, salary norm, WNT cap)"),
       "kr": ("asiapac/kr", "krglobal", "조세특례제한법 제18조의2 (19 % flat on wages, 20 years, election, foreign workers)"),
       "es": ("europe/es", "esglobal", "LIRPF art. 93 (Ley 28/2022: 5 periods before; year of arrival and the five following; 24 % to EUR 600,000)")}
FW = {"se": ("europe/se", "seglobal", "Inkomstskattelagen 3 kap. 9 § (six-month rule)"),
      "dk": ("europe/dk", "dkglobal", "Ligningsloven § 33 A (six months abroad)"),
      "za": ("R4/za", "zaglobal", "Income Tax Act s. 10 (1) (o) (ii) (183 days abroad; R1.25 million cap from 1 March 2020)")}
C = [
 {"key": "yearsResident", "record": "adult", "type": "count", "class": "person-attribute", "substitutes_for": None, "unit": "tax years",
  "read_by": sorted(c.upper() for c in INB), "subsumes": {"yearsSinceArrival": True}, "path": "household.adults[i].yearsResident",
  "description": "tax years since the adult became resident in the country (0 = the year of arrival); read with yearsNonResidentBefore by the newcomer regimes for employment income: " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in INB.items())},
 {"key": "yearsNonResidentBefore", "record": "adult", "type": "count", "class": "person-attribute", "substitutes_for": None, "unit": "tax years",
  "read_by": sorted(c.upper() for c in INB), "subsumes": {}, "path": "household.adults[i].yearsNonResidentBefore",
  "description": "consecutive tax years in which the adult was not resident in the country before becoming resident (absent: the statute's minimum taken as met)"},
 {"key": "inboundRegimeElected", "record": "adult", "type": "flag", "class": "regime-election", "substitutes_for": None, "unit": None,
  "read_by": sorted(c.upper() for c in INB), "subsumes": {"impatriateRegime": True}, "path": "household.adults[i].inboundRegimeElected",
  "description": "the adult applied for (or the employer registered) a newcomer regime that needs an application, a ruling or a certificate (SE DK AT PT GR IE NL KR ES); regimes that apply by law do not read it"},
 {"key": "daysOutsideCountry", "record": "adult", "type": "count", "class": "person-attribute", "substitutes_for": None, "unit": "days",
  "read_by": sorted(c.upper() for c in FW), "subsumes": {"daysAbroad": True}, "path": "household.adults[i].daysOutsideCountry",
  "description": "days the adult spent outside the country of residence in the statute's period (12 months, or the stay abroad): " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in FW.items())},
 {"key": "wagesForWorkAbroad", "record": "adult", "type": "amount", "class": "labour-income", "substitutes_for": "wages", "unit": "local currency / year",
  "read_by": sorted(c.upper() for c in FW), "subsumes": {"foreignEmploymentIncome": True}, "path": "household.adults[i].wagesForWorkAbroad",
  "description": "remuneration of a resident for employment exercised outside the country in the year, not included in wages; taxed as wages unless the statute exempts it (with daysOutsideCountry)"},
]
open(os.path.join(X, "tmp/c_res.jsonl"), "w").write("".join(json.dumps(c, ensure_ascii=False) + "\n" for c in C))
items = []
for cc, (r, exe, prov) in INB.items():
    f = f"specs/wire_{cc}.extra.jsonl" if cc != "es" else "specs/alias_es.extra.jsonl"
    for s in open(os.path.join(X, f)):
        l = json.loads(s)
        if l.get("year") == 2025 and l["id"] in (f"{cc}-inbound-2025", "es-concept0-2025"):
            l.pop("cxx")
            items.append({"cc": cc, "region": r, "exe": exe, "concept": "yearsResident+yearsNonResidentBefore+inboundRegimeElected", "provision": prov, "line": l,
                          "strip": ["yearsResident", "yearsNonResidentBefore", "inboundRegimeElected"]})
for cc, (r, exe, prov) in FW.items():
    f = f"specs/wire_{cc}.extra.jsonl" if cc != "za" else "specs/alias_za.extra.jsonl"
    for s in open(os.path.join(X, f)):
        l = json.loads(s)
        if l.get("year") == 2025 and l["id"] in (f"{cc}-abroad-short-2025", "za-concept0-2025"):
            l.pop("cxx")
            # pair: the same pay with days abroad above and below the statute's minimum
            items.append({"cc": cc, "region": r, "exe": exe, "concept": "daysOutsideCountry+wagesForWorkAbroad", "provision": prov, "line": l,
                          "strip": ["wagesForWorkAbroad"], "note": "with: pay abroad given (taxable part added); without: not given"})
open(os.path.join(X, "tmp/ev_res.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))
print(len(items))

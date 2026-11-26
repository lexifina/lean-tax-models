import json, os, subprocess
X = os.path.expanduser("global/loopholes/cover/CXX")
SUB = {"lawDate": True, "couponRuleBefore2022": "2022-04-06", "dfaRuleBefore2013": "2013-03-20",
       "dividendRulesBefore2019": "2019-04-30", "fundSwitchRuleBefore2017": "2016-12-31",
       "goodwillRuleBefore2015": "2014-12-31", "ingRulesBefore2023": "2022-12-31", "kataRulesBefore2022": "2022-08-31",
       "pre2012CumExRule": "2011-12-31", "pre2013SubSaleRule": "2013-07-16", "pre2014StamrechtRule": "2014-03-31",
       "pre2015CancellationRule": "2015-03-03", "pre2016CumCumRule": "2015-12-31", "pre2017IntangibleCap": "2017-10-10",
       "pre2021LowValueConsignmentRule": "2020-12-31", "pre2022InformalCapitalRule": "2021-12-31",
       "pre2024MultipleDwellingsRule": "2024-05-31", "sbdRulesBefore2016": "2016-03-21", "skaRulesBefore2014": "2013-12-31",
       "straddleRuleBefore2017": "2017-03-21", "tenEightRuleBefore2014": "2013-12-31"}
PROV = {
 "au": ("asiapac/au", "auglobal", "ITAA 1997 s. 26-31 and s. 40-27 (from 1 July 2017), s. 26-102 (1 July 2019), s. 207-157 (1 July 2013)"),
 "br": ("americas/br", "brglobal", "Lei 12.973/2014 arts. 20, 22, 25 (from 1 January 2015; Lei 9.532/1997 arts. 7-8 before)"),
 "ca": ("americas/ca", "caglobal", "ITA s. 20 (2.01) (years ending after 2013), s. 12 (1) (z.7) (21 March 2013), s. 131 (4.1) (2017), s. 18 (17)-(23) (22 March 2017), s. 125 (7) (22 March 2016), s. 112 (2.3) (May 2019), s. 112 (2.01) (2024), s. 212 (3.94) (7 April 2022)"),
 "de": ("europe/de", "deglobal", "EStG § 44 (1) S. 3 (1 January 2012), § 36a (1 January 2016)"),
 "gh": ("R4/gh", "ghglobal", "Income Tax Act 2015 (Act 896), from 1 January 2016"),
 "hu": ("europe/hu", "huglobal", "2022. évi XIII. törvény (Katv.), from 1 September 2022"),
 "id": ("asiapac/id", "idglobal", "PP 55/2022 arts. 22-24, PMK 66/2023 (from 1 January 2023)"),
 "ie": ("europe/ie", "ieglobal", "TCA 1997 s. 291A (80 % cap: Finance Act 2017, from 11 October 2017)"),
 "in": ("asiapac/in", "inglobal", "Income-tax Act s. 10 (34), s. 115-O (to 31 March 2020; Finance Act 2020); s. 50AA (1 April 2023)"),
 "jp": ("asiapac/jp", "jpglobal", "所得税基本通達 36-37 (1 July 2021); 法人税法 61条の2 17項 (1 October 2010)"),
 "kr": ("asiapac/kr", "krglobal", "종합부동산세법 7조 (2021); 상속세 및 증여세법 45조의3 (2012), 45조의5 (2019)"),
 "nl": ("europe/nl", "nlglobal", "Wet LB 1964 art. 11 lid 1 g (to 1 April 2014); Wet Vpb 1969 art. 8bb (1 January 2022)"),
 "nz": ("asiapac/nz", "nzglobal", "Income Tax Act 2007 s. CE 7B (12 May 2017); Sch 1 Part A cl. 4 (39 % from 1 April 2024)"),
 "pl": ("europe/pl", "plglobal", "ustawa o podatku dochodowym od osób prawnych art. 1 ust. 3 (SKA a CIT payer from 1 January 2014)"),
 "sg": ("asiapac/sg", "sgglobal", "Stamp Duties Act 1929 First Schedule Art. 3 (bf) (trustees from 9 May 2022); ITA 1947 s. 37I (YA 2011-2018)"),
 "uk": ("europe/uk", "ukglobal", "FA 2003 s. 45 and FA 2013 Sch. 39 (17 July 2013); FA 2003 Sch. 6B (omitted from 1 June 2024); Companies Act 2006 s. 641 (2A) (4 March 2015); VATA 1994 s. 2 (rate at the tax point); low value consignment relief (to 31 December 2020)"),
 "us": ("americas/us", "usglobal", "rules changed in a later year applied as before (the model's dated rules); R&TC § 17082 (from 2023)"),
 "za": ("R4/za", "zaglobal", "Income Tax Act s. 10 (1) (o) (ii) cap (1 March 2020), s. 7C (1 March 2017), s. 12J (to 30 June 2021)"),
 "zm": ("R4/zm", "zmglobal", "Mines and Minerals Development Act 2008 (norm value from 1 April 2008)"),
}
concept = {"key": "lawAsOf", "record": "scenario", "type": "date", "class": "regime-election", "substitutes_for": None,
           "unit": "ISO date", "read_by": sorted(c.upper() for c in PROV), "subsumes": SUB,
           "path": "lawAsOf (top level of the line; also read on the household or the company)",
           "description": "the date whose law the line is computed under: each rule the model holds in dated form is applied as in force on that date (a rule that commenced later applies as it stood then); absent: the law of the tax year. Rules and commencement dates per country: " + "; ".join(f"{c.upper()}: {p[2]}" for c, p in PROV.items())}
open(os.path.join(X, "tmp/c_law.jsonl"), "w").write(json.dumps(concept, ensure_ascii=False) + "\n")
items = []
for cc, (r, exe, prov) in PROV.items():
    for s in open(os.path.join(X, f"specs/law_{cc}.extra.jsonl")):
        l = json.loads(s)
        if l.get("cxx") == "concept" and l.get("year") == 2025:
            l.pop("cxx")
            items.append({"cc": cc, "region": r, "exe": exe, "concept": "lawAsOf", "provision": prov, "line": l, "strip": ["lawAsOf"]})
open(os.path.join(X, "tmp/ev_law.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))
print(len(items))

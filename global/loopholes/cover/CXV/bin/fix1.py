#!/usr/bin/env python3
"""CXV fixes to cover/CXE/params.json (statute checks, 2026-11-25). Backup: cover/CXV/backup/CXE.params.json.orig"""
import json, os, shutil, copy
C = os.path.expanduser("global/loopholes/cover")
P = f"{C}/CXE/params.json"
os.makedirs(f"{C}/CXV/backup", exist_ok=True)
if not os.path.exists(f"{C}/CXV/backup/CXE.params.json.orig"):
    shutil.copy(P, f"{C}/CXV/backup/CXE.params.json.orig")
p = json.load(open(P))
# FR: art. 238 bis 1: the 20 000 EUR / 5 per mille limit applies to the donations, the credit is 60 % of them
fr = p["FR"]["don"]
fr["creditCapTurnoverBp"] = 30
fr["creditCapAbs"] = 12000
fr["statute"] = ("CGI art. 238 bis 1 (60 % of donations, the donations taken within EUR 20 000 or 5 per mille of turnover "
                 "when higher, so the credit is at most EUR 12 000 or 3 per mille of turnover; 40 % on the part above "
                 "EUR 2 million not modelled; donations not deducted)")
# DE: FZulG s. 3 (5) no. 4: base at most EUR 12 million for expenses after 31 December 2025
de26 = copy.deepcopy(p["DE"]["rd"])
de26["creditBaseCap"] = 12000000
de26["statute"] = "FZulG § 3 (5) Nr. 4 (base at most EUR 12 million for expenses after 31 December 2025), § 4 (1) (25 %; SME increase of 10 points not modelled), § 10 (set off against the tax and paid out)"
p["DE"]["rd"]["statute"] = "FZulG § 3 (5) Nr. 3 (base at most EUR 10 million for expenses after 27 March 2024 and before 1 January 2026), § 4 (1) (25 %; SME increase of 10 points not modelled), § 10 (set off against the tax and paid out)"
p["DE"].setdefault("y2026", {})["rd"] = de26
# UK: s. 455 (2): the dividend upper rate of ITA 2007 s. 8 (2) for the year of the loan: 2026-27 35.75 % (FA 2026)
uk = p["UK"]
uk["loan"]["statute"] = "CTA 2010 s. 455 (2) (tax at the dividend upper rate of ITA 2007 s. 8 (2), 33.75 % for 2025-26, on a loan by a close company to a participator outstanding nine months after the year end; repaid: s. 458)"
uk26 = copy.deepcopy(uk["loan"]); uk26["chargeBp"] = 3575
uk26["statute"] = "CTA 2010 s. 455 (2) with ITA 2007 s. 8 (2) as amended by FA 2026 (dividend upper rate 35.75 % for 2026-27) (tax on a loan by a close company to a participator outstanding nine months after the year end; repaid: s. 458)"
uk.setdefault("y2026", {})["loan"] = uk26
uk["ton"]["statute"] = "FA 2000 Sch. 22 para. 4 (Step One: daily profit per 100 net tons of an operated ship: GBP 0.60 to 1 000; 0.45 to 10 000; 0.30 to 25 000; 0.15 above)"
uk["rd"]["statute"] = "CTA 2009 Part 13 Ch. 1A ss. 1042A-1042G (merged scheme: credit of 20 % of qualifying expenditure, s. 1042G (1) (b); taxable as a receipt, payable)"
# NG: Nigeria Tax Act 2025 s. 163 (5) keeps the donation deduction from 2026
ng = p["NG"]
ng.setdefault("y2026", {})["don"] = {"capProfitBp": 1000, "statute": "Nigeria Tax Act 2025 s. 163 (1), (5) (donations to listed funds and institutions deducted up to 10 % of the profit before tax)"}
# IL: s. 46 (a): credit base the lower of 30 % of taxable income and NIS 10,354,816 (2024-2027); credit at the s. 126 (a) rate 23 %
il = p["IL"]["don"]
il["creditCapAbs"] = 2381607
il["statute"] = ("Income Tax Ordinance s. 46 (a) (companies: credit at the s. 126 (a) rate, 23 %, on donations above NIS 207; "
                 "base at most the lower of 30 % of taxable income and NIS 10,354,816 for 2024-2027, so the credit is at most NIS 2,381,607)")
# NL: art. 28 lid 2: distribution in onderdeel c (eight months); onderdeel a: no Dutch real estate held directly (from 2025)
p["NL"]["reit"]["statute"] = ("Wet Vpb 1969 art. 28 (fiscale beleggingsinstelling: tarief 0 %; lid 2 onderdeel c: de voor uitdeling "
                              "beschikbare winst binnen acht maanden uitgedeeld; onderdeel a: belegt niet in in Nederland gelegen onroerende zaken, condition not modelled)")
json.dump(p, open(P + ".tmp", "w"), ensure_ascii=False, indent=1)
os.replace(P + ".tmp", P)
print("params updated")

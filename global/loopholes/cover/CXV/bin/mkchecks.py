#!/usr/bin/env python3
"""mkchecks.py: write cover/CXV/checks.jsonl (CXE and CXX concept x country rules checked against the statute)."""
import json, os
from collections import Counter
C = os.path.expanduser("global/loopholes/cover")
P = json.load(open(f"{C}/CXE/params.json"))
KEYS = {"div": "participationHeldDays, participationCost (dividends)", "gain": "shareGain", "ip": "ipRegimeIncome, ipNexusBp",
        "ton": "shippingProfit, netTonnage", "grp": "groupLossClaimed, groupStakeBp", "hol": "incentiveYear", "rd": "rdSpend",
        "ring": "ringFencedLoss", "turn": "turnoverRegime", "reit": "distributedBp, entityKind reit", "coop": "patronageRefunds",
        "loan": "shareholderLoans", "don": "charitableDonations"}
H = "held:"  # path under global
SRC = {"NL": H+"europe/nl/law/vpb_g2025.txt", "LU": H+"europe/lu/law/LIR_2025-01-01.txt", "BE": H+"europe/be/law/loi20171225_reforme_isoc_n2017014414.txt",
 "FR": "https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000006069577 (CGI; 403 to automated access) and https://bofip.impots.gouv.fr",
 "DE": "https://www.gesetze-im-internet.de (KStG, EStG, REITG, FZulG; copies in cover/CXV/src/de)", "IT": H+"europe/it/law/tuir917_akn20250701.txt",
 "ES": "https://www.boe.es/buscar/act.php?id=BOE-A-2014-12328 (LIS, cover/CXV/src/es/lis.txt); BOE-A-2002-25039 (Ley 49/2002)",
 "PT": "https://info.portaldasfinancas.gov.pt (CIRC, CFI)", "UK": "https://www.legislation.gov.uk (copies in cover/CXV/src/uk)",
 "IE": "https://www.revenue.ie (TCA 1997 notes for guidance; held europe/ie/law/tca_nfg_part02.txt)", "NO": "https://lovdata.no/dokument/NL/lov/1999-03-26-14",
 "SE": "https://www.riksdagen.se (IL 1999:1229, cover/CXV/src/se/il.txt)", "DK": H+"europe/dk/law/sel_lbk2025_279.txt; https://www.retsinformation.dk (ABL)",
 "FI": "https://www.finlex.fi (EVL 360/1968, 825/1986; cover/CXV/src/fi)", "CH": H+"europe/ch/law/dbg_20250101.txt", "AT": "https://www.ris.bka.gv.at (cover/CXV/src/at)",
 "PL": H+"europe/pl/law/cit_tj2025.txt", "CZ": H+"europe/cz/law/zdp_zneni-20250701.txt", "SK": H+"europe/sk/law/dp_20250101.txt",
 "RO": H+"europe/ro/law/cf_wb20250502.txt", "GR": H+"europe/gr/law/n4223_kodiko_wb20250211.txt", "LT": H+"europe/lt/law/pmi_ed20250101_wb.txt",
 "CY": H+"R5/cy/law/itl_118_2002_as_of_2025-11-09.txt", "MT": H+"europe/mt/law/cap123.txt", "SI": "https://pisrs.si (ZDDPO-2)",
 "TR": H+"R5/tr/law/tr_5520.pdf.txt", "IL": H+"R5/il/law/il_ito.txt", "JP": H+"asiapac/jp/law/egov/hojinzei_2025-07-01.txt, sozeitokubetsu_2025-07-01.txt",
 "KR": H+"asiapac/kr/law/lawgo/법인세법_20260701.txt", "CN": H+"asiapac/cn/law/flk/cit_law_2018.txt, cit_regs_2024.txt",
 "CN-HK": "https://www.elegislation.gov.hk/hk/cap112", "SG": "https://sso.agc.gov.sg/Act/ITA1947", "MY": "https://lom.agc.gov.my (ITA 1967, PIA 1986)",
 "TH": "https://www.rd.go.th (Revenue Code)", "ID": "https://peraturan.bpk.go.id (PP 55/2022, PP 93/2010)", "PH": "https://www.bir.gov.ph (NIRC; RA 9856)",
 "VN": H+"asiapac/vn/law/cit/vn_cit67_2025_ocr.txt", "NG": "https://nass.gov.ng/documents/download/11249 (Nigeria Tax Act 2025, cover/CXV/src/ng); CITA Cap. C21 (firs.gov.ng)",
 "KE": "https://kenyalaw.org (Income Tax Act Cap. 470)", "ZA": "https://www.sars.gov.za (Income Tax Act 58 of 1962)", "BR": "https://www.planalto.gov.br",
 "MX": H+"americas/mx/law/LISR.txt", "AR": H+"americas/ar/law/lig_actualizado.txt", "CO": H+"americas/co/law/et/", "PE": H+"americas/pe/law/lir_capi.txt",
 "CL": "https://www.bcn.cl (Ley 20.241)", "CA": H+"americas/ca/law/I-3.3.txt", "US": "https://www.law.cornell.edu/uscode/text/26/170 (26 U.S.C.)",
 "AU": "https://www.legislation.gov.au (ITAA 1997, ITAA 1936)", "NZ": "https://www.legislation.govt.nz (Income Tax Act 2007)", "IN": "https://incometaxindia.gov.in (Income-tax Act 1961)",
 "UA": H+"europe/ua/law/ptk_wb20250620.txt", "RU": H+"europe/ru/law/nkrf284_legalacts_wb20250814.txt", "AE": H+"R5/ae/law/fdl47-2022_ct_en.txt",
 "GH": "https://gra.gov.gh (Income Tax Act 2015, Act 896)", "EG": H+"R5/eg/law/eg_law_no.91-2005.ocr.txt", "MA": "https://www.tax.gov.ma (CGI)",
 "TW": H+"asiapac/tw/law/moj/", "BG": H+"europe/bg/law/zkpo.txt", "HR": H+"europe/hr/law/nn2023_114_1613_dobit.txt", "RS": H+"europe/rs/law/pdpl.txt"}
T, K = "text", "provision-known"
V = json.load(open(f"{C}/CXV/cxe_verdicts.json"))
Y = {("US", "don", 2026): ("mismatch", T, "IRC s. 170 (b) (2) (A) as amended by P.L. 119-21 s. 70426: from taxable years beginning after 31 Dec 2025 only contributions above 1 % of taxable income are deductible (10 % cap kept). The engine's donation rule has no floor: needs an engine field (REPORT)"),
     ("US", "don", 2025): ("match", T, "s. 170 (b) (2) (A) (ii): 10 % of taxable income"),
     ("NG", "don", 2026): ("fixed", T, "Nigeria Tax Act 2025 s. 163 (1), (5): donations deducted up to 10 % of profit before tax; the 2026 key had dropped the rule")}
rows = []
for cc, p in P.items():
    y26 = p.get("y2026") or {}
    for r in KEYS:
        for yr in (2025, 2026):
            rule = (y26.get(r) if (yr == 2026 and r in y26) else p.get(r))
            if not rule:
                continue
            if (cc, r, yr) in Y:
                st, basis, note = Y[(cc, r, yr)]; src = SRC.get(cc, "")
            else:
                v = V.get(f"{cc}:{r}", ["match", K, ""])
                st, basis, note = v[:3]; src = v[3] if len(v) > 3 else SRC.get(cc, "")
                if st == "fixed" and yr == 2025 and cc in ("DE", "UK") and r in ("rd", "loan") and not (cc == "UK" and r == "rd"):
                    st = "match"  # the 2025 rule was right; the fix is the 2026 key
            rows.append(dict(agent="CXE", concept=r, keys=KEYS[r], country=cc, year=yr, provision=rule.get("statute", ""), source=src,
                             status=st, basis=basis, note=note, params={k: x for k, x in rule.items() if k != "statute"}))
for r in json.load(open(f"{C}/CXV/cxx_verdicts.json")):
    r.setdefault("agent", "CXX"); rows.append(r)
with open(f"{C}/CXV/checks.jsonl", "w") as f:
    for r in rows:
        f.write(json.dumps(r, ensure_ascii=False) + "\n")
print(len(rows), sorted(Counter((r["agent"], r["status"]) for r in rows).items()), sorted(Counter((r["agent"], r["basis"]) for r in rows).items()))

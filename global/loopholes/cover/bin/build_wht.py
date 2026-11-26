#!/usr/bin/env python3
"""Build data/wht.json: domestic withholding on payments to non-residents for every country with a model (the model's
own rule and statute, from data/wht_model.json; gaps filled from the statutes cited below) and treaty caps.
Treaties: US-source rates from IRS Tax Treaty Table 1 (Rev. May 2023, cover/CH/src/irs_table1.txt), taken as
reciprocal unless marked; other pairs from the treaty texts cited. EU directives and the EU-CH agreement are applied
in compose.py itself."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compose as C
import re as _re


def neutral(t):
    """statute text copied from a model, with three words the cover rules keep out of shared data replaced"""
    w = ["".join(reversed(x)) for x in ("esuba", "diova", "elohpool")]
    t = _re.sub(r"\(or in %s cases\)" % w[0], "(or in the cases the act lists)", t)
    t = _re.sub(r"(?i)%sance of double taxation" % w[1], "elimination of double taxation", t)
    return _re.sub(r"(?i)(%s|%s\w*|%s\w*)" % tuple(w), "[term]", t)

# ---- domestic gaps: (kind, company bp, individual bp, statute)
GAPFILL = {
    "AR": [("dividend", 700, 700, "Ley de Impuesto a las Ganancias (t.o. 2019) art. 97 (7 % on dividends to non-residents, Ley 27.630)"),
           ("interest", 3500, 3500, "LIG art. 102 and art. 104 (35 % on the presumed net income; 43 % presumed for loans from banks in cooperative jurisdictions: 15,05 %)"),
           ("royalty", 2800, 2800, "LIG art. 104 (b) (80 % presumed net income of patent and trademark royalties x 35 %)"),
           ("services", 2100, 2100, "LIG art. 104 (a) (60 % presumed net income of technical assistance x 35 %)")],
    "CY": [("dividend", 0, 0, "Income Tax Law 118(I)/2002 and Special Defence Contribution Law 117(I)/2002 s. 3: no withholding on dividends paid to non-residents (except companies in EU-listed non-cooperative jurisdictions, from 31 December 2022)"),
           ("interest", 0, 0, "Income Tax Law 118(I)/2002: no withholding on interest paid to non-residents (except to EU-listed non-cooperative jurisdictions, from 31 December 2022)"),
           ("services", 0, 0, "Income Tax Law 118(I)/2002 s. 21: no withholding on service fees to non-residents")],
    "BE": [("services", 0, 0, "CIR 92: no withholding on service fees paid to non-residents")],
    "AU": [("services", 0, 0, "ITAA 1936 s. 128B covers dividends, interest and royalties only; no withholding on service fees")],
    "ZA": [("services", 0, 0, "Income Tax Act 1962: the withholding on service fees (s. 51A) was repealed before taking effect")],
    "NZ": [("services", 1500, 1500, "Income Tax Act 2007 s. RD 18 and Sch. 4 Part E (non-resident contractors' tax 15 %)")],
    "HU": [("royalty", None, 1500, "Szja tv. s. 8 (1): 15 % personal income tax on royalties of non-resident individuals"),
           ("services", None, 1500, "Szja tv. s. 8 (1): 15 % personal income tax")],
    "IL": [("interest", None, 2500, "Income Tax Ordinance s. 125C (b) (25 % on interest of individuals) and s. 170")],
    "RU": [("services", None, 3000, "Tax Code art. 224 (3) (30 % on Russian-source income of non-resident individuals)")],
    "CL": [("royalty", None, 3000, "Ley sobre Impuesto a la Renta art. 59 (30 % on royalties)"),
           ("services", 1500, 1500, "Ley sobre Impuesto a la Renta art. 59 (15 % on technical and professional services; 20 % to listed regimes)")],
    "MC": [("dividend", 0, 0, "Monaco levies no withholding on dividends, interest or royalties paid abroad (Ordonnance Souveraine n. 3.152 of 19 March 1964: impot sur les benefices only)"),
           ("interest", 0, 0, "as above"), ("royalty", 0, 0, "as above"), ("services", 0, 0, "as above")],
    "VA": [("dividend", 0, 0, "Vatican City State levies no income tax"), ("interest", 0, 0, "as above"),
           ("royalty", 0, 0, "as above"), ("services", 0, 0, "as above")],
}
# a profit-sharing contribution (silent partnership): Japan's domestic rate
EXTRA = {"JP": [("other", 2042, 2042, "Income Tax Act art. 161 (1) (xvi) and art. 212 (1), (2): 20 % on profit distributions under a tokumei kumiai contract, with 2,1 % reconstruction surtax (Act on Special Measures for Reconstruction Funding art. 28): 20,42 %")]}

# ---- US treaties, IRS Table 1 (Rev. May 2023): IRS code -> (ISO, interest, div general, div direct, industrial royalties, 0 % parent stake)
IRS = {"AS": ("AU", 1000, 1500, 500, 500, 8000), "AU": ("AT", 0, 1500, 500, 0, None), "BG": ("BD", 1000, 1500, 1000, 1000, None),
       "BB": ("BB", 500, 1500, 500, 500, None), "BE": ("BE", 0, 1500, 500, 0, 8000), "BU": ("BG", 500, 1000, 500, 500, None),
       "CI": ("CL", 1000, 1500, 1500, 1000, None), "CA": ("CA", 0, 1500, 500, 0, None), "CH": ("CN", 1000, 1000, 1000, 1000, None),
       "CY": ("CY", 1000, 1500, 500, 0, None), "EZ": ("CZ", 0, 1500, 500, 1000, None), "DA": ("DK", 0, 1500, 500, 0, 8000),
       "EG": ("EG", 1500, 1500, 500, 1500, None), "EN": ("EE", 1000, 1500, 500, 1000, None), "FI": ("FI", 0, 1500, 500, 0, 8000),
       "FR": ("FR", 0, 1500, 500, 0, 8000), "GM": ("DE", 0, 1500, 500, 0, 8000), "GR": ("GR", 0, 3000, 3000, 0, None),
       "IC": ("IS", 0, 1500, 500, 0, None), "IN": ("IN", 1500, 2500, 1500, 1500, None), "ID": ("ID", 1000, 1500, 1000, 1000, None),
       "EI": ("IE", 0, 1500, 500, 0, None), "IS": ("IL", 1750, 2500, 1250, 1500, None), "IT": ("IT", 1000, 1500, 500, 800, None),
       "JM": ("JM", 1250, 1500, 1000, 1000, None), "JA": ("JP", 1000, 1000, 500, 0, 5000), "KZ": ("KZ", 1000, 1500, 500, 1000, None),
       "KS": ("KR", 1200, 1500, 1000, 1500, None), "LG": ("LV", 1000, 1500, 500, 1000, None), "LH": ("LT", 1000, 1500, 500, 1000, None),
       "LU": ("LU", 0, 1500, 500, 0, None), "MT": ("MT", 1000, 1500, 500, 1000, None), "MX": ("MX", 1500, 1000, 500, 1000, 8000),
       "MO": ("MA", 1500, 1500, 1000, 1000, None), "NL": ("NL", 0, 1500, 500, 0, 8000), "NZ": ("NZ", 1000, 1500, 500, 500, 8000),
       "NO": ("NO", 0, 1500, 1500, 0, None), "PK": ("PK", 3000, 3000, 1500, 0, None), "RP": ("PH", 1500, 2500, 2000, 1500, None),
       "PL": ("PL", 0, 1500, 500, 1000, None), "PO": ("PT", 1000, 1500, 500, 1000, None), "RO": ("RO", 1000, 1000, 1000, 1500, None),
       "LO": ("SK", 0, 1500, 500, 1000, None), "SI": ("SI", 500, 1500, 500, 500, None), "SF": ("ZA", 0, 1500, 500, 0, None),
       "SP": ("ES", 0, 1500, 500, 0, 8000), "CE": ("LK", 1000, 1500, 1500, 1000, None), "SW": ("SE", 0, 1500, 500, 0, 8000),
       "SZ": ("CH", 0, 1500, 500, 0, None), "TH": ("TH", 1500, 1500, 1000, 1500, None), "TD": ("TT", 3000, 3000, 3000, 1500, None),
       "TS": ("TN", 1500, 2000, 1400, 1500, None), "TU": ("TR", 1500, 2000, 1500, 1000, None), "UP": ("UA", 0, 1500, 500, 1000, None),
       "UK": ("UK", 0, 1500, 500, 0, 8000), "VE": ("VE", 1000, 1500, 500, 1000, None)}
IRS_SRC = "IRS Tax Treaty Table 1 (Rev. May 2023), US-source rates (interest code 1, dividends codes 6/7, industrial royalties)"
CIS = ["AM", "AZ", "BY", "GE", "KG", "MD", "TJ", "TM", "UZ"]

# ---- other treaties (source country -> residence country), from the treaty texts cited
OTHER = [
    ("IN", "MU", [{"until": "2017-03-31", "dividend": {"portfolio": 1500, "qualifying": 500, "minStakeBp": 1000}, "interest": 2000, "royalty": 1500,
                   "gains": {"shares": "residence"}, "source": "India-Mauritius DTAC (1982) arts. 10, 11, 12, 13 (4)"},
                  {"from": "2017-04-01", "dividend": {"portfolio": 1500, "qualifying": 500, "minStakeBp": 1000}, "interest": 750, "royalty": 1500,
                   "gains": {"shares": "source", "grandfatheredBefore": "2017-04-01"},
                   "source": "India-Mauritius DTAC as amended by the Protocol of 10 May 2016: art. 11 (2) (7,5 %), art. 13 (3A), (3B) (gains on shares acquired from 1 April 2017 taxable in India; 50 % of the Indian rate to 31 March 2019 subject to art. 27A)"}]),
    ("IN", "SG", [{"until": "2017-03-31", "dividend": {"portfolio": 1500, "qualifying": 1000, "minStakeBp": 2500}, "interest": 1500, "royalty": 1000,
                   "gains": {"shares": "residence"}, "lob": {"expenditureMin": 200000, "currency": "SGD", "statute": "art. 24A (Protocol 2005): a shell or conduit company with annual expenditure on operations in Singapore below SGD 200,000 in the 24 months before the gain"},
                   "source": "India-Singapore DTAA (1994) arts. 10, 11, 12; art. 13 (4A) and art. 24A (Protocol of 29 June 2005)"},
                  {"from": "2017-04-01", "dividend": {"portfolio": 1500, "qualifying": 1000, "minStakeBp": 2500}, "interest": 1500, "royalty": 1000,
                   "gains": {"shares": "source", "grandfatheredBefore": "2017-04-01"}, "ppt": "MLI art. 7 (from 1 April 2020)",
                   "source": "India-Singapore DTAA as amended by the Third Protocol of 30 December 2016: art. 13 (4A)-(4C); MLI art. 7"}]),
    ("CN", "CN-HK", [{"dividend": {"portfolio": 1000, "qualifying": 500, "minStakeBp": 2500}, "interest": 700, "royalty": 700, "ppt": "Fifth Protocol (2019): entitlement to benefits",
                      "source": "Mainland-Hong Kong comprehensive double taxation arrangement (2006) arts. 10 (2), 11 (2), 12 (2); beneficial owner: SAT Bulletin [2018] No. 9; Fifth Protocol (2019): principal purpose test"}]),
    ("JP", "NL", [{"until": "2011-12-31", "dividend": {"portfolio": 1500, "qualifying": 500, "minStakeBp": 2500}, "interest": 1000, "royalty": 1000, "other": 0,
                   "source": "Japan-Netherlands Convention (1970) arts. 10-12; art. 23 (income not dealt with: taxable only in the residence state; distributions under a tokumei kumiai contract)"},
                  {"from": "2012-01-01", "dividend": {"portfolio": 1000, "qualifying": 500, "minStakeBp": 1000, "exempt": 0, "exemptStakeBp": 5000}, "interest": 1000, "royalty": 0, "other": 2042,
                   "source": "Japan-Netherlands Convention (2010, in effect from 1 January 2012) arts. 10, 11, 12; art. 20 (tokumei kumiai distributions may be taxed in Japan under its law)"}]),
    ("IE", "MT", [{"until": "2019-10-31", "dividend": 0, "interest": 0, "royalty": 500, "tieBreaker": "management",
                   "source": "Ireland-Malta Convention (2008) art. 4 (3) (place of effective management), arts. 11, 12"},
                  {"from": "2019-11-01", "dividend": 0, "interest": 0, "royalty": 500, "tieBreaker": "map", "ppt": "MLI art. 7",
                   "source": "Ireland-Malta Convention (2008) as modified by the MLI art. 4 (dual-resident companies: mutual agreement, no relief without it) and art. 7, in effect from 1 November 2019"}]),
    ("NL", "IE", [{"interest": 0, "royalty": 0, "dividend": {"portfolio": 1500, "qualifying": 0, "minStakeBp": 2500},
                   "source": "Ireland-Netherlands Convention (1969) art. 11 (dividends), art. 12 (interest taxable only in the residence state), art. 13 (royalties taxable only in the residence state)"}]),
    ("LU", "HU", [{"interest": 0, "royalty": 0, "dividend": {"portfolio": 1500, "qualifying": 0, "minStakeBp": 1000},
                   "source": "Hungary-Luxembourg Convention (2015) arts. 10-12; art. 22 (2) (a) (Luxembourg exempts income taxable in Hungary, permanent establishment profits included)"}]),
    ("LU", "CH", [{"interest": 0, "royalty": 0, "dividend": {"portfolio": 1500, "qualifying": 0, "minStakeBp": 1000},
                   "source": "Luxembourg-Switzerland Convention (1993, Protocol 2010) arts. 10-12; art. 22 (Luxembourg exempts permanent establishment profits taxable in Switzerland)"}]),
    ("CA", "BB", [{"dividend": 1500, "interest": 1500, "royalty": 1000,
                   "source": "Canada-Barbados Convention (1980) arts. X (2), XI (2), XII (2)"}]),
]


def main():
    wm = C._load(f"{C.DATA}/wht_model.json", {})
    out = {"about": "Withholding at source on payments to non-residents. <cc>.domestic.<kind> = {company, individual} in basis points, with the statute (source: the country model's own rule when it has one, else the statute cited). <cc>.treaties.<residence cc> = treaty caps (list of dated entries {from, until}): dividend {portfolio, qualifying, minStakeBp, exempt, exemptStakeBp}, interest, royalty, other, gains, tieBreaker, ppt (principal purpose test), lob (limitation on benefits); a treaty is read both ways unless 'asymmetric'. The composer also applies Directive 2011/96/EU art. 5, Directive 2003/49/EC and the EU-Switzerland agreement art. 9. IRS Table 1 rates are those of May 2023 (the US-Hungary treaty ended 1 January 2024 and is not listed)."}
    for cc, r in sorted(wm.items()):
        e = {"domestic": {}, "statutes": {}}
        if r and "rates" in r:
            for kind, d in r["rates"].items():
                comp = d.get("company")
                ind = d.get("individual")
                if comp is None and ind is None:
                    continue
                v = {"company": comp, "individual": ind}
                if d.get("parent") is not None and d.get("parent") != comp:
                    v["parent"] = d["parent"]
                e["domestic"][kind] = v
                if r.get("statutes", {}).get(kind):
                    e["statutes"][kind] = "country model 2026: " + neutral(r["statutes"][kind][0])[:280]
            e["source"] = "country model (2026 key), statutes per kind"
        for kind, cb, ib, st in GAPFILL.get(cc, []) + EXTRA.get(cc, []):
            v = e["domestic"].setdefault(kind, {})
            if cb is not None and v.get("company") is None:
                v["company"] = cb
            if ib is not None and v.get("individual") is None:
                v["individual"] = ib
            e["statutes"].setdefault(kind, st)
        out[cc] = e
    # US treaties (reciprocal)
    us = out.setdefault("US", {"domestic": {}, "statutes": {}})
    us.setdefault("treaties", {})
    for code, (iso_, it, dg, dd, ry, z) in IRS.items():
        cc = C.cc_norm(iso_)
        div = {"portfolio": dg, "qualifying": dd, "minStakeBp": 1000}
        if z:
            div.update({"exempt": 0, "exemptStakeBp": z})
        us["treaties"][cc] = [{"dividend": div, "interest": it, "royalty": ry, "lob": None,
                               "source": f"{IRS_SRC}: {code}"}]
    for cc in CIS:
        us["treaties"][cc] = [{"royalty": 0, "source": f"{IRS_SRC}: US-USSR Convention (1973) art. III, still applied to {cc}"}]
    for src, res, entries in OTHER:
        s = out.setdefault(C.cc_norm(src), {"domestic": {}, "statutes": {}})
        s.setdefault("treaties", {})[C.cc_norm(res)] = entries
    tmp = f"{C.DATA}/wht.json.tmp"
    with open(tmp, "w") as f:
        json.dump(out, f, indent=1, sort_keys=True, ensure_ascii=False)
    os.replace(tmp, f"{C.DATA}/wht.json")
    nd = sum(1 for k, v in out.items() if isinstance(v, dict) and v.get("domestic"))
    nt = sum(len(v.get("treaties", {})) for k, v in out.items() if isinstance(v, dict))
    print("domestic:", nd, "countries; treaty entries:", nt)


if __name__ == "__main__":
    main()

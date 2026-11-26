#!/usr/bin/env python3
"""Add residence tests (company and individual) for countries not yet in cover/data/residence.json; existing entries
are kept unchanged. Run under flock cover/data/.lock."""
import json, os, shutil, datetime
P = os.path.expanduser("global/loopholes/cover/data/residence.json")
INC, MAN, BOTH = ["incorporation"], ["management"], ["incorporation", "management"]
NEW = {
 "SE": {"company": [{"test": INC, "statute": "Inkomstskattelagen 6 kap. 3 § (a Swedish legal person: registered in Sweden; no management test)"}],
        "individual": {"days": 183, "home": True, "statute": "Inkomstskattelagen 3 kap. 3 § (bosatt i Sverige, or stadigvarande vistelse: six months)"}},
 "BR": {"company": [{"test": INC, "statute": "Decreto 9.580/2018 (RIR) art. 159 (legal persons domiciled in Brazil: incorporated under Brazilian law)"}],
        "individual": {"days": 184, "statute": "Lei 9.718/1998 art. 12; IN SRF 208/2002 art. 2 (presence for more than 183 days in 12 months)"}},
 "PH": {"company": [{"test": INC, "statute": "NIRC s. 22 (C) (domestic corporation: created or organized in the Philippines)"}]},
 "FI": {"company": [{"until": "2020-12-31", "test": INC, "statute": "Tuloverolaki 9 § (domestic corporation) before the 2021 amendment"},
                    {"from": "2021-01-01", "test": BOTH, "statute": "Tuloverolaki 9 § 2 mom. (Laki 1238/2020: a foreign entity effectively managed in Finland is resident from 1 January 2021)"}],
        "individual": {"days": 183, "home": True, "statute": "Tuloverolaki 11 § (main abode and home in Finland, or a continuous stay of more than six months)"}},
 "RU": {"company": [{"until": "2014-12-31", "test": INC, "statute": "NK RF art. 246 (Russian organisations) before Federal Law 376-FZ"},
                    {"from": "2015-01-01", "test": BOTH, "statute": "NK RF art. 246.2 (Federal Law 376-FZ of 24 November 2014: foreign organisations managed from Russia are resident)"}],
        "individual": {"days": 183, "statute": "NK RF art. 207 (2) (at least 183 days in 12 consecutive months)"}},
 "MY": {"company": [{"test": MAN, "statute": "Income Tax Act 1967 s. 8 (1) (b) (management and control exercised in Malaysia)"}],
        "individual": {"days": 182, "statute": "Income Tax Act 1967 s. 7 (1) (a) (182 days in the basis year)"}},
 "MX": {"company": [{"test": MAN, "statute": "Código Fiscal de la Federación art. 9 fr. II (principal administration of the business or seat of effective management in Mexico)"}],
        "individual": {"days": 9999, "home": True, "statute": "Código Fiscal de la Federación art. 9 fr. I (casa habitación in Mexico; centre of vital interests; no day test)"}},
 "CL": {"company": [{"test": INC, "statute": "Ley sobre Impuesto a la Renta art. 8 N° 8 and art. 41 (companies constituted in Chile)"}]},
 "AR": {"company": [{"test": INC, "statute": "Ley de Impuesto a las Ganancias (t.o. 2019) art. 73 (companies constituted in the country)"}]},
 "CA": {"individual": {"days": 183, "home": True, "statute": "ITA s. 250 (1) (a) (sojourning 183 days: deemed resident); common-law residence (ties to Canada)"}},
 "NZ": {"individual": {"days": 184, "home": True, "statute": "Income Tax Act 2007 s. YD 1 (2), (3) (permanent place of abode; more than 183 days in 12 months)"}},
 "ES": {"company": [{"test": BOTH, "statute": "Ley 27/2014 (LIS) art. 8.1 (incorporated under Spanish law, registered office or effective management in Spain)"}],
        "individual": {"days": 184, "home": True, "statute": "LIRPF art. 9.1 (more than 183 days in the calendar year, or the main centre of economic interests in Spain)"}},
 "IT": {"company": [{"test": BOTH, "statute": "TUIR art. 73 c. 3 (as amended by D.Lgs. 209/2023: legal seat, place of effective management or main business in Italy for most of the tax period)"}],
        "individual": {"days": 183, "home": True, "statute": "TUIR art. 2 c. 2 (as amended by D.Lgs. 209/2023: domicile, residence or physical presence in Italy for most of the tax period)"}},
 "PT": {"company": [{"test": BOTH, "statute": "CIRC art. 2.º n.º 3 (registered seat or place of effective management in Portugal)"}],
        "individual": {"days": 184, "home": True, "statute": "CIRS art. 16.º n.º 1 (more than 183 days in 12 months, or a dwelling held as habitual residence)"}},
 "AT": {"individual": {"days": 183, "home": True, "statute": "BAO § 26 (Wohnsitz; gewöhnlicher Aufenthalt over six months); EStG § 1 Abs. 2"}},
 "NL": {"individual": {"days": 9999, "home": True, "statute": "Algemene wet inzake rijksbelastingen art. 4 (residence by the circumstances: a permanent home and ties; no day test)"}},
 "BE": {"individual": {"days": 9999, "home": True, "statute": "CIR 92 art. 2 § 1 1° (domicile or seat of wealth in Belgium; no day test)"}},
 "KR": {"individual": {"days": 183, "home": True, "statute": "소득세법 1조의2 1항 1호 (domicile, or residence of 183 days or more)"}},
 "IN": {"individual": {"days": 182, "statute": "Income-tax Act s. 6 (1) (a) (182 days in the previous year)"}},
 "ID": {"individual": {"days": 184, "statute": "UU PPh art. 2 (3) (a) (more than 183 days in 12 months)"}},
 "IL": {"individual": {"days": 183, "home": True, "statute": "Income Tax Ordinance s. 1 'resident' (centre of life in Israel; presumption of 183 days in the tax year)"}},
 "TR": {"individual": {"days": 184, "home": True, "statute": "Gelir Vergisi Kanunu art. 4 (domicile in Turkey, or a continuous stay of more than six months in a calendar year)"}},
 "PL": {"individual": {"days": 184, "home": True, "statute": "Ustawa o PIT art. 3 ust. 1a (centre of personal or economic interests, or more than 183 days in a tax year)"}},
 "CZ": {"individual": {"days": 183, "home": True, "statute": "Zákon o daních z příjmů § 2 odst. 4 (domicile, or at least 183 days in the calendar year)"}},
 "DK": {"individual": {"days": 183, "home": True, "statute": "Kildeskatteloven § 1 stk. 1 nr. 1-2 (residence in Denmark, or a stay of at least six months)"}},
}
R = json.load(open(P))
added = []
for cc, v in NEW.items():
    if cc in R:
        e = R[cc]
        for part in ("company", "individual"):
            if part in v and part not in e:
                e[part] = v[part]
                added.append(f"{cc}.{part}")
        continue
    R[cc] = v
    added.append(cc)
shutil.copy2(P, P + ".preCXX." + datetime.datetime.now().strftime("%Y%m%d%H%M%S"))
open(P, "w").write(json.dumps(R, indent=1, ensure_ascii=False))
print("added", added)

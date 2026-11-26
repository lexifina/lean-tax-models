#!/usr/bin/env python3
"""Add treaty caps from the HMRC Double Taxation Relief Manual treaty summaries (data/hmrc_dt.json) to
cover/data/wht.json as <partner>.treaties.UK (source = the partner, recipient resident in the UK; asymmetric: the table
gives the rates the partner may charge). Existing entries are kept unchanged. Run under flock cover/data/.lock.
usage: hmrc_import.py [--dry]"""
import json, os, re, sys, shutil, datetime

C = os.path.expanduser("global/loopholes/cover")
SRC = os.path.join(C, "CXX/data/hmrc_dt.json")
WHT = os.path.join(C, "data/wht.json")
NAMES = {
 "Albania": "AL", "Algeria": "DZ", "Andorra": "AD", "Antigua and Barbuda": "AG", "Argentina": "AR", "Armenia": "AM",
 "Australia": "AU", "Austria": "AT", "Azerbaijan": "AZ", "Bahrain": "BH", "Bangladesh": "BD", "Barbados": "BB",
 "Belarus": "BY", "Belgium": "BE", "Belize": "BZ", "Bolivia": "BO", "Bosnia-Herzegovina": "BA", "Botswana": "BW",
 "Brazil": "BR", "Brunei": "BN", "Bulgaria": "BG", "Burma (Myanmar)": "MM", "Myanmar": "MM", "Canada": "CA",
 "Cayman Islands": "KY", "Chile": "CL", "China": "CN", "Colombia": "CO", "Croatia": "HR", "Cyprus": "CY",
 "Czech Republic": "CZ", "Denmark": "DK", "Ecuador": "EC", "Egypt": "EG", "Estonia": "EE", "Ethiopia": "ET",
 "Falkland Islands": "FK", "Faroes": "FO", "Faroe Islands": "FO", "Fiji": "FJ", "Finland": "FI", "France": "FR",
 "Gambia": "GM", "Gambia, the": "GM", "Georgia": "GE", "Germany, Federal Republic of": "DE", "Ghana": "GH",
 "Gibraltar": "GI", "Greece": "GR", "Grenada": "GD", "Guernsey": "GG", "Guyana": "GY", "Hong Kong": "CN-HK",
 "Hungary": "HU", "Iceland": "IS", "India": "IN", "Indonesia": "ID", "Ireland": "IE", "Isle of Man": "IM",
 "Israel": "IL", "Italy": "IT", "Ivory Coast": "CI", "Jamaica": "JM", "Japan": "JP", "Jersey": "JE", "Jordan": "JO",
 "Kazakhstan": "KZ", "Kenya": "KE", "Kiribati": "KI", "Kosovo": "XK", "Kuwait": "KW", "Kyrgyzstan": "KG",
 "Latvia": "LV", "Lesotho": "LS", "Libya": "LY", "Liechtenstein": "LI", "Lithuania": "LT", "Luxembourg": "LU",
 "Macedonia": "MK", "Malawi": "MW", "Malaysia": "MY", "Malta": "MT", "Mauritius": "MU", "Mexico": "MX",
 "Moldova": "MD", "Mongolia": "MN", "Montenegro": "ME", "Montserrat": "MS", "Morocco": "MA", "Namibia": "NA",
 "Netherlands": "NL", "New Zealand": "NZ", "Nigeria": "NG", "Norway": "NO", "Oman": "OM", "Pakistan": "PK",
 "Panama": "PA", "Papua New Guinea": "PG", "Peru": "PE", "Philippines": "PH", "Poland": "PL", "Portugal": "PT",
 "Qatar": "QA", "Romania": "RO", "Russia": "RU", "Saudi Arabia": "SA", "San Marino": "SM", "Senegal": "SN",
 "Serbia": "RS", "Sierra Leone": "SL", "Singapore": "SG", "Slovak Republic": "SK", "Slovenia": "SI",
 "Solomon Islands": "SB", "South Africa": "ZA", "South Korea": "KR", "Spain": "ES", "Sri Lanka": "LK",
 "St Christopher (St Kitts) and Nevis": "KN", "Sudan": "SD", "Swaziland": "SZ", "Sweden": "SE", "Switzerland": "CH",
 "Taiwan": "TW", "Tajikistan": "TJ", "Thailand": "TH", "Trinidad and Tobago": "TT", "Tunisia": "TN", "Turkey": "TR",
 "Turkmenistan": "TM", "Tuvalu": "TV", "Uganda": "UG", "Ukraine": "UA", "United Arab Emirates": "AE",
 "United States of America": "US", "Uruguay": "UY", "Uzbekistan": "UZ", "Venezuela": "VE", "Vietnam": "VN",
 "Virgin Islands (British)": "VG", "Zambia": "ZM", "Zimbabwe": "ZW", "Cameroon, United Republic of": "CM",
 "Congo (Democratic republic of the)": "CD", "Costa Rica": "CR", "Mozambique": "MZ", "Rwanda": "RW", "Tanzania": "TZ",
}


def clean_name(n):
    n = re.sub(r"^(Double Taxation (Relief )?Manual|Double taxation relief manual|Double Taxation relief Manual|Guidance by country)\s*:\s*", "", n, flags=re.I)
    return n.strip()


def rate(text):
    """the cap in bp from a cell: 'Nil'/'Exempt'/'0%' -> 0; several rates -> the highest (the general cap); None when no rate"""
    text = re.sub(r"(\d) (\d)", r"\1\2", text)
    t = text.lower()
    if "no limit" in t:
        return None
    if re.match(r"^\s*(nil|exempt|0\s*%\s*$|0\s*%\s*\()", t):
        return 0
    ps = [float(x) for x in re.findall(r"(\d+(?:\.\d+)?)\s*%", text)]
    if not ps:
        if "nil" in t or "exempt" in t or "not taxable" in t or "taxable only in the uk" in t:
            return 0
        return None
    return int(round(max(ps) * 100))


def stake(text):
    pc = r"(\d+(?:\.\d+)?)\s*(?:%|per\s*cent)"
    m = (re.search(r"(?:at least|not less than|more than|minimum of)\s+" + pc, text) or re.search(pc + r" or more", text)
         or re.search(pc, text))
    return int(round(float(m.group(1)) * 100)) if m else None


def parse(rows):
    r = {}
    for row in rows:
        if len(row) < 2:
            continue
        s, v = row[0].lower(), row[1]
        if s.startswith("portfolio dividends"):
            r["portfolio"] = rate(v)
        elif s.startswith("dividends on direct investments"):
            r["qualifying"] = rate(v)
        elif s.startswith("conditions for lower rate on dividends"):
            r["stake"] = stake(v)
            r["cond"] = v
        elif s in ("interest", "interests") or s.startswith("other interest"):
            r["interest"] = rate(v)
        elif s.startswith("royalties"):
            r["royalty"] = rate(v)
    return r


src = json.load(open(SRC))
W = json.load(open(WHT))
added, kept, skipped = [], [], []
for name, v in sorted(src.items()):
    cc = NAMES.get(clean_name(name))
    if not cc:
        skipped.append(f"{name}: no code")
        continue
    p = parse(v["rows"])
    if cc not in W:
        skipped.append(f"{name}: {cc} not in wht.json")
        continue
    t = W[cc].setdefault("treaties", {})
    if "UK" in t or cc in (W.get("UK", {}).get("treaties") or {}):
        kept.append(cc)
        continue
    e = {}
    if p.get("portfolio") is not None:
        d = {"portfolio": p["portfolio"]}
        q = p.get("qualifying")
        if q is not None and q != p["portfolio"]:
            d["qualifying"] = q
            d["minStakeBp"] = p.get("stake") or 1000
        e["dividend"] = d
    for k in ("interest", "royalty"):
        if p.get(k) is not None:
            e[k] = p[k]
    if not e:
        skipped.append(f"{name}: no rate parsed")
        continue
    sec = v.get("section") or ""
    e["source"] = (f"HMRC Double Taxation Relief Manual {sec} ({clean_name(name)}: treaty summary, updated {str(v.get('updated'))[:10]}): "
                   f"the rates {clean_name(name)} may charge under the treaty on income beneficially owned by UK residents; "
                   "several rates in a cell: the highest (the general cap)")
    e["asymmetric"] = True
    t["UK"] = [e]
    added.append(cc)
print("added", len(added), " ".join(added))
print("kept (existing)", " ".join(kept))
print("skipped", skipped)
if "--dry" not in sys.argv:
    bak = WHT + ".preCXX." + datetime.datetime.now().strftime("%Y%m%d%H%M%S")
    shutil.copy2(WHT, bak)
    open(WHT, "w").write(json.dumps(W, indent=1, ensure_ascii=False))
    print("written; backup", bak)

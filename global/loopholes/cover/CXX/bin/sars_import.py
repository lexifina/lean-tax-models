#!/usr/bin/env python3
"""SARS 'Dividends Tax: Summary of withholding tax rates per South African DTAs' (version 9, June 2023; Africa and rest
of the world, pdftotext -layout) -> cover/data/wht.json ZA.treaties.<cc>.dividend (source ZA, asymmetric): portfolio =
the rate for other beneficial owners, qualifying = the lowest rate with a minimum holding (its percentage). Existing
entries (either direction) are kept; an existing ZA.treaties.<cc> without a dividend gets none added. Run under flock
cover/data/.lock.  usage: sars_import.py [--dry]"""
import json, os, re, sys, shutil, datetime
C = os.path.expanduser("global/loopholes/cover")
R = os.path.join(C, "CXX/data/raw")
src = open(os.path.join(os.path.dirname(__file__), "hmrc_import.py")).read()
NAMES = eval(src.split("NAMES = ")[1].split("\n}\n")[0] + "\n}")
NAMES.update({"Noway": "NO", "Slovak Replublic": "SK", "Germany": "DE", "Korea": "KR", "Russian Federation": "RU", "Russia": "RU", "Hong Kong": "CN-HK",
              "United Kingdom": "UK", "United States": "US", "United States of America": "US", "Netherlands": "NL",
              "New Zealand": "NZ", "Mauritius": "MU", "Seychelles": "SC", "Democratic Republic of Congo": "CD",
              "Congo": "CD", "Cameroon": "CM", "Eswatini": "SZ", "Swaziland": "SZ", "Grenada": "GD", "Qatar": "QA",
              "Kuwait": "KW", "Oman": "OM", "Saudi Arabia": "SA", "Iran": "IR", "Tanzania": "TZ", "Rwanda": "RW",
              "Mozambique": "MZ", "Namibia": "NA", "Nigeria": "NG", "Malawi": "MW", "Uganda": "UG", "Zimbabwe": "ZW",
              "Lesotho": "LS", "Botswana": "BW", "Ghana": "GH", "Kenya": "KE", "Ethiopia": "ET", "Algeria": "DZ",
              "Tunisia": "TN", "Egypt": "EG", "Morocco": "MA", "Sierra Leone": "SL", "Zambia": "ZM", "Sudan": "SD",
              "Czech Republic": "CZ", "Slovak Republic": "SK", "Taiwan": "TW", "Cyprus": "CY", "Malta": "MT",
              "Luxembourg": "LU", "Ireland": "IE", "Israel": "IL", "Singapore": "SG", "Malaysia": "MY", "Thailand": "TH",
              "Pakistan": "PK", "Sri Lanka": "LK", "Indonesia": "ID", "India": "IN", "China": "CN", "Japan": "JP",
              "Mexico": "MX", "Chile": "CL", "Brazil": "BR", "Canada": "CA", "Australia": "AU", "Austria": "AT",
              "Belarus": "BY", "Belgium": "BE", "Bulgaria": "BG", "Croatia": "HR", "Denmark": "DK", "Finland": "FI",
              "France": "FR", "Greece": "GR", "Hungary": "HU", "Iceland": "IS", "Italy": "IT", "Norway": "NO",
              "Poland": "PL", "Portugal": "PT", "Romania": "RO", "Spain": "ES", "Sweden": "SE", "Switzerland": "CH",
              "Turkey": "TR", "Ukraine": "UA", "Swiss Confederation": "CH", "Kingdom of the Netherlands": "NL"})
out = {}
for fn, part in (("sars_row.txt", "rest of the world"), ("sars_af.txt", "Africa")):
    t = open(os.path.join(R, fn), encoding="utf-8", errors="replace").read()
    starts = list(re.finditer(r"^\s*(\d{1,3})\s+([A-Z][A-Za-z ,.'()-]+?)\s{2,}(\d{2}-\w{3}-\d{2})", t, re.M))
    for k, m in enumerate(starts):
        block = t[m.start(): starts[k + 1].start() if k + 1 < len(starts) else len(t)]
        name = re.sub(r"\s*\(.*$", "", m.group(2)).strip()
        cc = NAMES.get(name)
        # rate column entries: a percentage followed by the requirement text on the same line
        pairs = re.findall(r"(?:^|\s{2,})(\d+(?:\.\d+)?)%\s{2,}(?:SA:\s*)?([A-Z][^\n]{0,60})", block, re.M)
        rates = [(int(round(float(r) * 100)), req.strip()) for r, req in pairs]
        if not rates:
            continue
        others = [r for r, req in rates if req.lower().startswith("other") or "all other" in req.lower() or req.lower().startswith("any")]
        qual = [(r, req) for r, req in rates if req.lower().startswith("minimum holding")]
        stake = None
        if qual:
            qr, qreq = min(qual)
            mm = re.search(r"(\d+(?:\.\d+)?)%", qreq)
            stake = int(round(float(mm.group(1)) * 100)) if mm else None
        out[name] = {"cc": cc, "date": m.group(3), "portfolio": max(others) if others else max(r for r, _ in rates),
                     "qualifying": min(qual)[0] if qual else None, "minStakeBp": stake, "rates": rates, "part": part}
W = json.load(open(os.path.join(C, "data/wht.json")))
tz = W["ZA"].setdefault("treaties", {})
added, kept, skipped = [], [], []
for name, v in sorted(out.items()):
    cc = v["cc"]
    if not cc or cc not in W:
        skipped.append(name)
        continue
    if cc in tz or "ZA" in (W.get(cc, {}).get("treaties") or {}):
        kept.append(cc)
        continue
    d = {"portfolio": v["portfolio"]}
    if v["qualifying"] is not None and v["qualifying"] != v["portfolio"] and v["minStakeBp"]:
        d["qualifying"] = v["qualifying"]
        d["minStakeBp"] = v["minStakeBp"]
    tz[cc] = [{"dividend": d, "asymmetric": True,
               "source": f"SARS, Dividends Tax: summary of withholding tax rates per South African DTAs in force (version 9, June 2023, {v['part']}): {name}, DTA in force {v['date']}, art. 10 (2)"}]
    added.append(f"{cc}:{d}")
print("parsed", len(out))
print("added", len(added))
for a in added:
    print("  ", a)
print("kept", kept)
print("skipped", skipped)
if "--dry" not in sys.argv:
    P = os.path.join(C, "data/wht.json")
    shutil.copy2(P, P + ".preCXX." + datetime.datetime.now().strftime("%Y%m%d%H%M%S"))
    open(P, "w").write(json.dumps(W, indent=1, ensure_ascii=False))
    print("written")

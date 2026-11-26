#!/usr/bin/env python3
"""Inland Revenue (NZ) 'NRWT rates for DTA countries' (data/raw/ird_nrwt.html) -> cover/data/wht.json NZ.treaties.<cc>
(source NZ; asymmetric). Dividends: the highest rate listed (the portfolio cap; the lower rates need holdings the table
does not state, not added); interest: the highest of the two interest columns; royalties: the royalty column. Existing
entries (either direction) kept. Run under flock cover/data/.lock."""
import json, os, re, html, sys, shutil, datetime
sys.path.insert(0, os.path.dirname(__file__))
C = os.path.expanduser("global/loopholes/cover")
src = open(os.path.join(C, "CXX/data/raw/ird_nrwt.html"), encoding="utf-8", errors="replace").read()
exec(open(os.path.join(os.path.dirname(__file__), "hmrc_import.py")).read().split("def clean_name")[0].split("NAMES = ")[0])
NAMES = eval(open(os.path.join(os.path.dirname(__file__), "hmrc_import.py")).read().split("NAMES = ")[1].split("\n}\n")[0] + "\n}")
NAMES.update({"Germany": "DE", "Korea, Republic of": "KR", "Korea": "KR", "Republic of Korea": "KR", "Russian Federation": "RU", "Hong Kong": "CN-HK", "Taiwan": "TW",
              "United States": "US", "United Kingdom": "UK", "Czech Republic": "CZ", "Viet Nam": "VN", "Vietnam": "VN",
              "Samoa": "WS", "Papua New Guinea": "PG", "Turkey": "TR", "Türkiye": "TR"})


def mx(cell):
    ps = [float(x) for x in re.findall(r"(\d+(?:\.\d+)?)", re.sub(r"\([^)]*\)", "", cell))]
    return int(round(max(ps) * 100)) if ps else None


W = json.load(open(os.path.join(C, "data/wht.json")))
t = W["NZ"].setdefault("treaties", {})
added, kept, skipped = [], [], []
for r in re.findall(r"<tr[^>]*>(.*?)</tr>", src, re.S)[1:]:
    c = [re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", x))).strip() for x in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", r, re.S)]
    if len(c) < 5:
        continue
    name = re.sub(r"\s*\(.*\)$", "", c[0]).strip()
    cc = NAMES.get(name)
    if not cc:
        skipped.append(c[0])
        continue
    if cc in t or "NZ" in (W.get(cc, {}).get("treaties") or {}):
        kept.append(cc)
        continue
    e = {}
    d = mx(c[3])
    if d is not None:
        e["dividend"] = {"portfolio": d}
    i = [x for x in (mx(c[1]), mx(c[2])) if x is not None]
    if i:
        e["interest"] = max(i)
    ro = mx(c[4])
    if ro is not None:
        e["royalty"] = ro
    e["source"] = (f"Inland Revenue (NZ), NRWT rates for DTA countries ({c[0]}: interest {c[1]} / {c[2]}, dividends {c[3]}, royalty {c[4]}); "
                   "dividends: the highest rate (portfolio), the lower rates for holdings not added")
    e["asymmetric"] = True
    t[cc] = [e]
    added.append(cc)
print("added", len(added), " ".join(added))
print("kept", " ".join(kept))
print("skipped", skipped)
if "--dry" not in sys.argv:
    P = os.path.join(C, "data/wht.json")
    shutil.copy2(P, P + ".preCXX." + datetime.datetime.now().strftime("%Y%m%d%H%M%S"))
    open(P, "w").write(json.dumps(W, indent=1, ensure_ascii=False))
    print("written")

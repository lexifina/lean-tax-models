#!/usr/bin/env python3
"""HMRC Double Taxation Relief Manual (gov.uk content API): every 'Treaty summary' page -> the partner state's treaty
caps on dividends, interest and royalties beneficially owned by UK residents. Writes cover/CXX/data/hmrc_dt.json
(raw rows and parsed rates, page path and update date). 1 request a second."""
import json, os, re, time, urllib.request, html

BASE = "https://www.gov.uk/api/content"
OUT = os.path.expanduser("global/loopholes/cover/CXX/data/hmrc_dt.json")
os.makedirs(os.path.dirname(OUT), exist_ok=True)


def get(path):
    for k in range(3):
        try:
            req = urllib.request.Request(BASE + path, headers={"User-Agent": "cmp20-statute-research"})
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.loads(r.read().decode())
        except Exception as e:
            err = e
            time.sleep(15)
    print("fail", path, err)
    return None


def children(j):
    out = []
    for g in (j.get("details") or {}).get("child_section_groups") or []:
        for s in g.get("child_sections") or []:
            out.append((s.get("section_id"), s.get("title"), s.get("base_path")))
    return out


root = get("/hmrc-internal-manuals/double-taxation-relief/dt2140pp")
todo = children(root)
pages = []
seen = set()
while todo:
    sid, title, path = todo.pop(0)
    if not path or path in seen:
        continue
    seen.add(path)
    t = (title or "").lower()
    # descend only into the guidance-by-country tree and country sections
    if "treaty summary" in t:
        pages.append((sid, title, path))
        continue
    if not t.endswith("contents"):
        continue
    time.sleep(2)
    j = get(path)
    if j is None:
        continue
    kids = children(j)
    if kids:
        todo.extend(kids)
print("summaries:", len(pages))


def cells(body):
    rows = []
    for tr in re.findall(r"<tr>(.*?)</tr>", body, re.S):
        tds = [html.unescape(re.sub(r"<[^>]+>", " ", c)).strip() for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", tr, re.S)]
        tds = [re.sub(r"\s+", " ", c) for c in tds]
        if tds:
            rows.append(tds)
    return rows


res = json.load(open(OUT)) if os.path.exists(OUT) else {}
done_paths = {v["path"] for v in res.values()}
for sid, title, path in pages:
    if path in done_paths:
        continue
    time.sleep(2)
    j = get(path)
    if j is None:
        continue
    body = (j.get("details") or {}).get("body") or ""
    country = re.sub(r"^Double Taxation Relief Manual:\s*", "", j.get("title") or title)
    country = re.sub(r":\s*Treaty summary.*$", "", country, flags=re.I).strip()
    notes = [html.unescape(re.sub(r"<[^>]+>", " ", p)).strip() for p in re.findall(r"<p>(Note \d.*?)</p>", body, re.S)]
    res[country] = {"section": sid, "path": path, "updated": j.get("public_updated_at"), "rows": cells(body), "notes": notes[:12]}
json.dump(res, open(OUT, "w"), indent=1, ensure_ascii=False)
print("written", len(res))

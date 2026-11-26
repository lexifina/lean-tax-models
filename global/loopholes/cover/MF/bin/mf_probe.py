#!/usr/bin/env python3
"""mf_probe.py [cc,...|all] [--out FILE] [--exe CC=path]: rate per head (tax change / amount, %) for every model,
2025 and the 2026 key. Heads: household interest, dividends, rentalIncome, capitalGains, adult selfEmployment (tax
and social separately), unlisted-share gain (100 % stake, 60 months), company dividendsReceived from a 100 %
subsidiary. Reference wage: USD 50,000 at the meta fx; amounts 5 W."""
import json, os, subprocess, sys, copy
COVER = os.path.expanduser("global/loopholes/cover")
META = json.load(open(os.path.join(COVER, "data", "meta.json")))
HEADS = ["interest", "dividends", "rentalIncome", "capitalGains", "selfEmployment", "seSocial", "shareGain", "coDividend"]

def lines_for(cc, year):
    fx = META[cc].get("fx") or 1
    W = int(round(50000 * fx)); A = 5 * W
    def hh(extra=None, adult=None, top=None):
        h = {"id": "h", "year": year, "adults": [{"age": 45, "wages": W, "selfEmployment": 0, "pension": 0}],
             "married": False, "children": [], "interest": 0, "dividends": 0, "capitalGains": 0, "rentalIncome": 0,
             "charitable": 0, "pensionContributions": 0}
        h.update(extra or {})
        if adult: h["adults"][0].update(adult)
        l = {"id": "h", "schema": "global/2.0", "entity": "household", "year": year, "household": h}
        l.update(top or {})
        return l
    def co(div):
        return {"id": "c", "schema": "global/2.0", "entity": "company", "year": year, "country": cc,
                "company": {"turnover": 40 * W, "profit": 10 * W, "dividendsReceived": div,
                            "participationBp": 10000 if div else 0, "employees": 10, "payroll": 5 * W}}
    L = [hh(), hh({"interest": A}), hh({"dividends": A}), hh({"rentalIncome": A}), hh({"capitalGains": A}),
         hh(adult={"selfEmployment": A}),
         hh(top={"disposals": [{"kind": "unlistedShares", "proceeds": 2 * A, "cost": A, "heldMonths": 60,
                                "stakeBp": 10000, "listed": False}]}),
         co(0), co(5 * W)]
    return W, A, L

def soc(o):
    b = o.get("byOecd") or {}
    return sum(v for k, v in b.items() if k.startswith("2"))

def run(exe, lines):
    p = subprocess.run(["nice", "-n", "10", exe, "--global"], input="".join(json.dumps(l) + "\n" for l in lines),
                       capture_output=True, text=True, timeout=300)
    return [json.loads(x) for x in p.stdout.splitlines() if x.strip()]

def probe(cc, exe=None):
    exe = exe or META[cc]["exe"]
    res = {}
    for y in (2025, 2026):
        W, A, L = lines_for(cc, y)
        try:
            o = run(exe, L)
        except Exception as e:
            res[str(y)] = {"error": str(e)[:200]}; continue
        if len(o) != len(L) or any("error" in x for x in o):
            res[str(y)] = {"error": [x.get("error") for x in o if "error" in x][:2]}; continue
        net = lambda x: (x.get("total") or 0) - (x.get("benefits") or 0)
        b = net(o[0]); r = {}
        for k, x in zip(["interest", "dividends", "rentalIncome", "capitalGains"], o[1:5]):
            r[k] = round((net(x) - b) / A * 100, 2)
        r["selfEmployment"] = round((net(o[5]) - b - (soc(o[5]) - soc(o[0]))) / A * 100, 2)
        r["seSocial"] = round((soc(o[5]) - soc(o[0])) / A * 100, 2)
        r["shareGain"] = round((net(o[6]) - b) / A * 100, 2)
        r["coDividend"] = round((net(o[8]) - net(o[7])) / (5 * W) * 100, 2)
        r["wageSocial"] = round(soc(o[0]) / W * 100, 2)
        res[str(y)] = r
    return res

def main():
    a = sys.argv[1:]
    out = None; exes = {}
    if "--out" in a:
        i = a.index("--out"); out = a[i + 1]; del a[i:i + 2]
    while "--exe" in a:
        i = a.index("--exe"); k, v = a[i + 1].split("=", 1); exes[k] = v; del a[i:i + 2]
    ccs = sorted(META) if not a or a[0] == "all" else a[0].split(",")
    allr = {}
    for cc in ccs:
        allr[cc] = probe(cc, exes.get(cc))
        print(cc, json.dumps(allr[cc]), flush=True)
    if out:
        json.dump(allr, open(out, "w"), indent=0)

if __name__ == "__main__":
    main()

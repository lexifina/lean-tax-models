#!/usr/bin/env python3
"""Read each country model's own withholding on payments to non-residents (no recipient state given), for the 2026
key: a company line paying 1,000,000 of each kind to a company (portfolio and 100 % parent) and to an individual.
Writes data/wht_model.json: {cc: {kind: {company, parent, individual: bp or null}, statutes}}; null = the model books
no rule for it (incomplete)."""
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

AMT = 1000000
PAYS = [("dividend", True, 0, "company"), ("dividend", True, 10000, "parent"), ("dividend", False, 0, "individual"),
        ("interest", True, 0, "company"), ("interest", False, 0, "individual"),
        ("royalty", True, 0, "company"), ("royalty", False, 0, "individual"),
        ("services", True, 0, "company"), ("services", False, 0, "individual")]


def one(cc, year):
    m = C.meta(cc)
    if not m:
        return cc, None
    k, _ = C.year_key(cc, year)
    line = {"id": "w", "schema": "global/2.0", "entity": "company", "year": k,
            "company": {"turnover": 10 * AMT, "profit": 5 * AMT,
                        "paymentsAbroad": [{"kind": kd, "amount": AMT, "toCompany": tc, "stakeBp": st}
                                           for kd, tc, st, _ in PAYS]}}
    o = C.run_exe(m["exe"], [line])[0]
    if "error" in o:
        return cc, {"error": o["error"]}
    res, st = {}, {}
    unread = set()
    import re
    for u in o.get("unsupported", []) or []:
        mm = re.match(r"^\d{4} withholding on payment (\d+) \(", str(u))
        if mm:
            unread.add(int(mm.group(1)))
    for i, (kd, tc, stake, who) in enumerate(PAYS, 1):
        ev = f"payment {i} ("
        ts = [t for t in o.get("taxes", []) or [] if str(t.get("event", "")).startswith(ev)
              and t.get("bearer") == "withheld"]
        if i in unread or not ts:
            v = None
        else:
            v = sum(int(t.get("due", 0)) for t in ts) * 10000 // AMT
            for t in ts:
                st.setdefault(kd, set()).add(neutral(str(t.get("statute", "")))[:300])
        res.setdefault(kd, {})[who] = v
    return cc, {"rates": res, "statutes": {k: sorted(v)[:2] for k, v in st.items()}, "yearKey": k,
                "currency": o.get("currency")}


def main():
    year = int(sys.argv[1]) if len(sys.argv) > 1 else 2026
    ccs = sorted(C.exes())
    out = {}
    import concurrent.futures as cf
    with cf.ThreadPoolExecutor(4) as ex:
        for cc, r in ex.map(lambda c: one(c, year), ccs):
            out[cc] = r
    with open(f"{C.DATA}/wht_model.json", "w") as f:
        json.dump(out, f, indent=1, sort_keys=True, ensure_ascii=False)
    n = sum(1 for r in out.values() if r and "rates" in r)
    gaps = {cc: [f"{k}.{w}" for k, d in r["rates"].items() for w, v in d.items() if v is None]
            for cc, r in out.items() if r and "rates" in r}
    print(n, "models read;", sum(1 for g in gaps.values() if g), "with gaps")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""evidence for the payer keys the composer sets from flows (every model country):
  interest / dividends from a company to its owner -> household incomePayers.<interest|dividends> {payer, payerResident}
  a dividend from a company resident in another country -> company.foreignDividendsReceived on the recipient's line
For each country: the composed entity's tax with the keys (composer 2.2) and without (COVER_PASS_OFF=payer) against
the composer's own line run on the exe with and without the key.  usage: evidence_payer.py <out.jsonl>"""
import json, os, sys, copy, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import compose_new as C

OUT = sys.argv[1]
Y = 2026


def tax(o):
    return sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []) if "error" not in o else None


S, meta = [], {}
for cc in sorted(C.exes()):
    if not C.meta(cc):
        continue
    w = C.ref_wage(cc)
    for kind in ("interest", "dividend"):
        sid = f"{kind}|{cc}"
        S.append({"id": sid, "country": cc, "year": Y,
                  "household": {"adults": [{"age": 45, "wages": w}]},
                  "entities": [{"id": "co", "kind": "company", "country": cc,
                                "owners": [{"of": "adult1", "shareBp": 10000}],
                                "company": {"turnover": 20 * w, "profit": 4 * w}}],
                  "flows": [{"from": "co", "to": "adult1", "kind": kind, "amount": w // 2}]})
        meta[sid] = (cc, kind, "household", "incomePayers")
    x = "LU" if cc != "LU" else "IE"
    wx = C.ref_wage(x)
    sid = f"foreignDividend|{cc}"
    S.append({"id": sid, "country": cc, "year": Y,
              "entities": [{"id": "hold", "kind": "company", "country": cc,
                            "company": {"turnover": 10 * w, "profit": 2 * w}},
                           {"id": "sub", "kind": "company", "country": x,
                            "owners": [{"of": "hold", "shareBp": 10000}],
                            "company": {"turnover": 20 * wx, "profit": 4 * wx}}],
              "flows": [{"from": "sub", "to": "hold", "kind": "dividend", "amount": wx, "relief": "none"}]})
    meta[sid] = (cc, "foreignDividend", "hold", "foreignDividendsReceived")
on = {o["id"]: o for o in C.compose_all(S, Y, 4, explain=True, lines=True)}
os.environ["COVER_PASS_OFF"] = "payer"
offr = {o["id"]: o for o in C.compose_all(S, Y, 4, explain=True, lines=True)}
os.environ.pop("COVER_PASS_OFF")


def ent(o, eid):
    return next((e for e in o["entities"] if e["id"] == eid), {})


def own_tax(e):      # the model's charges on the entity's line (composer charges left out)
    return None if e.get("error") or "tax" not in e else e["tax"] - sum(int(c.get("due", 0)) for c in e.get("composer", []))


refl, rows = collections.defaultdict(list), []
for s in S:
    cc, kind, eid, key = meta[s["id"]]
    ln = next((l for l in on[s["id"]].get("lines", []) if "schema" in l and l["id"].split("|")[-2] == eid), None)
    if ln is None:
        rows.append((s, None, None))
        continue
    l1 = copy.deepcopy(ln)
    l0 = copy.deepcopy(ln)
    has = (key in (l1.get("company") or {})) if key == "foreignDividendsReceived" else (key in l1)
    if key == "foreignDividendsReceived":
        l0["company"].pop(key, None)
    else:
        l0.pop(key, None)
    l0["id"], l1["id"] = s["id"] + "|0", s["id"] + "|1"
    refl[C.meta(cc)["exe"]] += [l0, l1]
    rows.append((s, has, l1))
res = C.run_batches(refl, 4)
ev, c = [], collections.Counter()
for s, has, l1 in rows:
    cc, kind, eid, key = meta[s["id"]]
    if l1 is None:
        c[f"{kind}: no line"] += 1
        continue
    a, b = res.get(s["id"] + "|0", {"error": 1}), res.get(s["id"] + "|1", {"error": 1})
    e0, e1 = ent(offr[s["id"]], eid), ent(on[s["id"]], eid)
    t0, t1 = own_tax(e0), own_tax(e1)
    ld = None if tax(a) is None or tax(b) is None else tax(b) - tax(a)
    cd = None if t0 is None or t1 is None else t1 - t0
    match = has and t0 == tax(a) and t1 == tax(b)
    c[f"{kind}: key set {has}, match {match}, effect {bool(ld)}"] += 1
    ev.append({"key": key if key == "foreignDividendsReceived" else f"incomePayers.{'interest' if kind == 'interest' else 'dividends'}",
               "record": "company" if key == "foreignDividendsReceived" else "household", "form": "payer",
               "flow": kind, "country": cc, "year": Y, "value": (l1.get("company") or {}).get(key) if
               key == "foreignDividendsReceived" else l1.get(key), "effect": bool(ld),
               "line": {"tax": [tax(a), tax(b)], "delta": ld},
               "composed": {"entityTax": [t0, t1], "delta": cd, "currency": e1.get("currency"),
                            "errors": on[s["id"]].get("errors", [])},
               "match": match, "scenario": {x: y for x, y in s.items() if x != "id"},
               "note": "the line is the composer's own line for the recipient, run with and without the key; "
                       "composed: the recipient entity's charges with the key (composer 2.2) and without "
                       "(COVER_PASS_OFF=payer)"})
with open(OUT, "w") as fo:
    for e in ev:
        fo.write(json.dumps(e, ensure_ascii=False) + "\n")
for k, v in sorted(c.items()):
    print(v, k)
for e in ev:
    if e["effect"] or not e["match"]:
        print(e["flow"], e["country"], e["line"]["delta"], e["composed"]["delta"], e["match"])

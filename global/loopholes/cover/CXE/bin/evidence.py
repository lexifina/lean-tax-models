#!/usr/bin/env python3
"""evidence.py CC EXE: per concept wired in CC, one pair of runs (condition not met / met) on the built exe, in each
model year; replaces CC's lines in cover/CXE/evidence.jsonl."""
import json, os, subprocess, sys

CXE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(CXE)
META = json.load(open(f"{COVER}/data/meta.json"))
sys.path.insert(0, f"{CXE}/bin")
import gen  # noqa: E402

KEYS = {"div": ["participationHeldDays", "participationCost"], "gain": ["shareGain", "participationHeldDays", "participationCost"],
        "ip": ["ipRegimeIncome", "ipNexusBp"], "ton": ["shippingProfit", "netTonnage"],
        "grp": ["groupLossClaimed", "groupStakeBp"], "hol": ["incentiveYear"], "rd": ["rdSpend"],
        "ring": ["ringFencedLoss"], "turn": ["turnoverRegime"], "reit": ["distributedBp"],
        "coop": ["patronageRefunds"], "loan": ["shareholderLoans", "shareholderLoanRateBp"], "don": ["charitableDonations"], "amort": ["acquiredIntangiblesCost"], "terr": ["foreignSourceProfit"],
        "fdiv": ["foreignDividendsReceived", "dividendSourceTaxRateBp", "dividendsDeductibleAtSource", "participationHeldDays"],
        "liq": ["liquidationGain", "participationHeldDays", "participationPropertyRich"]}


def part_pair(r, base, amt_key, amt):
    st, cost, days, bp = max(r["tiers"], key=lambda t: t[3])
    b = {**base, amt_key: amt, "participationBp": max(st, 0), "participationHeldDays": max(days, 0)}
    if days > 0:
        a = {**b, "participationHeldDays": days - 1}
    elif st > 0:
        a = {**b, "participationBp": st - 1}
    else:
        a = {**b, amt_key: 0}
    return a, b


def pairs(cc, p):
    fx = META[cc].get("fx") or 1
    U = lambda usd: int(usd * fx)
    base = {"turnover": U(5e6), "profit": U(1e6), "employees": 50, "payroll": U(1e6)}
    out = {}
    if "div" in p:
        out["div"] = part_pair(p["div"], base, "dividendsReceived", U(2e5))
    if "gain" in p:
        out["gain"] = part_pair(p["gain"], base, "shareGain", U(3e5))
    if "ip" in p:
        out["ip"] = ({**base, "ipRegimeIncome": U(4e5), "ipNexusBp": 0}, {**base, "ipRegimeIncome": U(4e5), "ipNexusBp": 10000})
    if "ton" in p:
        out["ton"] = ({**base, "shippingProfit": 0}, {**base, "shippingProfit": U(6e5), "netTonnage": 30000})
    if "grp" in p:
        st = p["grp"]["minStakeBp"]
        out["grp"] = ({**base, "groupLossClaimed": U(3e5), "groupStakeBp": st - 1}, {**base, "groupLossClaimed": U(3e5), "groupStakeBp": st})
    if "hol" in p:
        s = p["hol"]["sched"]
        out["hol"] = ({**base, "incentiveYear": max(x[1] for x in s) + 1}, {**base, "incentiveYear": s[0][0]})
    if "rd" in p:
        out["rd"] = ({**base, "rdSpend": 0}, {**base, "rdSpend": U(4e5)})
    if "ring" in p:
        out["ring"] = ({**base, "ringFencedLoss": 0}, {**base, "ringFencedLoss": U(2e5)})
    if "turn" in p:
        t = p["turn"]
        tv = max(1, (t["maxTurnover"] + t.get("minTurnover", 0)) // 2)
        small = {**base, "turnover": tv, "profit": max(1, tv // 5), "employees": 1, "payroll": 0}
        out["turn"] = ({**small, "turnoverRegime": False}, {**small, "turnoverRegime": True})
    if "reit" in p:
        m = p["reit"]["minDistBp"]
        out["reit"] = ({**base, "distributedBp": max(0, m - 1)}, {**base, "distributedBp": m})
    if "coop" in p:
        out["coop"] = ({**base, "patronageRefunds": 0}, {**base, "patronageRefunds": U(3e5)})
    if "loan" in p:
        out["loan"] = ({**base, "shareholderLoans": 0}, {**base, "shareholderLoans": U(5e5), "shareholderLoanRateBp": 0})
    if "don" in p:
        lowp = {**base, "profit": U(2e5)}
        out["don"] = ({**lowp, "charitableDonations": 0}, {**lowp, "charitableDonations": U(1.5e6)})
    if "amort" in p:
        out["amort"] = ({**base, "acquiredIntangiblesCost": 0}, {**base, "acquiredIntangiblesCost": U(3e6)})
    if "terr" in p:
        out["terr"] = ({**base, "foreignSourceProfit": 0}, {**base, "foreignSourceProfit": U(4e5)})
    if "fdiv" in p:
        d = {**base, "dividendsReceived": U(2e5), "participationBp": 10000, "participationHeldDays": 800}
        if p["fdiv"].get("onlyFlag"):
            d = {**d, p["fdiv"]["onlyFlag"]: True, "dividendSourceTaxRateBp": 500}
        out["fdiv"] = ({**d, "foreignDividendsReceived": 0}, {**d, "foreignDividendsReceived": U(2e5)})
    if "liq" in p:
        out["liq"] = part_pair(p["liq"], base, "liquidationGain", U(3e5))
    sample = {"foreignSourceProfit": U(4e5), "acquiredIntangiblesCost": U(3e6), "ipRegimeIncome": U(4e5), "ipNexusBp": 10000, "rdSpend": U(4e5), "ringFencedLoss": U(2e5), "incentiveYear": 1}
    for k, old in (p.get("alias") or []):
        if k in sample and k != "ipNexusBp":
            out[f"alias:{k}"] = (dict(base), {**base, k: sample[k]})
    for k, flag in (p.get("flagAlias") or []):
        small = {**base, "turnover": U(5e5), "profit": U(1e5), "employees": 3}
        out[f"alias:{k}"] = ({**small, k: False}, {**small, k: True})
    return out


def main():
    cc, exe = sys.argv[1:3]
    years = [y for y in META[cc].get("years", [2025]) if y in (2025, 2026)] or [2025]
    lines, idx = [], {}
    for y in years:
        p = gen.year_params(cc, y)
        for r, (a, b) in pairs(cc, p).items():
            ex = {"entityKind": "reit"} if r == "reit" else ({"entityKind": "cooperative"} if r == "coop" else {})
            for tag, co in (("a", a), ("b", b)):
                i = f"{r}-{y}-{tag}"
                lines.append(json.dumps({"id": i, "year": y, "entity": "company", **ex, "company": co}))
                idx[i] = ({**ex, "company": co}, p)
    out = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=600).stdout
    res = {}
    for l in out.splitlines():
        try:
            j = json.loads(l)
        except Exception:
            continue
        res[j.get("id")] = j
    ev = []
    for y in years:
        p = gen.year_params(cc, y)
        for r in pairs(cc, p):
            A, B = res.get(f"{r}-{y}-a", {}), res.get(f"{r}-{y}-b", {})
            ta, tb = (A.get("byOecd") or {}).get("1200"), (B.get("byOecd") or {}).get("1200")
            la, pa = idx[f"{r}-{y}-a"]
            lb, pb = idx[f"{r}-{y}-b"]
            ea, eb = gen.deltas(pa, la), gen.deltas(pb, lb)
            al = dict((p.get("alias") or []) + (p.get("flagAlias") or []))
            st = p[r]["statute"] if r in p else f"passed to the model's own input {al.get(r.split(':')[-1])}, which implements the statute"
            ev.append({"cc": cc, "concept": r, "keys": KEYS.get(r) or [r.split(":")[-1]], "year": y, "statute": st,
                       "line_a": la, "line_b": lb, "cit_a": ta, "cit_b": tb,
                       "change": (tb - ta) if isinstance(ta, (int, float)) and isinstance(tb, (int, float)) else None,
                       "base_change_expected": {"exempt": eb[0] - ea[0], "addBack": eb[1] - ea[1]},
                       "extra_charges_b": [{k: c.get(k) for k in ("tax", "due", "statute")} for c in (B.get("taxes") or []) if "concept" in json.dumps(c) or c.get("tax") in (
                           (p.get("rd") or {}).get("tax"), (p.get("turn") or {}).get("tax"), (p.get("loan") or {}).get("tax"), (p.get("don") or {}).get("tax", "credit for donations"))],
                       "error": A.get("error") or B.get("error")})
    path = f"{CXE}/evidence.jsonl"
    keep = [l for l in open(path)] if os.path.exists(path) else []
    keep = [l for l in keep if json.loads(l).get("cc") != cc]
    with open(path + ".tmp", "w") as f:
        f.writelines(keep)
        for e in ev:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    os.replace(path + ".tmp", path)
    for e in ev:
        print(e["cc"], e["concept"], e["year"], "1200:", e["cit_a"], "->", e["cit_b"], "base", e["base_change_expected"], e["error"] or "")


if __name__ == "__main__":
    main()

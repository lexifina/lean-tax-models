#!/usr/bin/env python3
"""ev2.py CC EXE: CX2 evidence pairs for CC (line a: condition not met / old reading; line b: met), each model year;
replaces CC's lines in cover/CX2/evidence.jsonl."""
import json, os, subprocess, sys

X = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COVER = os.path.dirname(X)
META = json.load(open(f"{COVER}/data/meta.json"))
sys.path.insert(0, f"{COVER}/CXE/bin")
import gen  # noqa: E402


def co(**kw):
    return {"entity": "company", "company": kw}


def pairs(cc):
    fx = META[cc].get("fx") or 1
    U = lambda usd: int(usd * fx)
    base = dict(turnover=U(5e6), profit=U(1e6), employees=50, payroll=U(1e6))
    out = []
    p25, p26 = gen.year_params(cc, 2025), gen.year_params(cc, 2026)

    def add(concept, keys, year, a, b, note=""):
        p = p25 if year == 2025 else p26
        rule = {"div": "div", "don": "don", "gain": "gain", "reit": "reit", "nid": "nid", "assoc": "assoc", "hol": "hol", "turn": "turn"}.get(concept)
        st = p.get(rule, {}).get("statute") if rule in p else note
        out.append(dict(concept=concept, keys=keys, year=year, statute=st or note, a=a, b=b, note=note))

    if cc == "US":
        for y in (2025, 2026):
            add("don", ["charitableDonations"], y, co(**dict(base, profit=1000000)), co(**dict(base, profit=1000000, charitableDonations=50000)),
                "2026: only the part above 1 % of taxable income (10 000 of 1 050 000) is deducted")
    if cc == "FR":
        for y in (2025, 2026):
            big = dict(turnover=1000000000, profit=200000000, employees=5000, payroll=100000000)
            add("don", ["charitableDonations"], y, co(**big, charitableDonations=2000000), co(**big, charitableDonations=4000000),
                "donations 2 m -> 4 m: credit 1.2 m -> 2.0 m (60 % to 2 m, 40 % above)")
    if cc == "NL":
        for y in (2025, 2026):
            add("reit", ["distributedBp", "domesticPropertyHeld"], y,
                {"entity": "company", "entityKind": "reit", "company": dict(base, distributedBp=10000, domesticPropertyHeld=0)},
                {"entity": "company", "entityKind": "reit", "company": dict(base, distributedBp=10000, domesticPropertyHeld=U(2e6))},
                "Dutch immovable property held directly: the FBI regime does not apply")
    if cc == "SE":
        for y in (2025, 2026):
            g = dict(base, shareGain=U(3e5), participationBp=500, participationHeldDays=800)
            add("gain", ["shareGain", "participationListed"], y, co(**g, participationListed=False), co(**g, participationListed=True),
                "a 5 % holding: unlisted exempt, listed taxable")
    if cc == "DK":
        for y in (2025, 2026):
            g = dict(base, shareGain=U(3e5), participationBp=500, participationHeldDays=800)
            add("gain", ["shareGain", "participationListed"], y, co(**g, participationListed=False), co(**g, participationListed=True),
                "a 5 % holding: unlisted (skattefri porteføljeaktier) exempt, listed taxable")
    for y in (2025, 2026):
        p = p25 if y == 2025 else p26
        if "div" in p and p["div"].get("listedTiers"):
            g = dict(base, dividendsReceived=U(2e5), participationBp=500, participationHeldDays=800)
            add("div", ["dividendsReceived", "participationHeldDays", "participationListed"], y,
                co(**g, participationListed=False), co(**g, participationListed=True), "a 5 % holding: dividends on unlisted shares exempt, on listed shares taxable")
        if "nid" in p:
            add("nid", ["qualifyingEquity"], y, co(**base), co(**base, qualifyingEquity=U(5e6)))
        if "assoc" in p:
            sm = dict(base, profit=U(1e5), turnover=U(1e6))
            add("assoc", ["associatedCompanies"], y, co(**sm, associatedCompanies=0), co(**sm, associatedCompanies=1))
        if "turn" in p and cc in EXTRA_TURN:
            t = p["turn"]
            tv = max(1, (t["maxTurnover"] + t.get("minTurnover", 0)) // 2)
            sm = dict(turnover=tv, profit=max(1, tv // 5), employees=2, payroll=0)
            add("turn", ["turnoverRegime"], y, co(**sm, turnoverRegime=False), co(**sm, turnoverRegime=True))
        if "hol" in p and cc in EXTRA_HOL:
            s = p["hol"]["sched"]
            add("hol", ["incentiveYear"], y, co(**base, incentiveYear=max(x[1] for x in s) + 1), co(**base, incentiveYear=s[0][0]))
        for k, o in (p.get("alias") or []):
            if k in ALIAS_SAMPLE and cc in EXTRA_ALIAS:
                sm = dict(base, turnover=U(2e5), profit=U(4e4), employees=2)
                add("alias:" + k, [k], y, co(**sm), co(**sm, **{k: ALIAS_SAMPLE[k](U)}),
                    f"passed to the model's own input {o}, which implements the statute")
    return out


EXTRA_TURN, EXTRA_HOL, EXTRA_ALIAS = set(), set(), set()
ALIAS_SAMPLE = {"turnoverRegime": lambda U: True, "qualifyingEquity": lambda U: U(5e6)}
try:
    _x = json.load(open(f"{X}/extra_evidence.json"))
    EXTRA_TURN, EXTRA_HOL, EXTRA_ALIAS = set(_x.get("turn", [])), set(_x.get("hol", [])), set(_x.get("alias", []))
except Exception:
    pass


def main():
    cc, exe = sys.argv[1:3]
    ps = pairs(cc)
    if not ps:
        print(cc, "no CX2 evidence pairs")
        return
    lines = []
    for i, q in enumerate(ps):
        for tag in ("a", "b"):
            lines.append(json.dumps({"id": f"{i}{tag}", "year": q["year"], **q[tag]}))
    out = subprocess.run(["nice", "-n", "10", exe, "--global"], input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=600).stdout
    res = {}
    for l in out.splitlines():
        try:
            j = json.loads(l)
            res[j.get("id")] = j
        except Exception:
            pass
    ev = []
    for i, q in enumerate(ps):
        A, B = res.get(f"{i}a", {}), res.get(f"{i}b", {})
        ta, tb = (A.get("byOecd") or {}).get("1200"), (B.get("byOecd") or {}).get("1200")
        ev.append({"cc": cc, "concept": q["concept"], "keys": q["keys"], "year": q["year"], "statute": q["statute"],
                   "line_a": q["a"], "line_b": q["b"], "cit_a": ta, "cit_b": tb,
                   "change": (tb - ta) if isinstance(ta, (int, float)) and isinstance(tb, (int, float)) else None,
                   "note": q["note"], "by": "CX2",
                   "charges_b": [{k: c.get(k) for k in ("tax", "due")} for c in (B.get("taxes") or []) if c.get("oecd") == "1200"][:8],
                   "error": A.get("error") or B.get("error")})
    path = f"{X}/evidence.jsonl"
    keep = [l for l in open(path)] if os.path.exists(path) else []
    keep = [l for l in keep if json.loads(l).get("cc") != cc]
    with open(path + ".tmp", "w") as f:
        f.writelines(keep)
        for e in ev:
            f.write(json.dumps(e, ensure_ascii=False) + "\n")
    os.replace(path + ".tmp", path)
    for e in ev:
        print(e["cc"], e["concept"], e["year"], "1200:", e["cit_a"], "->", e["cit_b"], e["error"] or "")


if __name__ == "__main__":
    main()

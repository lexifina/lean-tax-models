#!/usr/bin/env python3
"""zero_key_test.py: for every registered concept key (cover/registry/inputs.jsonl, "concept": true), setting it to its
neutral value must give byte-identical output to not setting it, on the model's test grid (CXE company grid with the
first 40 results/cases lines, CXH household grid) plus company lines with dividends, gains and donations and household
lines with rent, dividends, interest, self-employment and share disposals, every model year (2025 and the 2026 key).

Neutral value: amount, bp and count keys 0; flags false (taxResident: true, i.e. resident, as when absent); holding and
residence counts whose absence the models read as "condition met" or "long resident" (participationHeldDays,
dividendHoldingDays: 36500; yearsResident: 99); dates and enums: absent only (nothing to test); keys whose presence is the
taxable fact (PRESENCE below, with the statutes): absent only. A key is set on every record of its kind the line has (company keys on
company lines, adult and household keys on household lines, child keys on each child, disposal keys on each disposal).

Usage: zero_key_test.py [CC ...] [--exe CC=/path] [--out PREFIX] (default: every model of data/meta.json whose Main.lean
applies a concept layer). Writes PREFIX.txt (summary) and PREFIX.json (details). Exit 1 when any model fails."""
import json, os, sys, subprocess, copy, glob, re, time
COVER = os.path.expanduser("global/loopholes/cover")
sys.path.insert(0, f"{COVER}/CXE/bin")
sys.path.insert(0, f"{COVER}/CXH/bin")
import compat  # noqa: E402
import grid  # noqa: E402
META = json.load(open(f"{COVER}/data/meta.json"))

HOLD = {"participationHeldDays": 36500, "dividendHoldingDays": 36500, "yearsResident": 99}
NEUTRAL_TRUE = {"taxResident"}
# Keys whose presence is itself the taxable fact (or which replace the model's own measure), so that 0 is not a neutral
# value: only their absence is neutral, and absence is the line without them (nothing to test).
PRESENCE = {
    "companyCarListPrice": "a car provided by the employer is the taxable fact; a list price of 0 still gives the statutory "
                           "minimum: BE CIR 92 art. 36 par. 2 (minimum benefit), IN Income-tax Rules r. 3 (2) (fixed monthly "
                           "amount), MY Public Ruling 11/2019 (lowest car band), PL ustawa o PIT art. 12 ust. 2a (flat monthly "
                           "amount), US Treas. Reg. 1.61-21 (d) (2) (iii) (annual lease value $600 for a value of $0-999)",
    "employerHousingValue": "housing provided by the employer is the taxable fact: CN-HK IRO s. 9 (2) (rental value 10 % of "
                            "income), KE Income Tax Act s. 5 (2) (d), (3) (the higher of 15 % of income and the value)",
    "qualifyingEquity": "replaces the model's own measure of the equity (LI SteG art. 54, deduction on modified equity): "
                        "0 states that there is no qualifying equity",
}
REC_FALLBACK = {"serviceYears": "adult", "carFuelProvided": "adult", "carFuelType": "adult", "carCo2": "adult"}
TYPE_FALLBACK = {"serviceYears": "count", "carFuelProvided": "flag", "carFuelType": "enum", "carCo2": "count"}


def concept_keys():
    ks = {}
    for l in open(f"{COVER}/registry/inputs.jsonl"):
        j = json.loads(l)
        if not j.get("concept"):
            continue
        e = ks.setdefault(j["key"], {"rec": None, "type": None})
        e["rec"] = e["rec"] or j.get("record")
        e["type"] = e["type"] or j.get("type")
    out = []
    for k, e in ks.items():
        rec = e["rec"] or REC_FALLBACK.get(k)
        typ = e["type"] or TYPE_FALLBACK.get(k)
        if typ in ("date", "enum", "object", "record[]", "ref") or rec in (None, "scenario") or k in PRESENCE:
            continue
        if k in HOLD:
            v = HOLD[k]
        elif typ == "flag":
            v = k in NEUTRAL_TRUE
        else:
            v = 0
        for r in rec.split(","):
            out.append((k, r.strip(), v))
    return out


def base_lines(cc):
    m = META[cc]
    fx = m.get("fx") or 1
    U = lambda usd: int(round(usd * fx))
    years = [y for y in m.get("years", [2025]) if y in (2025, 2026)] or [2025]
    L = []
    for l in compat.grid(cc):
        j = json.loads(l)
        if j["id"].startswith("case") and int(j["id"][4:].split("-")[0]) >= 40:
            continue
        L.append(j)
    for y in years:
        for l in grid.lines(fx):
            L.append(dict(copy.deepcopy(l), year=y, id=f"{l['id']}-{y}"))
    co = {"turnover": U(5e6), "profit": U(1e6), "employees": 50, "assets": U(4e6), "payroll": U(1e6)}
    disp = [{"kind": "unlistedShares", "proceeds": U(8e5), "cost": U(2e5), "costs": 0, "heldMonths": 60, "stakeBp": 10000}]
    hh2 = {"adults": [{"age": 45, "wages": U(6e4), "selfEmployment": U(4e4)}, {"age": 43, "wages": U(3e4)}],
           "married": True, "children": [{"age": 10}], "rentalIncome": U(2e4), "dividends": U(1e4), "interest": U(5e3)}
    for y in years:
        cx = [("zk-div100", {"dividendsReceived": U(3e5), "participationBp": 10000}, None),
              ("zk-div5", {"dividendsReceived": U(3e5), "participationBp": 500}, None),
              ("zk-gain", {}, disp),
              ("zk-don", {"charitableDonations": U(5e4)}, None),
              ("zk-all", {"dividendsReceived": U(3e5), "participationBp": 10000, "charitableDonations": U(5e4)}, disp)]
        for i, c, d in cx:
            ln = {"id": f"{i}-{y}", "year": y, "entity": "company", "company": dict(co, **c)}
            if d:
                ln["disposals"] = copy.deepcopy(d)
            L.append(ln)
        L.append({"id": f"zk-hh-{y}", "schema": "global/2.0", "year": y, "household": copy.deepcopy(hh2)})
        L.append({"id": f"zk-hhd-{y}", "schema": "global/2.0", "year": y, "household": copy.deepcopy(hh2),
                  "disposals": [dict(disp[0], stakeBp=2000)]})
    return L


def is_company(j):
    return j.get("entity") == "company"


def put(j, key, rec, v):
    """The line with `key` = v on every record of kind `rec` that does not give it; None when there is none."""
    j = copy.deepcopy(j)
    hit = False
    if rec == "company":
        if is_company(j) and isinstance(j.get("company"), dict) and key not in j["company"]:
            j["company"][key] = v; hit = True
    elif rec in ("household", "adult", "child"):
        if is_company(j):
            return None
        h = j.get("household") if isinstance(j.get("household"), dict) else (j if "adults" in j else None)
        if h is None:
            return None
        if rec == "household":
            if key not in h:
                h[key] = v; hit = True
        else:
            for a in h.get("adults" if rec == "adult" else "children") or []:
                if isinstance(a, dict) and key not in a:
                    a[key] = v; hit = True
    else:
        f = rec.rstrip("[]")
        for r in j.get(f) or []:
            if isinstance(r, dict) and key not in r:
                r[key] = v; hit = True
    return j if hit else None


def run(exe, lines, args=("--global",)):
    inp = "".join(json.dumps(l, separators=(",", ":")) + "\n" for l in lines)
    r = subprocess.run(["nice", "-n", "10", exe, *args], input=inp, capture_output=True, text=True, timeout=3000)
    return r.stdout.splitlines()


def test(cc, exe, keys):
    base = base_lines(cc)
    var, meta = [], []
    for k, rec, v in keys:
        for i, b in enumerate(base):
            x = put(b, k, rec, v)
            if x is not None:
                var.append(x); meta.append((k, i))
    out = run(exe, base + var)
    ob, ov = out[:len(base)], out[len(base):]
    res = {"lines": len(base), "variants": len(var), "outputs": len(out), "fail": {}}
    if len(out) != len(base) + len(var):
        res["fail"]["_line_count"] = [len(out), len(base) + len(var)]
        return res
    for (k, i), o in zip(meta, ov):
        if o != ob[i]:
            res["fail"].setdefault(k, []).append(base[i].get("id"))
    return res


def models_with_concepts():
    out = []
    for cc in sorted(META):
        proj = META[cc]["exe"].split("/.lake/")[0]
        ms = glob.glob(f"{proj}/*/Main.lean")
        if not ms:
            continue
        s = open(ms[0], encoding="utf-8").read()
        if re.search(r"(CxeConcepts|CxxConcepts|HouseholdConcepts|\.MF)\b", s):
            out.append(cc)
    return out


def main():
    a = sys.argv[1:]
    exes = {}
    out = f"{COVER}/MF3/zero_key"
    ccs = []
    i = 0
    while i < len(a):
        if a[i] == "--exe":
            c, p = a[i + 1].split("=", 1); exes[c] = p; i += 2
        elif a[i] == "--out":
            out = a[i + 1]; i += 2
        else:
            ccs.append(a[i]); i += 1
    ccs = ccs or models_with_concepts()
    keys = concept_keys()
    allres, bad = {}, 0
    for cc in ccs:
        exe = exes.get(cc, META[cc]["exe"])
        t = time.time()
        r = test(cc, exe, keys)
        r["secs"] = round(time.time() - t, 1)
        r["exe"] = exe
        allres[cc] = r
        if r["fail"]:
            bad += 1
        print(cc, "FAIL" if r["fail"] else "ok", r["lines"], r["variants"],
              {k: len(v) for k, v in r["fail"].items()}, r["secs"], "s", flush=True)
    json.dump(allres, open(out + ".json", "w"), indent=1)
    with open(out + ".txt", "w") as f:
        f.write(f"# zero-key test {time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())}: {len(ccs)} models, "
                f"{len(keys)} key/record pairs (neutral value set on every record of its kind), {bad} failing\n")
        f.write("# keys: " + " ".join(f"{k}@{r}={json.dumps(v)}" for k, r, v in keys) + "\n")
        f.write("# not tested (dates, enums, scenario keys: neutral = absent): "
                + " ".join(sorted({json.loads(l)["key"] for l in open(f"{COVER}/registry/inputs.jsonl") if json.loads(l).get("concept")}
                                  - {k for k, _, _ in keys} - set(PRESENCE))) + "\n")
        for k, why in PRESENCE.items():
            f.write(f"# presence key {k} (neutral = absent, not tested): {why}\n")
        for cc, r in allres.items():
            f.write(f"{cc} {'FAIL' if r['fail'] else 'ok'} lines={r['lines']} variants={r['variants']} "
                    + " ".join(f"{k}:{len(v)}[{','.join(v[:4])}]" for k, v in r["fail"].items()) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

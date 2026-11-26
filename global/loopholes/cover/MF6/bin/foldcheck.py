#!/usr/bin/env python3
"""foldcheck.py extra <CC> <kinds>    write work/extra/<cc>.jsonl lines: aggregate vs record, per kind (MF4's scan shape)
   foldcheck.py check <CC> <kinds> <tag>   after mf6cycle: every moved line carries a record of a folded kind; the
   record line now books what the aggregate line books (both years); MF3 zero_key_test. Prints one summary line."""
import json, os, sys, subprocess
_a = sys.argv
sys.argv = ["x"]
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF3/bin"))
import relayer as R  # noqa
sys.argv = _a
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "work")
mode, cc, kinds = sys.argv[1], sys.argv[2].upper(), sys.argv[3].split(",")
AGG = {"interest": "interest", "dividend": "dividends", "rent": "rentalIncome"}
fx = R.META[cc].get("fx") or 1.0
wg, am = int(round(20000 * fx)), int(round(10000 * fx))


def pairs(y):
    out = []
    for k in kinds:
        base = {"schema": "global/2.0", "entity": "household", "year": y,
                "household": {"adults": [{"age": 45, "wages": wg}], "married": False, "children": []}}
        a = json.loads(json.dumps(base)); a["household"][AGG[k]] = am; a["id"] = f"mf6-{cc.lower()}-{k}-agg"
        b = json.loads(json.dumps(base)); b["incomes"] = [{"kind": k, "amount": am}]; b["id"] = f"mf6-{cc.lower()}-{k}-rec"
        out += [a, b]
    return out


if mode == "extra":
    p = f"{W}/extra/{cc.lower()}.jsonl"
    have = open(p).read() if os.path.exists(p) else ""
    with open(p, "a") as f:
        for l in pairs(2025):
            if l["id"] not in have:
                f.write(json.dumps(l) + "\n")
    sys.exit(0)
tag = sys.argv[4]
rel = R.META[cc]["exe"].split("/lean/.lake")[0].split("global/")[1]
d = json.load(open(f"{W}/moved/{cc.lower()}.{tag}.json"))
sets = {n: data for n, a, data in R.test_sets(rel, cc)}
ex = open(f"{W}/extra/{cc.lower()}.jsonl").read() if os.path.exists(f"{W}/extra/{cc.lower()}.jsonl") else ""
sets["mf4_extra"] = ex
sets["mf4_extra@2026"] = "".join(R.mf_diff.to2026(l) + "\n" for l in ex.splitlines() if l.strip())
bad = []
for m in d["moved"]:
    ls = [l for l in sets.get(m["set"], "").splitlines() if l.strip()]
    if m["line"] - 1 >= len(ls):
        bad.append((m["set"], m["line"], "no input")); continue
    j = json.loads(ls[m["line"] - 1])
    if not any(r.get("kind") in kinds or {"dividends": "dividend", "rentalIncome": "rent"}.get(r.get("kind")) in kinds
               for r in (j.get("incomes") or [])):
        bad.append((m["set"], m.get("id")))
eq = []
for y in R.META[cc].get("years", [2025]):
    ls = pairs(y)
    o = [json.loads(l) for l in R.c21.run([R.META[cc]["exe"], "--global"], "".join(json.dumps(l) + "\n" for l in ls))[1].splitlines() if l.strip()]
    for a, b in zip(o[0::2], o[1::2]):
        eq.append(f"{y}:{a['id'].split('-')[2]}={a.get('total')}/{b.get('total')}")
zk = subprocess.run(["nice", "timeout", "900", "python3", f"{R.COVER}/MF3/zero_key_test.py", cc, "--out", f"{W}/zk_{cc.lower()}_{tag}"],
                    capture_output=True, text=True).returncode
print(cc, "moved", len(d["moved"]), "of", d["lines"], "without a record:", len(bad), bad[:3], "agg/rec:", " ".join(eq), "zk", zk)

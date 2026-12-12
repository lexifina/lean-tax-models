#!/usr/bin/env python3
"""compat of the composer's pass-through: old composer vs new, over the regression scenarios.
usage: the regression check <scen.jsonl> <outdir>   (runs compose_old.py and compose_new.py beside this file)"""
import json, os, subprocess, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
scen, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
GROUPS = ["scenario", "source", "flows", "split", "payer"]


def run(script, tag, off=None):
    env = dict(os.environ)
    env.pop("COVER_PASS_OFF", None)
    if off:
        env["COVER_PASS_OFF"] = off
    p = f"{out}/{tag}.jsonl"
    with open(scen) as fi, open(p, "w") as fo:
        subprocess.run(["nice", "-n", "10", "python3", f"{HERE}/{script}", "--year", "2026"], stdin=fi, stdout=fo,
                       env=env, check=True)
    return [json.loads(l) for l in open(p)]


def canon(o):
    o = dict(o)
    o.pop("composer", None)
    return json.dumps(o, sort_keys=True, ensure_ascii=False)


S = [json.loads(l) for l in open(scen)]
old = run("compose_old.py", "old")
off_all = run("compose_new.py", "new_offall", "all")
new = run("compose_new.py", "new")
minus = {g: run("compose_new.py", f"new_minus_{g}", g) for g in GROUPS}
only = {g: run("compose_new.py", f"new_only_{g}", ",".join(x for x in GROUPS if x != g)) for g in GROUPS}
res = []
for k, s in enumerate(S):
    a, b, z = canon(old[k]), canon(new[k]), canon(off_all[k])
    r = {"id": s["id"], "legacyIdentical": a == z, "identical": a == b}
    if not r["identical"]:
        r["restoredBy"] = [g for g in GROUPS if canon(minus[g][k]) == a]
        r["changedBy"] = [g for g in GROUPS if canon(only[g][k]) != a]
        for f in ("tax", "net", "taxUsd", "netUsd"):
            if old[k].get(f) != new[k].get(f):
                r[f] = [old[k].get(f), new[k].get(f)]
    res.append(r)
with open(f"{out}/compare.jsonl", "w") as fo:
    for r in res:
        fo.write(json.dumps(r) + "\n")
c = collections.Counter()
for r in res:
    c["legacyIdentical" if r["legacyIdentical"] else "LEGACY-DIFF"] += 1
    c["identical" if r["identical"] else "changed"] += 1
    if not r["identical"]:
        c["changedBy:" + "+".join(r["changedBy"])] += 1
        c["totalsChanged" if any(f in r for f in ("tax", "net", "taxUsd", "netUsd")) else "linesOnly"] += 1
print(json.dumps(dict(c), indent=0))

#!/usr/bin/env python3
"""source runs of every model country: salary paid from a company there to a resident of GB, old vs new composer.
usage: compat_extra.py <outdir>"""
import json, os, sys, subprocess, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import compose_new as C

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
S = []
for cc in sorted(C.exes()):
    if cc == "UK" or not C.meta(cc):
        continue
    w = C.ref_wage(cc)
    for age in (45, 67):
        S.append({"id": f"{cc}|{age}", "country": "UK", "year": 2026,
                  "household": {"adults": [{"age": age, "wages": 0, "residence": "GB"}]},
                  "entities": [{"id": "payer", "kind": "company", "country": cc,
                                "company": {"turnover": 20 * w, "profit": 4 * w}}],
                  "flows": [{"from": "payer", "to": "adult1", "kind": "salary", "amount": w}]})
p = f"{out}/scen.jsonl"
with open(p, "w") as f:
    for s in S:
        f.write(json.dumps(s) + "\n")


def run(script, off=None):
    env = dict(os.environ)
    env.pop("COVER_PASS_OFF", None)
    if off:
        env["COVER_PASS_OFF"] = off
    with open(p) as fi:
        r = subprocess.run(["nice", "-n", "10", "python3", f"{HERE}/{script}"], stdin=fi, capture_output=True,
                           text=True, env=env, check=True)
    return [json.loads(l) for l in r.stdout.splitlines() if l.strip()]


def canon(o):
    o = dict(o)
    o.pop("composer", None)
    return json.dumps(o, sort_keys=True)


old, new, nos = run("compose_old.py"), run("compose_new.py"), run("compose_new.py", "source")
c = collections.Counter()
rows = []
for s, a, b, z in zip(S, old, new, nos):
    cc, age = s["id"].split("|")
    src = lambda o: next((e.get("tax") for e in o["entities"] if e["id"].endswith("@" + cc)), None)
    same, legacy = canon(a) == canon(b), canon(a) == canon(z)
    c[("identical" if same else "changed") + f" (age {age})"] += 1
    c["legacy identical" if legacy else "LEGACY DIFF"] += 1
    if a.get("errors") or b.get("errors"):
        c["with errors"] += 1
    if not same:
        rows.append(f"  {cc} age {age}: source tax {src(a)} -> {src(b)} ({(C.meta(cc) or {}).get('currency')})")
with open(f"{out}/summary.txt", "w") as f:
    f.write(json.dumps(dict(c)) + "\n" + "\n".join(rows) + "\n")
print(json.dumps(dict(c)))
print("\n".join(rows))

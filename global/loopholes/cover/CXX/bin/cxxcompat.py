#!/usr/bin/env python3
"""CXX compat: run the model exe before (--old) and after (--new) a change on the model's own cases, a sample of its
grids and synthetic lines, each in 2025 and 2026; every line without the new concept keys must be byte-identical
(--global and legacy). Lines in --extra marked "cxx": "alias" (old keys only) must be identical too; "cxx": "concept"
lines are the evidence (old vs new shown). Exit 0 when compatible."""
import json, os, sys, subprocess, glob, copy, argparse

ap = argparse.ArgumentParser()
ap.add_argument("--dir", required=True)        # model project dir (.../lean)
ap.add_argument("--cc", required=True)
ap.add_argument("--old", required=True)
ap.add_argument("--new", required=True)
ap.add_argument("--extra", default=None)
ap.add_argument("--out", required=True)
ap.add_argument("--grid-sample", type=int, default=25)
a = ap.parse_args()

G = os.path.expanduser("global")
cc = a.cc.lower()


def yearify(line, y):
    l = copy.deepcopy(line)
    l["year"] = y
    if isinstance(l.get("household"), dict):
        l["household"]["year"] = y
    return l


base = []
res = os.path.join(a.dir, "..", "results", "cases.jsonl")
if os.path.exists(res):
    for s in open(res):
        if s.strip():
            base.append(json.loads(s))
for gd in sorted(glob.glob(os.path.join(G, "grids", f"{cc}_*", "cases_dev.jsonl")))[:8]:
    n = 0
    for s in open(gd):
        if not s.strip():
            continue
        j = json.loads(s)
        e = j.get("entity") if isinstance(j.get("entity"), dict) else j
        e = copy.deepcopy(e)
        e["id"] = j.get("id", "g")
        base.append(e)
        n += 1
        if n >= a.grid_sample:
            break
W = [0, 10000, 30000, 100000, 300000, 1000000, 3000000, 10000000, 30000000, 100000000]
syn = []
for k, w in enumerate(W):
    syn.append({"id": f"s{k}", "household": {"adults": [{"age": 40, "wages": w}], "married": False, "children": []}})
for k, w in enumerate(W[2:8]):
    syn.append({"id": f"c{k}", "household": {"adults": [{"age": 38, "wages": w}, {"age": 36, "wages": w // 3}],
                "married": True, "children": [{"age": 4}, {"age": 9}], "interest": w // 20, "dividends": w // 10,
                "capitalGains": w // 8, "rentalIncome": w // 10}})
    syn.append({"id": f"r{k}", "household": {"adults": [{"age": 70, "wages": 0, "pension": w}], "married": False, "children": []},
                "disposals": [{"asset": "listedShares", "proceeds": w, "cost": w // 2, "heldMonths": 30},
                              {"asset": "home", "proceeds": 3 * w, "cost": w, "heldMonths": 60}],
                "incomes": [{"kind": "dividend", "amount": w // 10, "person": 0}, {"kind": "interest", "amount": w // 20, "person": 0, "foreign": True, "withheld": w // 200}]})
    syn.append({"id": f"k{k}", "entity": "company", "company": {"turnover": 10 * w, "profit": w, "payroll": 3 * w,
                "dividendsPaid": w // 4, "paymentsAbroad": [{"kind": "dividend", "amount": w // 4, "toCompany": True, "stakeBp": 10000},
                {"kind": "royalty", "amount": w // 10, "toCompany": True}, {"kind": "interest", "amount": w // 20}]}})
lines = []
for l in base:
    lines.append(l)
    if "year" not in l or l.get("year") in (2025, 2026):
        lines.append(yearify(l, 2026 if l.get("year") == 2025 else 2025))
for l in syn:
    lines.append(yearify(l, 2025))
    lines.append(yearify(l, 2026))
for i, l in enumerate(lines):
    l["id"] = f"{l.get('id', 'x')}#{i}"
extra = []
if a.extra:
    for s in open(a.extra):
        if s.strip():
            extra.append(json.loads(s))


def run(exe, ls, args):
    inp = "".join(json.dumps(l, ensure_ascii=False) + "\n" for l in ls)
    p = subprocess.run([exe] + args, input=inp.encode(), capture_output=True, timeout=900)
    return p.returncode, p.stdout.decode(errors="replace").splitlines()


out = []
ok = True
for mode, args in (("global", ["--global"]), ("legacy", [])):
    ls = lines if mode == "global" else [l for l in lines if l.get("entity", "household") == "household"]
    if mode == "legacy":
        ls = [dict(l["household"], id=l["id"]) for l in ls if isinstance(l.get("household"), dict)]
    r1, o1 = run(a.old, ls, args)
    r2, o2 = run(a.new, ls, args)
    same = sum(1 for x, y in zip(o1, o2) if x == y)
    diff = [i for i, (x, y) in enumerate(zip(o1, o2)) if x != y]
    good = r1 == r2 and len(o1) == len(o2) == len(ls) and not diff
    ok = ok and good
    out.append(f"{mode}: {len(ls)} lines (years 2025 and 2026), identical {same}, differing {len(diff)}, exit {r1}/{r2}, "
               f"outputs {len(o1)}/{len(o2)}: {'BYTE-IDENTICAL' if good else 'DIFFERENT'}")
    for i in diff[:5]:
        out.append(f"  differs: {ls[i].get('id')}: {o1[i][:300]} | {o2[i][:300]}")
alias = [dict({k: v for k, v in l.items() if k != "cxx"}) for l in extra if l.get("cxx") == "alias"]
if alias:
    r1, o1 = run(a.old, alias, ["--global"])
    r2, o2 = run(a.new, alias, ["--global"])
    diff = [i for i, (x, y) in enumerate(zip(o1, o2)) if x != y]
    good = not diff and len(o1) == len(o2) == len(alias)
    ok = ok and good
    out.append(f"alias (old keys only): {len(alias)} lines, differing {len(diff)}: {'BYTE-IDENTICAL' if good else 'DIFFERENT'}")
    for i in diff[:5]:
        out.append(f"  differs: {alias[i].get('id')}: {o1[i][:300]} | {o2[i][:300]}")
conc = [dict({k: v for k, v in l.items() if k != "cxx"}) for l in extra if l.get("cxx") == "concept"]
if conc:
    r1, o1 = run(a.old, conc, ["--global"])
    r2, o2 = run(a.new, conc, ["--global"])
    out.append(f"concept lines (evidence): {len(conc)}")
    for l, x, y in zip(conc, o1, o2):
        def tot(s):
            try:
                j = json.loads(s)
                return {"net": j.get("net"), "byOecd": j.get("byOecd"), "error": j.get("error")}
            except Exception:
                return s[:200]
        out.append(f"  {l.get('id')}: before {json.dumps(tot(x))} after {json.dumps(tot(y))}")
out.insert(0, f"CXX compat {a.cc}: old {a.old} vs new {a.new}: {'COMPATIBLE' if ok else 'NOT COMPATIBLE'}")
os.makedirs(os.path.dirname(a.out), exist_ok=True)
with open(a.out, "a") as f:
    f.write("\n".join(out) + "\n\n")
print("\n".join(out))
sys.exit(0 if ok else 1)

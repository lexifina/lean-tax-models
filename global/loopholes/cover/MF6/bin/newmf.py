#!/usr/bin/env python3
"""newmf.py <region/cc> <kinds>: give a model without an MF layer one (config cover/MF6/work/cfg/<cc>.json with
"foldRecords": kinds and no other rule), below its concept layers: MF.lean `before` is the model without concept
layers and Main.lean runs <Ns>.HouseholdConcepts.dated (<Ns>.CxxConcepts.wrap (<Ns>.CxeConcepts.wrapD <Ns>.MF.dated))
(the layers it has, MF3's order). Call it under the country locks (mf6cycle.py --new)."""
import json, os, re, sys, subprocess
B = os.path.dirname(os.path.abspath(__file__))
_a = sys.argv
sys.argv = ["x"]
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF3/bin"))
import relayer as R  # noqa
sys.argv = _a
rel, kinds = sys.argv[1], [k for k in sys.argv[2].split(",") if k]
cc = rel.split("/")[1]
lean_dir = f"{R.G}/{rel}/lean"
mains = [os.path.join(dp, "Main.lean") for dp, dn, fn in os.walk(lean_dir) if ".lake" not in dp and "Main.lean" in fn]
mp = [p for p in mains if p.endswith("Global/Main.lean")][0]
ns = os.path.basename(os.path.dirname(mp))
src = open(mp).read()
assert f"{ns}.MF.dated" not in src, "already has an MF layer"
i, j = R.main_arg(src)
ws, core = R.decompose(src[i:j], ns, lean_dir)
kinds_l = [k for k, _ in ws]
cp = f"{R.COVER}/MF6/work/cfg/{cc}.json"
os.makedirs(os.path.dirname(cp), exist_ok=True)
names = {"interest": "interest", "dividend": "dividends", "rent": "rent"}
if not os.path.exists(cp):
    cfg = {"doc": (f"{cc.upper()}: `incomes[]` records of the kinds no family of this model reads ("
                   + ", ".join(kinds) + ") are added to the household's aggregates the income tax sees (MF6; BS9 item 9, MF4's "
                   "records scan): the composer lands such income as aggregates for this model, and the same amount given "
                   "as a record was taxed 0. No other correction."),
           "fixes": [], "foldRecords": kinds, "foldStyle": "after"}
    json.dump(cfg, open(cp, "w"), indent=1, ensure_ascii=False)
    open(cp, "a").write("\n")
mfp = os.path.join(os.path.dirname(mp), "MF.lean")
r = subprocess.run(["python3", f"{B}/mf_gen.py", rel, "--check", "--base", core, "--out", mfp], capture_output=True, text=True)
if r.returncode != 0:
    raise SystemExit("gen failed: " + r.stderr[-800:])
new_expr = R.canonical(kinds_l, ns, f"{ns}.MF.dated")
new_main = src[:i] + new_expr + src[j:]
lines = new_main.splitlines()
last = max(k for k, l in enumerate(lines) if l.startswith("import "))
lines.insert(last + 1, f"import {ns}.MF")
lines.insert(last + 2, f"-- statutory corrections (cover/MF6): {ns}.MF.dated wraps {core}; concept layers build on it (MF3 order)")
open(mp, "w").write("\n".join(lines) + "\n")
print(json.dumps({"ns": ns, "core": core, "layers": kinds_l, "main_expr": new_expr}))

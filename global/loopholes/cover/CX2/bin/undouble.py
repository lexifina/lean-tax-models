#!/usr/bin/env python3
"""undouble.py <region/cc>: Main.lean wraps `<Ns>.CxxConcepts.wrap` around `<Ns>.MF.dated`, whose `before` already
applies `CxxConcepts.wrap`, so the cross-border concept family ran twice. Remove the outer wrap (and a duplicate
import), rebuild, check compat (lines without concept keys byte-identical) and record a line with a CXX key.
Run under both locks (done here). Reverts on a failed build or compat."""
import fcntl, json, os, re, shutil, subprocess, sys

G = os.path.expanduser("global")
L = f"{G}/loopholes/cover"
X = f"{L}/CX2"
sys.path.insert(0, f"{L}/CXE/bin")
import compat as cxe_compat  # noqa: E402

reg = sys.argv[1]
cc = os.path.basename(reg).upper()
root = f"{G}/{reg}/lean"
locks = []
for name in (cc.lower(), cc):
    f = open(f"{L}/locks/{name}.lock", "w")
    fcntl.flock(f, fcntl.LOCK_EX)
    locks.append(f)
main = [os.path.join(root, d, "Main.lean") for d in os.listdir(root) if d.endswith("Global") and os.path.exists(os.path.join(root, d, "Main.lean"))][0]
ns = os.path.basename(os.path.dirname(main))
src = open(main, encoding="utf-8").read()
mf = open(os.path.join(os.path.dirname(main), "MF.lean"), encoding="utf-8").read()
mf_code = "\n".join(l for l in mf.split("\n") if not l.lstrip().startswith("--"))
if f"{ns}.CxxConcepts.wrap" not in mf_code:
    sys.exit(f"{cc}: MF.lean does not apply CxxConcepts.wrap; nothing to do")
pat = re.compile(r"\(" + re.escape(f"{ns}.CxxConcepts.wrap ") + r"(" + re.escape(f"{ns}.MF.dated") + "|" + re.escape(f"({ns}.HouseholdConcepts.dated {ns}.MF.dated)") + r")\)")
lines = src.split("\n")
hits = [i for i, l in enumerate(lines) if not l.lstrip().startswith("--") and pat.search(l)]
if len(hits) != 1:
    sys.exit(f"{cc}: outer wrap found {len(hits)} times")
new_lines = []
seen = False
for i, l in enumerate(lines):
    if i == hits[0]:
        l = pat.sub(r"\1", l)
    if l.strip() == f"import {ns}.CxxConcepts":
        if seen:
            continue
        seen = True
    new_lines.append(l)
new = "\n".join(new_lines)
meta = json.load(open(f"{L}/data/meta.json"))[cc]
exe = meta["exe"]
os.makedirs(f"{X}/backup", exist_ok=True)
shutil.copy(main, f"{X}/backup/{cc.lower()}.Main.lean.double")
pre = exe + ".cx2pre"
shutil.copy(exe, pre)
open(main, "w", encoding="utf-8").write(new)
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
exe_name = os.path.basename(exe)


def revert(msg):
    shutil.copy(f"{X}/backup/{cc.lower()}.Main.lean.double", main)
    shutil.copy(pre, exe)
    os.remove(pre)
    sys.exit(f"{cc}: {msg}: reverted")


b = subprocess.run(["nice", "-n", "10", "taskset", "-c", sys.argv[2] if len(sys.argv) > 2 else "0-3", "timeout", "2400", "lake", "build", exe_name],
                   cwd=root, env=env, capture_output=True, text=True)
open(f"{X}/logs/{cc.lower()}.undouble.log", "w").write(b.stdout + b.stderr)
if b.returncode != 0:
    revert("build failed")


def run(e, ls):
    return subprocess.run(["nice", "-n", "10", e, "--global"], input="\n".join(ls) + "\n", capture_output=True, text=True, timeout=1800).stdout


grid = cxe_compat.grid(cc)
a, bb = run(pre, grid), run(exe, grid)
diff = sum(1 for p, q in zip(a.splitlines(), bb.splitlines()) if p != q) + abs(len(a.splitlines()) - len(bb.splitlines()))
fx = meta.get("fx") or 1
probe = [json.dumps({"id": f"cxx-{y}", "year": y, "adults": [{"age": 45, "wages": int(2e5 * fx), "yearsResident": 0,
                     "yearsNonResidentBefore": 10, "inboundRegimeElected": True, "departureDate": f"{y}-06-30"}],
                     "assets": [{"kind": "unlistedShares", "value": int(4e6 * fx), "cost": int(1e6 * fx), "stakeBp": 3000}]}) for y in (2025, 2026)]
pa, pb = run(pre, probe).splitlines(), run(exe, probe).splitlines()
cx = lambda l: [(t["tax"], t["due"]) for t in json.loads(l).get("taxes", []) if "(adult" in t["tax"] or "xit" in t["tax"] or "departure" in t["tax"].lower()]
rep = [f"# {cc}: Main.lean ran CxxConcepts.wrap around MF.dated, which applies it already (the cross-border family ran twice)",
       f"fix: outer wrap removed in {main} (backup CX2/backup/{cc.lower()}.Main.lean.double)",
       f"compat grid (CXE grid: cases + company grid + household line, both years): {len(grid)} lines, different {diff}",
       "RESULT: " + ("byte-identical" if diff == 0 and a == bb else "DIFFERENT")]
for p, q in zip(pa, pb):
    rep.append(f"probe with CXX keys: before total {json.loads(p).get('total')} {cx(p)}")
    rep.append(f"probe with CXX keys: after  total {json.loads(q).get('total')} {cx(q)}")
open(f"{X}/compat/{cc.lower()}.undouble.txt", "w").write("\n".join(rep) + "\n")
if not (diff == 0 and a == bb):
    revert("compat differs")
os.remove(pre)
with open(f"{X}/evidence.jsonl", "a") as f:
    f.write(json.dumps({"cc": cc, "concept": "cxx-layer-once", "keys": ["yearsResident", "departureDate"], "by": "CX2",
                        "statute": "wiring fix: the CXX concept family applied once (MF.dated already wraps it)",
                        "probe": json.loads(probe[1]), "before": cx(pa[1]) if len(pa) > 1 else None, "after": cx(pb[1]) if len(pb) > 1 else None,
                        "total_before": json.loads(pa[1]).get("total") if len(pa) > 1 else None,
                        "total_after": json.loads(pb[1]).get("total") if len(pb) > 1 else None}, ensure_ascii=False) + "\n")
print("\n".join(rep))

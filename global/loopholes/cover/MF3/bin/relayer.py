#!/usr/bin/env python3
"""relayer.py <region/cc> [--dry]: put the concept layers (CxeConcepts.wrapD, CxxConcepts.wrap, HouseholdConcepts.dated)
above the MF layer, each once: MF.lean `before` becomes the model without concept layers, and Main.lean runs
  HouseholdConcepts.dated (CxxConcepts.wrap (CxeConcepts.wrapD MF.dated))   (the layers the model has, in this order)
so the company concepts rebuild the company record before MF's corrections are applied to it, and the household
concept rules re-run a model that carries MF's corrections (and the CXX/CXE layers).

Cycle under both country locks: back up Main.lean / MF.lean / exe, rewrite, lake build, then old exe against new exe
on every test set (check_model_2025 inputs and their 2026 copies, MF probe and extra lines, CXE company grid, CXH grid
and legacy lines, the concept pairs of CXH/CXE/CX2/CX3/CXX evidence). A moved line without a concept key restores the
model. Moved concept lines are written to work/moved/<cc>.json with the MF fix triggers that hold on them.
"""
import json, os, re, sys, subprocess, fcntl, time, shutil, copy, glob
G = os.path.expanduser("global")
COVER = f"{G}/loopholes/cover"
MF3 = f"{COVER}/MF3"
META = json.load(open(f"{COVER}/data/meta.json"))
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"], LEAN_NUM_THREADS="4")
sys.path.insert(0, f"{G}/y2026/tools")
sys.path.insert(0, f"{COVER}/MF/bin")
sys.path.insert(0, f"{COVER}/MF2/bin")
sys.path.insert(0, f"{COVER}/CXE/bin")
sys.path.insert(0, f"{COVER}/CXH/bin")
sys.path.insert(0, f"{COVER}/CXF/bin")
import check_model_2025 as cm  # noqa
import mf_probe  # noqa
import mf_diff  # noqa
import compat  # noqa
import grid  # noqa
import cycle as cxf  # noqa
c21 = cm.c21

KIND = {"CxxConcepts.wrap": "cxx", "CxeConcepts.wrapD": "cxe", "HouseholdConcepts.dated": "hh", "HouseholdConcepts.outer": "hh"}
ORDER = [("hh", "HouseholdConcepts.dated"), ("cxx", "CxxConcepts.wrap"), ("cxe", "CxeConcepts.wrapD")]
CKEYS = sorted({json.loads(l)["key"] for l in open(f"{COVER}/registry/inputs.jsonl") if json.loads(l).get("concept")})


def log(cc, msg):
    os.makedirs(f"{MF3}/work/log", exist_ok=True)
    with open(f"{MF3}/work/log/{cc}.log", "a") as f:
        f.write(time.strftime("%H:%M:%S ") + msg + "\n")


def one_arg(s, i):
    while s[i] in " \t\n":
        i += 1
    if s[i] == "(":
        dep, j = 0, i
        while True:
            dep += {"(": 1, ")": -1}.get(s[j], 0)
            j += 1
            if dep == 0:
                return i, j
    j = i
    while j < len(s) and re.match(r"[\w.]", s[j]):
        j += 1
    return i, j


def main_arg(s):
    k = s.find("def main")
    mm = re.compile(r"(?:datedMain|periodMain|headingMain|gainsMain)\s").search(s, k)
    _, j1 = one_arg(s, mm.end())
    return one_arg(s, j1)


def decompose(e, ns, lean_dir):
    """expression -> (wrappers outer->inner as (kind, text), core)"""
    e = e.strip()
    ws = []
    while True:
        if e.startswith("(") and e.endswith(")"):
            inner = e[1:-1].strip()
            m = re.match(r"([\w.]+)\s+(.*)$", inner, re.S)
            if not m:
                raise ValueError("cannot parse " + e)
            f, arg = m.group(1), m.group(2).strip()
            short = f[len(ns) + 1:] if f.startswith(ns + ".") else f
            if short not in KIND:
                raise ValueError("unknown wrapper " + f)
            ws.append((KIND[short], short))
            e = arg
            continue
        if e == f"{ns}.CxeConcepts.dated":
            src = open(f"{lean_dir}/{ns}/CxeConcepts.lean").read()
            m = re.search(r"^def dated : DatedModel := wrapD ([\w.]+)\s*$", src, re.M)
            if not m:
                raise ValueError("CxeConcepts.dated not recognised")
            ws.append(("cxe", "CxeConcepts.wrapD"))
            e = m.group(1)
            continue
        return ws, e


def canonical(kinds, ns, core):
    e = core
    for k, f in reversed(ORDER):
        if k in kinds:
            e = f"({ns}.{f} {e})"
    return e


def has_concept(x):
    if isinstance(x, dict):
        return any(k in CKEYS or has_concept(v) for k, v in x.items())
    if isinstance(x, list):
        return any(has_concept(v) for v in x)
    return False


def evidence_lines(cc):
    out = []
    for f in ("CXE", "CX3", "CX2"):
        p = f"{COVER}/{f}/evidence.jsonl"
        if not os.path.exists(p):
            continue
        for l in open(p):
            j = json.loads(l)
            if j.get("cc") != cc:
                continue
            for side in ("line_a", "line_b"):
                ln = j.get(side)
                if isinstance(ln, dict):
                    ln = dict(ln); ln.setdefault("year", int(j.get("year", 2025)))
                    if "company" in ln and "household" not in ln:
                        ln.setdefault("entity", "company")
                    out.append(ln)
    p = f"{COVER}/CXX/evidence.jsonl"
    for l in open(p):
        j = json.loads(l)
        if j.get("country") == cc and isinstance(j.get("line_with"), dict):
            ln = dict(j["line_with"]); ln.setdefault("year", int(j.get("year", 2025)))
            out.append(ln)
    return out


def test_sets(rel, cc):
    d = f"{G}/{rel}/lean"
    sets = []
    for name, args, data in cm.inputs(d):
        sets.append((name, args, data))
        if "--global" in args:
            sets.append((name + "@2026", args, "".join(mf_diff.to2026(l) + "\n" for l in data.splitlines() if l.strip())))
    J = lambda ls: "".join(json.dumps(l) + "\n" for l in ls)
    pl = []
    for y in (2025, 2026):
        try:
            pl += mf_probe.lines_for(cc, y)[2]
        except Exception:
            pass
    sets.append(("mf_probe", ["--global"], J(pl)))
    for who in ("MF", "MF2", "MF3"):
        fx = f"{COVER}/{who}/work/cfg/{cc.lower()}.fixes.json"
        if os.path.exists(fx):
            fj = json.load(open(fx))
            for i, ex in enumerate(fj.get("_extra_lines", [])):
                sets.append((f"{who}_extra{i}", ["--global"], J(ex)))
            for y, ls in fj.get("_probe_lines", {}).items():
                sets.append((f"{who}_probe{y}", ["--global"], "".join(l + "\n" for l in ls)))
    sets.append(("cxe_grid", ["--global"], "".join(l + "\n" for l in compat.grid(cc))))
    fxr = META[cc].get("fx") or 1.0
    gl = grid.lines(fxr)
    for y in (2025, 2026):
        sets.append((f"cxh_grid{y}", ["--global"], J([dict(l, year=y) for l in gl])))
    sets.append(("cxh_legacy", [], J(grid.legacy_lines(fxr))))
    sp = f"{COVER}/CXH/specs/{cc}.lean"
    if os.path.exists(sp):
        try:
            sets.append(("cxh_pairs", ["--global"], J([p[2] for p in cxf.probe_lines(cc, open(sp).read(), fxr)])))
        except Exception as ex:
            log(cc, f"cxh pairs not built: {ex}")
    ev = evidence_lines(cc)
    if ev:
        sets.append(("concept_evidence", ["--global"], J(ev)))
    return sets


def triggers(cc):
    tr = {}
    for who in ("MF", "MF2", "MF3"):
        fx = f"{COVER}/{who}/work/cfg/{cc.lower()}.fixes.json"
        if os.path.exists(fx):
            for k, v in json.load(open(fx)).items():
                if not k.startswith("_") and v.get("trigger"):
                    tr[f"{who}:{k}"] = v["trigger"]
    return tr


def compare(rel, cc, old, new):
    sets = test_sets(rel, cc)
    trig = triggers(cc)
    res = {"sets": [], "regress": [], "moved_concept": [], "lines": 0}
    for name, args, data in sets:
        ins = [l.strip() for l in data.splitlines() if l.strip()]
        o = [l for l in c21.run([old] + args, data)[1].splitlines() if l.strip()]
        n = [l for l in c21.run([new] + args, data)[1].splitlines() if l.strip()]
        row = {"set": name, "lines": len(o), "moved": 0, "moved_concept": 0}
        if len(o) != len(n):
            res["regress"].append({"set": name, "why": f"line count {len(o)} -> {len(n)}"})
        for k, (x, y) in enumerate(zip(o, n)):
            res["lines"] += 1
            if x == y:
                continue
            row["moved"] += 1
            try:
                inp = json.loads(ins[k])
            except Exception:
                inp = None
            jo, jn = json.loads(x), json.loads(y)
            co, cn = mf_diff.charges(jo), mf_diff.charges(jn)
            ch = {"|".join(kk): [co.get(kk), cn.get(kk)] for kk in set(co) | set(cn) if co.get(kk) != cn.get(kk)}
            rec = {"set": name, "line": k + 1, "id": jo.get("id"), "total": [jo.get("total"), jn.get("total")],
                   "charges": ch, "input": ins[k][:700]}
            if inp is not None and has_concept(inp):
                c = mf_diff.ctx(ins[k])
                rec["mf_triggers"] = [f for f, t in trig.items() if c and _ev(t, c)]
                rec["keys"] = sorted(k2 for k2 in CKEYS if k2 in ins[k])
                row["moved_concept"] += 1
                res["moved_concept"].append(rec)
            else:
                res["regress"].append(rec)
        res["sets"].append(row)
    return res


def _ev(t, c):
    try:
        return bool(eval(t, {}, c))
    except Exception:
        return False


def build(lean_dir, exe_name, cc, tag):
    r = subprocess.run(["nice", "-n", "10", "timeout", "1800", "lake", "build", exe_name], cwd=lean_dir, env=ENV,
                       capture_output=True, text=True)
    open(f"{MF3}/work/log/{cc}.{tag}.build.txt", "w").write((r.stdout + r.stderr)[-6000:])
    return r.returncode


def main():
    rel = sys.argv[1]
    dry = "--dry" in sys.argv
    cc = rel.split("/")[1].upper()
    lean_dir = f"{G}/{rel}/lean"
    mains = [p for p in glob.glob(f"{lean_dir}/*Global/Main.lean")]
    assert len(mains) == 1, mains
    mp = mains[0]
    ns = os.path.basename(os.path.dirname(mp))
    mfp = f"{os.path.dirname(mp)}/MF.lean"
    exe = META[cc]["exe"]
    exe_name = os.path.basename(exe)
    locks = []
    if not dry:
        for nm in sorted({cc.lower(), cc}):
            lk = open(f"{COVER}/locks/{nm}.lock", "a")
            t0 = time.time()
            fcntl.flock(lk, fcntl.LOCK_EX)
            locks.append(lk)
        log(cc, f"locked after {time.time() - t0:.0f}s")
    try:
        msrc, fsrc = open(mp).read(), open(mfp).read()
        mb = re.search(r"^-- base: (.*)$", fsrc, re.M)
        old_fmt = None
        if mb:
            base = mb.group(1).strip()
            assert f"def before : DatedModel := {base}\n" in fsrc
        else:
            old_fmt = re.search(r"^def dated : DatedModel := \{ ([\w.]+) with base := withMF \1\.base, years := \1\.years\.map withMF \}$", fsrc, re.M)
            base = old_fmt.group(1)
        iw, core = decompose(base, ns, lean_dir)
        i, j = main_arg(msrc)
        marg = msrc[i:j]
        ow, mcore = decompose(marg, ns, lean_dir)
        info = {"cc": cc, "ns": ns, "mf_base": base, "main_arg": marg, "inner": [w[1] for w in iw],
                "outer": [w[1] for w in ow], "core": core}
        if mcore != f"{ns}.MF.dated":
            info["skip"] = "Main does not run MF.dated at its core"
            print(json.dumps(info)); return 2
        if not iw:
            info["skip"] = "no concept layer below MF"
            print(json.dumps(info)); return 0
        kinds = [w[0] for w in iw] + [w[0] for w in ow]
        dup = sorted({k for k in kinds if kinds.count(k) > 1})
        if "hh" in dup and any(w[1] == "HouseholdConcepts.outer" for w in ow) and kinds.count("hh") == 2:
            dup.remove("hh")   # TH: the outer form takes the inner family out
        info["applied_twice"] = dup
        new_arg = canonical(set(kinds), ns, f"{ns}.MF.dated")
        info["new_main_arg"] = new_arg
        info["new_base"] = core
        if old_fmt:
            nf = fsrc.replace(old_fmt.group(0), f"-- base: {core}\ndef before : DatedModel := {core}\n\n"
                              f"def dated : DatedModel := {{ before with base := withMF before.base, years := before.years.map withMF }}")
        else:
            nf = fsrc.replace(f"-- base: {base}\n", f"-- base: {core}\n").replace(
                f"def before : DatedModel := {base}\n", f"def before : DatedModel := {core}\n")
        nm = msrc[:i] + new_arg + msrc[j:]
        ls = nm.split("\n")
        ls = [l for l in ls if not l.startswith("-- household concepts (CXH engine, set outermost by CXF)")
              and not l.startswith("-- concept layers (MF3)")]
        ls = [(f"-- statutory corrections (cover/MF): {ns}.MF.dated wraps {core}; concept layers go above it"
               if l.startswith("-- statutory corrections (cover/MF)") else l) for l in ls]
        at = max(k for k, l in enumerate(ls) if l.startswith("import ") or l.startswith("-- statutory corrections")) + 1
        ls.insert(at, f"-- concept layers (MF3, {time.strftime('%Y-%m-%d')}): each applied once, above the MF layer: "
                      f"{new_arg}; the company concepts rebuild the company record before MF's corrections apply to it, "
                      f"and the household concept rules re-run the model with MF's corrections; build further layers on this expression")
        nm = "\n".join(ls)
        if dry:
            print(json.dumps(info)); return 0
        bk = f"{MF3}/work/bak/{cc.lower()}"
        os.makedirs(bk, exist_ok=True)
        open(f"{bk}/Main.lean", "w").write(msrc); open(f"{bk}/MF.lean", "w").write(fsrc)
        if not os.path.exists(exe + ".preMF3"):
            shutil.copy2(exe, exe + ".preMF3")
        shutil.copy2(exe, exe + ".beforeL")
        open(mfp, "w").write(nf); open(mp, "w").write(nm)
        t0 = time.time()
        rc = build(lean_dir, exe_name, cc, "relayer")
        info["build"] = [rc, round(time.time() - t0)]
        def restore(why):
            open(mfp, "w").write(fsrc); open(mp, "w").write(msrc)
            rc2 = build(lean_dir, exe_name, cc, "restore")
            log(cc, f"restored ({why}) rebuild rc={rc2}")
            info["restored"] = [why, rc2]
        if rc != 0:
            restore("build failed")
            print(json.dumps(info)); return 5
        res = compare(rel, cc, exe + ".beforeL", exe)
        info["lines"] = res["lines"]; info["regress"] = len(res["regress"]); info["moved_concept"] = len(res["moved_concept"])
        info["unexplained_concept"] = sum(1 for r in res["moved_concept"] if not r["mf_triggers"])
        os.makedirs(f"{MF3}/work/moved", exist_ok=True)
        json.dump({"info": info, **res}, open(f"{MF3}/work/moved/{cc.lower()}.json", "w"), indent=1)
        if res["regress"]:
            restore(f"{len(res['regress'])} lines without concept keys moved")
            print(json.dumps(info)); return 6
        log(cc, "ok " + json.dumps(info))
        print(json.dumps(info)); return 0
    finally:
        for lk in locks:
            fcntl.flock(lk, fcntl.LOCK_UN)


if __name__ == "__main__":
    sys.exit(main())

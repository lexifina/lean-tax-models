#!/usr/bin/env python3
"""CXF: rebuild one country's household-concept module (CXH engine + specs/<CC>.lean) under both country locks.

Usage: python3 bin/cycle.py CC [--changed k1,k2] [--note TEXT]
  engine: cover/CXH/bin/engine.lean; spec: cover/CXH/specs/<CC>.lean
  before/after: CXH grid (global 2025, 2026, legacy; no concept key: must be byte-identical), every concept pair of
  the spec (only keys in --changed may move) and the extra pairs of bin/extra.json for the country.
  writes: compat/<CC>.txt, evidence.jsonl (CXF), CXH/evidence.jsonl (the country's lines refreshed), log/<CC>.log,
  registry lines (by CXF) where a spec now cites a different statute.
"""
import os, sys, json, re, subprocess, fcntl, time, hashlib, copy

HOME = os.path.expanduser("~")
COVER = os.path.join(HOME, "cmp20/global/loopholes/cover")
CXH = os.path.join(COVER, "CXH")
CXF = os.path.join(COVER, "CXF")
META = json.load(open(os.path.join(COVER, "data/meta.json")))
ENV = dict(os.environ, PATH=os.path.join(HOME, ".elan/bin") + ":" + os.environ["PATH"])
sys.path.insert(0, os.path.join(CXH, "bin"))
import grid  # noqa: E402
from reg import keys_of  # noqa: E402


def statutes(spec):
    """{key: statute} of the spec; for a statute chosen per year (inCite y26 old new), the 2026 text."""
    st = keys_of(spec)
    for blk in re.split(r"\n  \{", spec):
        km = re.search(r'key := "([^"]+)"', blk)
        sm = re.search(r'statute := inCite y26 "([^"]+)"\s+"([^"]+)"', blk)
        if km and sm and not st.get(km.group(1)):
            st[km.group(1)] = "2026: " + sm.group(2) + " | 2025: " + sm.group(1)
    return st


def log(cc, msg):
    with open(os.path.join(CXF, "log", cc + ".log"), "a") as f:
        f.write(time.strftime("%Y-%m-%dT%H:%M:%SZ ", time.gmtime()) + msg + "\n")


def model_dir(cc):
    exe = META[cc]["exe"]
    lean = exe.split("/.lake/")[0]
    lib = os.path.basename(exe)
    libdir = [d for d in os.listdir(lean) if d.lower() == lib and os.path.isdir(os.path.join(lean, d))]
    return lean, libdir[0], exe


def run_exe(exe, lines, args):
    inp = "".join(json.dumps(l, separators=(",", ":")) + "\n" for l in lines)
    r = subprocess.run(["nice", "-n", "10", exe, *args], input=inp, capture_output=True, text=True, timeout=1800)
    return r.stdout, r.returncode


def total(o):
    try:
        j = json.loads(o)
    except Exception:
        return None
    if "byOecd" not in j:
        return None
    return sum(v for v in j["byOecd"].values())


def probe_lines(cc, spec, fx):
    """Concept pairs of the spec and the extra pairs, both years: [(tag, key, line)]."""
    st = statutes(spec)
    pairs = grid.pairs(fx, [k for k in st])
    extra = json.load(open(os.path.join(CXF, "bin", "extra.json"))).get(cc, [])
    U = lambda usd: int(round(usd * fx))
    out = []
    for y in (2025, 2026):
        for k, (p, w) in pairs.items():
            out.append((f"pair:{k}:{y}:plain", k, dict(p, year=y, id=f"{cc}-{k}-{y}-plain")))
            out.append((f"pair:{k}:{y}:concept", k, dict(w, year=y, id=f"{cc}-{k}-{y}-concept")))
        for n, e in enumerate(extra):
            def conv(h):
                h = copy.deepcopy(h)
                for a in h.get("adults", []):
                    for f in list(a):
                        if f not in ("age",) and isinstance(a[f], (int, float)) and not isinstance(a[f], bool):
                            a[f] = U(a[f])
                for f in list(h):
                    if f not in ("adults", "children", "married") and isinstance(h[f], (int, float)) and not isinstance(h[f], bool):
                        h[f] = U(h[f])
                for c in h.get("children", []):
                    for f in list(c):
                        if f != "age" and isinstance(c[f], (int, float)) and not isinstance(c[f], bool):
                            c[f] = U(c[f])
                return h
            for side in ("plain", "concept"):
                ln = {"schema": "global/2.0", "household": conv(e[side]), "year": y, "id": f"{cc}-x{n}-{y}-{side}"}
                if e.get("incomes_" + side):
                    ln["incomes"] = [dict(i, amount=U(i["amount"])) for i in e["incomes_" + side]]
                out.append((f"extra:{n}:{y}:{side}", e["key"], ln))
    return out


def snapshot(exe, gl, legacy, probes):
    g = {y: run_exe(exe, [dict(l, year=y) for l in gl], ["--global"]) for y in (2025, 2026)}
    l = run_exe(exe, legacy, [])
    po, _ = run_exe(exe, [p[2] for p in probes], ["--global"])
    return g, l, po.splitlines()


def main():
    cc = sys.argv[1]
    changed = set()
    if "--changed" in sys.argv:
        changed = set(sys.argv[sys.argv.index("--changed") + 1].split(","))
    note = sys.argv[sys.argv.index("--note") + 1] if "--note" in sys.argv else ""
    lean, lib, exe = model_dir(cc)
    fx = META[cc].get("fx") or 1.0
    gl, legacy = grid.lines(fx), grid.legacy_lines(fx)
    spec = open(os.path.join(CXH, "specs", cc + ".lean")).read()
    engine = open(os.path.join(CXH, "bin", "engine.lean")).read()
    ns = f"{lib}.HouseholdConcepts"
    module = engine.replace("__NS__", ns) + "\n" + spec.replace("__NS__", ns)
    if "def dated" not in spec:
        module += f"\nnamespace {ns}\nopen TaxKernel TaxKernel.Global Lean\n\ndef dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d\n" \
                  f"def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m\n" \
                  f"def outer (d : DatedModel) : DatedModel := outerDated rules25 rules26 disp25 disp26 d\n\nend {ns}\n"
    chk = os.path.join(CXF, "tmp", f"check_{cc.replace('-', '_')}.lean")
    open(chk, "w").write(module.replace(ns, "CxfCheck"))
    r = subprocess.run(["nice", "-n", "10", "timeout", "600", "lake", "env", "lean", chk], cwd=os.path.join(HOME, "cmp20/kernel"),
                       env=ENV, capture_output=True, text=True)
    if r.returncode != 0:
        print(f"{cc}: CHECK FAILED " + (r.stdout + r.stderr)[-2500:])
        return
    modpath = os.path.join(lean, lib, "HouseholdConcepts.lean")
    mainpath = os.path.join(lean, lib, "Main.lean")
    locks = []
    for nm in ([cc.lower()] + ([cc] if cc != cc.lower() else [])):
        lk = open(os.path.join(COVER, "locks", nm + ".lock"), "a")
        t0 = time.time()
        fcntl.flock(lk, fcntl.LOCK_EX)
        log(cc, f"lock {nm} after {time.time() - t0:.0f}s")
        locks.append(lk)
    try:
        main_src = open(mainpath).read()
        if f"import {lib}.HouseholdConcepts" not in main_src:
            print(f"{cc}: Main.lean does not import the household module; not touched")
            return
        mline = [l.strip() for l in main_src.split("\n") if re.match(r"\s*TaxKernel\.Global\.\w+Main\s", l)]
        mf = [l.strip() for l in main_src.split("\n") if l.startswith("-- statutory corrections")]
        probes = probe_lines(cc, spec, fx)
        base_g, base_l, base_p = snapshot(exe, gl, legacy, probes)
        old_mod = open(modpath).read()
        new_main_src = main_src
        if "--outer" in sys.argv and f"{lib}.HouseholdConcepts.outer" not in main_src:
            ls_ = main_src.split("\n")
            ix = [k for k, l in enumerate(ls_) if re.match(r"\s*TaxKernel\.Global\.\w+Main\s", l)]
            m_ = re.match(r"(\s*TaxKernel\.Global\.\w+Main\s+legacyMain\s+)(\S+)(\s.*)$", ls_[ix[0]]) if len(ix) == 1 else None
            if not m_:
                print(f"{cc}: --outer: main call not recognised; not touched")
                return
            ls_[ix[0]] = m_.group(1) + f"({lib}.HouseholdConcepts.outer {m_.group(2)})" + m_.group(3)
            at = ix[0] - 1 if ls_[ix[0] - 1].startswith("def main") else ix[0]
            ls_.insert(at, f"-- household concepts (CXH engine, set outermost by CXF): {lib}.HouseholdConcepts.outer wraps "
                           f"{m_.group(2)} and takes out the household family built inside it, so the concept rules see every layer")
            new_main_src = "\n".join(ls_)
        bk = os.path.join(CXF, "backup", cc)
        os.makedirs(bk, exist_ok=True)
        open(os.path.join(bk, "HouseholdConcepts.lean"), "w").write(old_mod)
        open(os.path.join(bk, "Main.lean"), "w").write(main_src)

        def build():
            r = subprocess.run(["nice", "-n", "10", "timeout", "2400", "lake", "build"], cwd=lean, env=ENV,
                               capture_output=True, text=True)
            return r.returncode, (r.stdout + r.stderr)[-3000:]

        def restore(why):
            open(modpath, "w").write(old_mod)
            open(mainpath, "w").write(main_src)
            rc2, _ = build()
            log(cc, f"restored ({why}); rebuild rc={rc2}")
            return rc2

        open(modpath, "w").write(module)
        if new_main_src != main_src:
            open(mainpath, "w").write(new_main_src)
            log(cc, "Main.lean: household layer set outermost")
        tb = time.time()
        rc, out = build()
        log(cc, f"build rc={rc} in {time.time() - tb:.0f}s")
        if rc != 0:
            open(os.path.join(CXF, "log", cc + ".build.txt"), "w").write(out)
            rc2 = restore("build failed")
            print(f"{cc}: BUILD FAILED (restored, rebuild rc={rc2}); see log/{cc}.build.txt")
            return
        new_g, new_l, new_p = snapshot(exe, gl, legacy, probes)
        if open(mainpath).read() != new_main_src:
            log(cc, "Main.lean changed during the cycle")
        rep = [f"# {cc}: compat of the household-concept module rebuilt by CXF, {time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())}",
               f"model: {lean}/{lib}; HouseholdConcepts.lean replaced (CXH engine with the deduction base and standard-deduction options, spec {cc}.lean); " + ("Main.lean: household layer set outermost" if new_main_src != main_src else "Main.lean untouched"),
               "Main.lean runs: " + ([l.strip() for l in new_main_src.split("\n") if re.match(r"\s*TaxKernel\.Global\.\w+Main\s", l)] or ["?"])[0],
               (mf[0] if mf else "no MF layer comment in Main.lean"),
               f"grid: CXH bin/the build tools, {len(gl)} global lines per year (fx {fx}), {len(legacy)} legacy lines; none gives a concept key"]
        diffs = []
        for y in (2025, 2026):
            a, b = base_g[y][0].splitlines(), new_g[y][0].splitlines()
            nd = sum(1 for x, z in zip(a, b) if x != z) + abs(len(a) - len(b))
            rep.append(f"--global year {y}: {len(a)} lines before, {len(b)} after, {nd} differ; exit {base_g[y][1]} -> {new_g[y][1]}; "
                       f"sha256 before {hashlib.sha256(base_g[y][0].encode()).hexdigest()[:16]} after {hashlib.sha256(new_g[y][0].encode()).hexdigest()[:16]}")
            if nd or not a:
                diffs.append(y)
        a, b = base_l[0].splitlines(), new_l[0].splitlines()
        nd = sum(1 for x, z in zip(a, b) if x != z) + abs(len(a) - len(b))
        rep.append(f"legacy (no --global): {len(a)} lines before, {len(b)} after, {nd} differ; "
                   f"sha256 before {hashlib.sha256(base_l[0].encode()).hexdigest()[:16]} after {hashlib.sha256(new_l[0].encode()).hexdigest()[:16]}")
        if nd:
            diffs.append("legacy")
        moved, unexpected = [], []
        for (tag, k, _), x, z in zip(probes, base_p, new_p):
            if x != z:
                moved.append(tag)
                if k not in changed and not tag.startswith("extra:"):
                    unexpected.append(tag)
        if len(base_p) != len(new_p):
            unexpected.append("probe line count")
        rep.append(f"concept probes (pairs of every concept key of the spec, both years, and extra pairs): {len(probes)} lines; "
                   f"{len(moved)} moved: {' '.join(moved) or 'none'}; keys allowed to move: {' '.join(sorted(changed)) or 'none'}")
        if diffs or unexpected:
            open(os.path.join(CXF, "log", cc + ".diff.txt"), "w").write(
                json.dumps({"grid": [str(d) for d in diffs], "unexpected": unexpected}) + "\n" +
                "\n".join(f"{x}\n{z}" for x, z in zip(base_p, new_p) if x != z)[:20000])
            rc2 = restore(f"compat differs grid={diffs} unexpected={unexpected}")
            print(f"{cc}: COMPAT DIFF grid={diffs} unexpected={unexpected} (restored, rebuild rc={rc2})")
            return
        rep.append("result: grid byte-identical in both years and in legacy mode (the MF-corrected outputs of these lines unchanged); "
                   "concept lines move only for the keys changed")
        if note:
            rep.append("change: " + note)
        open(os.path.join(CXF, "compat", cc + ".txt"), "w").write("\n".join(rep) + "\n")
        st = statutes(spec)
        ev = []
        for i, (tag, k, ln) in enumerate(probes):
            if not tag.endswith(":concept"):
                continue
            if k not in changed and not tag.startswith("extra:"):
                continue
            tp_b, tp_a = total(base_p[i - 1]), total(new_p[i - 1])
            tw_b, tw_a = total(base_p[i]), total(new_p[i])
            ev.append({"concept": k, "country": cc, "year": ln["year"], "provision": st.get(k, ""), "by": "CXF",
                       "probe": tag.rsplit(":", 1)[0], "line_plain": probes[i - 1][2], "line_concept": ln,
                       "total_plain": tp_a, "total_concept": tw_a,
                       "difference": (tw_a - tp_a) if tp_a is not None and tw_a is not None else None,
                       "difference_before": (tw_b - tp_b) if tp_b is not None and tw_b is not None else None,
                       "note": note})
        evp = os.path.join(CXF, "evidence.jsonl")
        keep = [l for l in open(evp)] if os.path.exists(evp) else []
        keep = [l for l in keep if json.loads(l).get("country") != cc]
        with open(evp, "w") as f:
            f.writelines(keep)
            for e in ev:
                f.write(json.dumps(e, ensure_ascii=False) + "\n")
        # CXH evidence: the country's pairs as the module now computes them
        cev = []
        for i, (tag, k, ln) in enumerate(probes):
            if tag.startswith("pair:") and tag.endswith(":concept"):
                tp, tw = total(new_p[i - 1]), total(new_p[i])
                cev.append({"concept": k, "country": cc, "year": ln["year"], "provision": st.get(k, ""), "by": "CXH",
                            "line_plain": probes[i - 1][2], "line_concept": ln, "total_plain": tp, "total_concept": tw,
                            "difference": (tw - tp) if tp is not None and tw is not None else None})
        hp = os.path.join(CXH, "evidence.jsonl")
        hk = [l for l in open(hp) if json.loads(l).get("country") != cc]
        with open(hp, "w") as f:
            f.writelines(hk)
            for e in cev:
                f.write(json.dumps(e, ensure_ascii=False) + "\n")
        rr = subprocess.run([sys.executable, os.path.join(CXF, "bin", "regfix.py"), cc, "--keys", ",".join(sorted(changed)) or "-"],
                            capture_output=True, text=True)
        log(cc, "registry: " + rr.stdout.strip() + rr.stderr.strip()[-500:])
        summ = " ".join(f"{e['probe']}:{e['difference_before']}->{e['difference']}" for e in ev if e["year"] == 2026)
        log(cc, "ok " + summ)
        print(f"{cc}: OK; moved {len(moved)}; 2026 {summ}; registry {rr.stdout.strip()}")
    finally:
        for lk in locks:
            fcntl.flock(lk, fcntl.LOCK_UN)


if __name__ == "__main__":
    main()

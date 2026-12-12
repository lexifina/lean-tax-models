#!/usr/bin/env python3
"""CXH: wire the household concepts into one country model (edit-build-compat cycle under the country lock).

Usage: python3 bin/cycle.py CC [--dry] [--no-build]
  spec: specs/<CC>.lean (rules25 rules26 disp25 disp26), engine: bin/engine.lean
  writes: <lean>/<Lib>/HouseholdConcepts.lean, patches <Lib>/Main.lean, compat/<CC>.txt, evidence.jsonl, log/<CC>.log
"""
import os, sys, json, re, subprocess, fcntl, time, hashlib, shutil

HOME = os.path.expanduser("~")
COVER = os.path.join(HOME, "cmp20/global/loopholes/cover")
CXH = os.path.join(COVER, "CXH")
G = os.path.join(HOME, "cmp20/global")
META = json.load(open(os.path.join(COVER, "data/meta.json")))
ENV = dict(os.environ, PATH=os.path.join(HOME, ".elan/bin") + ":" + os.environ["PATH"])


def log(cc, msg):
    os.makedirs(os.path.join(COVER, "CX2", "logs"), exist_ok=True)
    with open(os.path.join(COVER, "CX2", "logs", cc + ".hh.log"), "a") as f:
        f.write(time.strftime("%Y-%m-%dT%H:%M:%SZ ", time.gmtime()) + msg + "\n")


def model_dir(cc):
    exe = META[cc]["exe"]
    lean = exe.split("/.lake/")[0]
    lib = os.path.basename(exe)  # e.g. deglobal
    libdir = [d for d in os.listdir(lean) if d.lower() == lib and os.path.isdir(os.path.join(lean, d))]
    if not libdir:
        raise SystemExit(f"{cc}: no lib dir for {lib} in {lean}")
    return lean, libdir[0], exe


def toks(s):
    out, depth, cur = [], 0, ""
    for ch in s.strip():
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def patch_main(path, lib):
    src = open(path).read()
    mod = f"{lib}.HouseholdConcepts"
    if mod in src:
        return src, False
    lines = src.split("\n")
    idx = [i for i, l in enumerate(lines) if re.match(r"\s*TaxKernel\.Global\.(\w+Main)\s", l)]
    if len(idx) != 1:
        raise SystemExit(f"main call not found uniquely in {path}: {idx}")
    i = idx[0]
    m = re.match(r"(\s*TaxKernel\.Global\.(\w+Main)\s+)(.*)$", lines[i])
    t = toks(m.group(3))
    if len(t) < 3 or t[-1] != "args":
        raise SystemExit(f"unexpected main call: {lines[i]}")
    fn = "model" if m.group(2) == "globalMain" else "dated"
    t[1] = f"({mod}.{fn} {t[1]})"
    lines[i] = m.group(1) + " ".join(t)
    # import after the last import line
    last = max(j for j, l in enumerate(lines) if l.startswith("import "))
    lines.insert(last + 1, f"import {mod}")
    return "\n".join(lines), True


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


def main():
    cc = sys.argv[1]
    dry = "--dry" in sys.argv
    lean, lib, exe = model_dir(cc)
    sys.path.insert(0, os.path.join(CXH, "bin"))
    import grid
    fx = META[cc].get("fx") or 1.0
    gl = grid.lines(fx)
    legacy = grid.legacy_lines(fx)
    spec = open(os.path.join(COVER, "CX2", "specs", cc + ".lean")).read()
    engine = open(os.path.join(CXH, "bin", "engine.lean")).read()
    ns = f"{lib}.HouseholdConcepts"
    module = engine.replace("__NS__", ns) + "\n" + spec.replace("__NS__", ns)
    if "def dated" not in spec:
        module += f"\nnamespace {ns}\nopen TaxKernel TaxKernel.Global Lean\n\ndef dated (d : DatedModel) : DatedModel := wrapDated rules25 rules26 disp25 disp26 d\n" \
                  f"def model (m : GlobalModel) : GlobalModel := wrap rules25 disp25 m\n\nend {ns}\n"
    os.makedirs(os.path.join(COVER, "CX2", "tmp"), exist_ok=True)
    chk = os.path.join(COVER, "CX2", "tmp", f"check_{cc.replace('-', '_')}.lean")
    open(chk, "w").write(module.replace(ns, "CxhCheck"))
    r = subprocess.run(["nice", "-n", "10", "timeout", "600", "lake", "env", "lean", chk], cwd=os.path.join(HOME, "cmp20/kernel"),
                       env=ENV, capture_output=True, text=True)
    if r.returncode != 0:
        print(f"{cc}: CHECK FAILED " + (r.stdout + r.stderr)[-2500:])
        return
    modpath = os.path.join(lean, lib, "HouseholdConcepts.lean")
    mainpath = os.path.join(lean, lib, "Main.lean")
    os.makedirs(os.path.join(COVER, "locks"), exist_ok=True)
    lk = open(os.path.join(COVER, "locks", cc.lower() + ".lock"), "w")
    t0 = time.time()
    fcntl.flock(lk, fcntl.LOCK_EX)
    lk2 = open(os.path.join(COVER, "locks", cc.upper() + ".lock"), "w")
    fcntl.flock(lk2, fcntl.LOCK_EX)
    log(cc, f"lock after {time.time() - t0:.0f}s")
    try:
        base_g = {y: run_exe(exe, [dict(l, year=y) for l in gl], ["--global"]) for y in (2025, 2026)}
        base_l = run_exe(exe, legacy, [])
        old_main = open(mainpath).read()
        old_mod = open(modpath).read() if os.path.exists(modpath) else None
        bk = os.path.join(COVER, "CX2", "backup", "hh_" + cc)
        os.makedirs(bk, exist_ok=True)
        open(os.path.join(bk, "Main.lean"), "w").write(old_main)
        if old_mod is not None:
            open(os.path.join(bk, "HouseholdConcepts.lean"), "w").write(old_mod)
        new_main, _ = patch_main(mainpath, lib)
        if dry:
            print(new_main)
            return

        def restore(why):
            open(mainpath, "w").write(old_main)
            if old_mod is None:
                if os.path.exists(modpath):
                    os.remove(modpath)
            else:
                open(modpath, "w").write(old_mod)
            log(cc, "restored: " + why)

        def build():
            r = subprocess.run(["nice", "-n", "10", "taskset", "-c", "8-11", "timeout", "2400", "lake", "build"], cwd=lean, env=ENV,
                               capture_output=True, text=True)
            return r.returncode, (r.stdout + r.stderr)[-3000:]

        open(modpath, "w").write(module)
        open(mainpath, "w").write(new_main)
        tb = time.time()
        rc, out = build()
        log(cc, f"build rc={rc} in {time.time() - tb:.0f}s")
        if rc != 0:
            open(os.path.join(COVER, "CX2", "logs", cc + ".hh.build.txt"), "w").write(out)
            restore("build failed")
            rc2, _ = build()
            print(f"{cc}: BUILD FAILED (restored, rebuild rc={rc2}); see CX2/logs/{cc}.hh.build.txt")
            return
        new_g = {y: run_exe(exe, [dict(l, year=y) for l in gl], ["--global"]) for y in (2025, 2026)}
        new_l = run_exe(exe, legacy, [])
        diffs = []
        rep = [f"# {cc}: compat of the household concepts (CXH), {time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())}",
               f"model: {lean}/{lib} (HouseholdConcepts.lean added, Main.lean wraps the dated model)",
               f"grid: bin/the build tools, {len(gl)} global lines per year (fx {fx}), {len(legacy)} legacy lines; none gives a concept key"]
        for y in (2025, 2026):
            a, b = base_g[y][0].splitlines(), new_g[y][0].splitlines()
            nd = sum(1 for x, z in zip(a, b) if x != z) + abs(len(a) - len(b))
            rep.append(f"--global year {y}: {len(a)} lines before, {len(b)} after, {nd} differ; exit {base_g[y][1]} -> {new_g[y][1]}; "
                       f"sha256 before {hashlib.sha256(base_g[y][0].encode()).hexdigest()[:16]} after {hashlib.sha256(new_g[y][0].encode()).hexdigest()[:16]}")
            if nd:
                diffs.append(y)
        a, b = base_l[0].splitlines(), new_l[0].splitlines()
        nd = sum(1 for x, z in zip(a, b) if x != z) + abs(len(a) - len(b))
        rep.append(f"legacy (no --global): {len(a)} lines before, {len(b)} after, {nd} differ; "
                   f"sha256 before {hashlib.sha256(base_l[0].encode()).hexdigest()[:16]} after {hashlib.sha256(new_l[0].encode()).hexdigest()[:16]}")
        if nd:
            diffs.append("legacy")
        if diffs:
            open(os.path.join(COVER, "CX2", "logs", cc + ".hh.diff.txt"), "w").write(
                "\n".join(f"{x}\n{z}" for x, z in zip(base_g[2025][0].splitlines(), new_g[2025][0].splitlines()) if x != z)[:20000])
            restore(f"compat differs {diffs}")
            rc2, _ = build()
            print(f"{cc}: COMPAT DIFF {diffs} (restored, rebuild rc={rc2})")
            return
        rep.append("result: byte-identical in both years and in legacy mode")
        os.makedirs(os.path.join(COVER, "CX2", "compat"), exist_ok=True)
        open(os.path.join(COVER, "CX2", "compat", cc + ".hh.txt"), "w").write("\n".join(rep) + "\n")
        # evidence pairs
        keys = re.findall(r'key := "([^"]+)"', spec)
        stats = {}
        for blk in re.split(r"\n  \{", spec):
            km = re.search(r'key := "([^"]+)"', blk)
            sm = re.search(r'statute := "([^"]+)"', blk)
            if km and sm:
                stats.setdefault(km.group(1), sm.group(1))
        pairs = grid.pairs(fx, stats.keys())
        ev = []
        for y in (2025, 2026):
            ls = []
            for k, (p, w) in pairs.items():
                ls += [dict(p, year=y, id=f"{cc}-{k}-{y}-plain"), dict(w, year=y, id=f"{cc}-{k}-{y}-concept")]
            out, _ = run_exe(exe, ls, ["--global"])
            outs = out.splitlines()
            for n, (k, (p, w)) in enumerate(pairs.items()):
                tp, tw = total(outs[2 * n]) if 2 * n < len(outs) else None, total(outs[2 * n + 1]) if 2 * n + 1 < len(outs) else None
                ev.append({"concept": k, "country": cc, "year": y, "provision": stats.get(k, ""), "by": "CX2",
                           "line_plain": ls[2 * n], "line_concept": ls[2 * n + 1], "total_plain": tp, "total_concept": tw,
                           "difference": (tw - tp) if tp is not None and tw is not None else None})
        evp = os.path.join(COVER, "CX2", "evidence.hh.jsonl")
        keep = [l for l in open(evp)] if os.path.exists(evp) else []
        keep = [l for l in keep if json.loads(l).get("country") != cc]
        with open(evp, "w") as f:
            f.writelines(keep)
            for e in ev:
                f.write(json.dumps(e, ensure_ascii=False) + "\n")
        cxh_spec = os.path.join(CXH, "specs", cc + ".lean")
        if os.path.exists(cxh_spec) and not os.path.exists(os.path.join(COVER, "CX2", "backup", "CXH.spec." + cc + ".lean")):
            shutil.copy(cxh_spec, os.path.join(COVER, "CX2", "backup", "CXH.spec." + cc + ".lean"))
        shutil.copy(os.path.join(COVER, "CX2", "specs", cc + ".lean"), cxh_spec)
        summ = " ".join(f"{e['concept']}:{e['difference']}" for e in ev if e["year"] == 2026)
        log(cc, "ok " + summ)
        print(f"{cc}: OK build+compat; 2026 deltas {summ}")
    finally:
        fcntl.flock(lk, fcntl.LOCK_UN)


if __name__ == "__main__":
    main()

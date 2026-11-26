#!/usr/bin/env python3
"""mf4cycle.py <region/cc> <patch.json> <tag> [--restore]
patch.json: [{"file": "<path under the lean dir>", "reps": [[old, new], ...]}]  (each old must occur exactly once)
Under both country locks: back up the files and the exe (.preMF4 once, .beforeP each cycle), patch, lake build, then the
old exe against the new one on every test set of MF3's relayer.py plus MF4's own lines (work/extra/<cc>.jsonl, both
years). A failed build restores the files and rebuilds. Moved lines: work/moved/<cc>.<tag>.json; a summary of moved
charges is printed (charge -> count, examples). --restore puts back the files saved under <tag> and rebuilds."""
import json, os, sys, glob, time, shutil, fcntl, subprocess, collections
MF3B = os.path.expanduser("global/loopholes/cover/MF3/bin")
sys.path.insert(0, MF3B)
import relayer as R  # noqa: E402
MF4 = f"{R.COVER}/MF4"


def build(lean_dir, exe_name, cc, tag):
    os.makedirs(f"{MF4}/work/log", exist_ok=True)
    r = subprocess.run(["nice", "-n", "10", "timeout", "2400", "lake", "build", exe_name], cwd=lean_dir, env=R.ENV,
                       capture_output=True, text=True)
    open(f"{MF4}/work/log/{cc}.{tag}.build.txt", "w").write((r.stdout + r.stderr)[-8000:])
    return r.returncode


def compare(rel, cc, old, new):
    sets = R.test_sets(rel, cc)
    ex = f"{MF4}/work/extra/{cc.lower()}.jsonl"
    if os.path.exists(ex):
        ls = [l.strip() for l in open(ex) if l.strip()]
        sets.append(("mf4_extra", ["--global"], "".join(l + "\n" for l in ls)))
        sets.append(("mf4_extra@2026", ["--global"], "".join(R.mf_diff.to2026(l) + "\n" for l in ls)))
    res = {"sets": [], "moved": [], "lines": 0, "count_changed": []}
    for name, args, data in sets:
        ins = [l.strip() for l in data.splitlines() if l.strip()]
        o = [l for l in R.c21.run([old] + args, data)[1].splitlines() if l.strip()]
        n = [l for l in R.c21.run([new] + args, data)[1].splitlines() if l.strip()]
        row = {"set": name, "lines": len(o), "moved": 0}
        if len(o) != len(n):
            res["count_changed"].append([name, len(o), len(n)])
        for k, (x, y) in enumerate(zip(o, n)):
            res["lines"] += 1
            if x == y:
                continue
            row["moved"] += 1
            try:
                jo, jn = json.loads(x), json.loads(y)
            except Exception:
                res["moved"].append({"set": name, "line": k + 1, "raw": True})
                continue
            co, cn = R.mf_diff.charges(jo), R.mf_diff.charges(jn)
            ch = {"|".join(map(str, kk)): [co.get(kk), cn.get(kk)] for kk in set(co) | set(cn) if co.get(kk) != cn.get(kk)}
            other = sorted(kk for kk in set(jo) | set(jn) if jo.get(kk) != jn.get(kk) and kk not in ("taxes", "total"))
            res["moved"].append({"set": name, "line": k + 1, "id": jo.get("id"), "total": [jo.get("total"), jn.get("total")],
                                 "charges": ch, "otherFields": other, "input": ins[k][:900] if k < len(ins) else None})
        res["sets"].append(row)
    return res


def summary(res):
    c = collections.Counter()
    ex = {}
    for m in res["moved"]:
        ks = tuple(sorted(m.get("charges", {}))) or ("fields:" + ",".join(m.get("otherFields", [])),)
        c[ks] += 1
        ex.setdefault(ks, m)
    out = {"lines": res["lines"], "moved": len(res["moved"]), "count_changed": res["count_changed"], "by_charges": []}
    for ks, n in c.most_common(25):
        e = ex[ks]
        out["by_charges"].append({"charges": list(ks), "n": n, "example": {"set": e["set"], "id": e.get("id"),
                                  "total": e.get("total"), "charges": e.get("charges"), "input": (e.get("input") or "")[:400]}})
    return out


def main():
    rel, pj, tag = sys.argv[1:4]
    restore_only = "--restore" in sys.argv
    cc = rel.split("/")[1].upper()
    lean_dir = f"{R.G}/{rel}/lean"
    exe = R.META[cc]["exe"]
    exe_name = os.path.basename(exe)
    patches = json.load(open(pj)) if not restore_only else []
    locks = []
    for nm in sorted({cc.lower(), cc}):
        lk = open(f"{R.COVER}/locks/{nm}.lock", "a"); fcntl.flock(lk, fcntl.LOCK_EX); locks.append(lk)
    bk = f"{MF4}/work/bak/{cc.lower()}/{tag}"
    info = {"cc": cc, "tag": tag, "start": time.strftime("%H:%M:%S", time.gmtime())}
    try:
        if restore_only:
            for p in glob.glob(f"{bk}/*.orig"):
                rp = open(p + ".path").read()
                shutil.copy2(p, rp)
            info["restore_build"] = build(lean_dir, exe_name, cc, tag + ".restore")
            print(json.dumps(info)); return 0
        os.makedirs(bk, exist_ok=True)
        news = []
        for k, p in enumerate(patches):
            path = f"{lean_dir}/{p['file']}"
            src = open(path).read()
            new = src
            for r in p["reps"]:
                want = r[2] if len(r) > 2 else 1
                if new.count(r[0]) != want:
                    info["skip"] = f"{p['file']}: pattern found {new.count(r[0])} times: {r[0][:80]}"
                    print(json.dumps(info)); return 3
                new = new.replace(r[0], r[1])
            news.append((path, src, new, k))
        for path, src, new, k in news:
            open(f"{bk}/{k}.orig", "w").write(src)
            open(f"{bk}/{k}.orig.path", "w").write(path)
        if not os.path.exists(exe + ".preMF4"):
            shutil.copy2(exe, exe + ".preMF4")
        shutil.copy2(exe, exe + ".beforeP")
        for path, src, new, k in news:
            open(path, "w").write(new)
        t0 = time.time()
        rc = build(lean_dir, exe_name, cc, tag)
        info["build"] = [rc, round(time.time() - t0)]
        if rc != 0:
            for path, src, new, k in news:
                open(path, "w").write(src)
            info["restored"] = build(lean_dir, exe_name, cc, tag + ".restore")
            info["log"] = open(f"{MF4}/work/log/{cc}.{tag}.build.txt").read()[-2500:]
            print(json.dumps(info)); return 5
        res = compare(rel, cc, exe + ".beforeP", exe)
        os.makedirs(f"{MF4}/work/moved", exist_ok=True)
        json.dump({"info": info, **res}, open(f"{MF4}/work/moved/{cc.lower()}.{tag}.json", "w"), indent=1)
        info["summary"] = summary(res)
        info["end"] = time.strftime("%H:%M:%S", time.gmtime())
        print(json.dumps(info, indent=1)); return 0
    finally:
        for lk in locks:
            fcntl.flock(lk, fcntl.LOCK_UN); lk.close()


if __name__ == "__main__":
    sys.exit(main())

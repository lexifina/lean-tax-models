#!/usr/bin/env python3
"""mf6cycle.py <region/cc> <tag> [--gen] [--patch patch.json] [--restore]
Under both country locks: back up MF.lean, Main.lean, patched files and the exe; --gen regenerates MF.lean from the
country's MF config with cover/MF6/bin/mf_gen.py; --patch applies [{"file", "reps": [[old, new(, count)]]}] (paths under
the lean dir); lake build (nice, -j via LEAN_NUM_THREADS=4); a failed build restores and rebuilds. Then the old exe
against the new one on every test set of MF3's relayer.py plus work/extra/<cc>.jsonl (MF4's and MF6's lines, both
years). Moved lines: work/moved/<cc>.<tag>.json. Prints the exe sha256 before/after and a summary of moved charges."""
import json, os, sys, glob, time, shutil, fcntl, subprocess, hashlib
B = os.path.dirname(os.path.abspath(__file__))
MF6 = os.path.dirname(B)
sys.path.insert(0, os.path.expanduser("global/loopholes/cover/MF4/bin"))
_argv = sys.argv
sys.argv = ["x"]
import mf4cycle as M  # noqa: E402
sys.argv = _argv
R = M.R
M.MF4 = MF6


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]


def main():
    rel, tag = sys.argv[1:3]
    gen = "--gen" in sys.argv
    pj = sys.argv[sys.argv.index("--patch") + 1] if "--patch" in sys.argv else None
    cc = rel.split("/")[1].upper()
    lean_dir = f"{R.G}/{rel}/lean"
    exe = R.META[cc]["exe"]
    exe_name = os.path.basename(exe)
    locks = []
    for nm in sorted({cc.lower(), cc}):
        lk = open(f"{R.COVER}/locks/{nm}.lock", "a"); fcntl.flock(lk, fcntl.LOCK_EX); locks.append(lk)
    bk = f"{MF6}/work/bak/{cc.lower()}/{tag}"
    info = {"cc": cc, "tag": tag, "start": time.strftime("%H:%M:%S", time.gmtime())}
    try:
        if "--restore" in sys.argv:
            for p in glob.glob(f"{bk}/*.orig"):
                shutil.copy2(p, open(p + ".path").read())
            info["restore_build"] = M.build(lean_dir, exe_name, cc, tag + ".restore")
            print(json.dumps(info)); return 0
        os.makedirs(bk, exist_ok=True)
        files = set()
        patches = json.load(open(pj)) if pj else []
        for p in patches:
            files.add(f"{lean_dir}/{p['file']}")
        mains = [os.path.join(dp, "Main.lean") for dp, dn, fn in os.walk(lean_dir) if ".lake" not in dp and "Main.lean" in fn]
        mains = [p for p in mains if p.endswith("Global/Main.lean")]
        mfp = os.path.join(os.path.dirname(mains[0]), "MF.lean")
        newk = sys.argv[sys.argv.index("--new") + 1] if "--new" in sys.argv else None
        if newk is not None:
            assert not os.path.exists(mfp), "MF.lean exists"
            files |= {mains[0]}
        if gen:
            files |= {mains[0], mfp}
        saved = {}
        for k, path in enumerate(sorted(files)):
            saved[path] = open(path).read()
            open(f"{bk}/{k}.orig", "w").write(saved[path])
            open(f"{bk}/{k}.orig.path", "w").write(path)
        news = {}
        for p in patches:
            path = f"{lean_dir}/{p['file']}"
            new = news.get(path, saved[path])
            for r in p["reps"]:
                want = r[2] if len(r) > 2 else 1
                if new.count(r[0]) != want:
                    info["skip"] = f"{p['file']}: pattern found {new.count(r[0])} times: {r[0][:80]}"
                    print(json.dumps(info)); return 3
                new = new.replace(r[0], r[1])
            news[path] = new
        if not os.path.exists(exe + ".preMF6"):
            shutil.copy2(exe, exe + ".preMF6")
        shutil.copy2(exe, exe + ".beforeM6")
        info["exe_before"] = sha(exe)
        for path, new in news.items():
            open(path, "w").write(new)
        if gen:
            r = subprocess.run(["python3", f"{B}/mf_gen.py", rel], capture_output=True, text=True)
            info["gen"] = (r.stdout + r.stderr).strip()[-400:]
            if r.returncode != 0:
                for path, src in saved.items():
                    open(path, "w").write(src)
                print(json.dumps(info)); return 4
        if newk is not None:
            r = subprocess.run(["python3", f"{B}/newmf.py", rel, newk], capture_output=True, text=True)
            info["new"] = (r.stdout + r.stderr).strip()[-600:]
            if r.returncode != 0:
                for path, src in saved.items():
                    open(path, "w").write(src)
                if os.path.exists(mfp):
                    os.remove(mfp)
                print(json.dumps(info)); return 4
        t0 = time.time()
        rc = M.build(lean_dir, exe_name, cc, tag)
        info["build"] = [rc, round(time.time() - t0)]
        if rc != 0:
            for path, src in saved.items():
                open(path, "w").write(src)
            if newk is not None and os.path.exists(mfp):
                os.rename(mfp, f"{bk}/MF.lean.failed")
            info["restored"] = M.build(lean_dir, exe_name, cc, tag + ".restore")
            info["log"] = open(f"{MF6}/work/log/{cc}.{tag}.build.txt").read()[-2500:]
            print(json.dumps(info)); return 5
        info["exe_after"] = sha(exe)
        res = M.compare(rel, cc, exe + ".beforeM6", exe)
        os.makedirs(f"{MF6}/work/moved", exist_ok=True)
        json.dump({"info": info, **res}, open(f"{MF6}/work/moved/{cc.lower()}.{tag}.json", "w"), indent=1)
        info["summary"] = M.summary(res)
        info["end"] = time.strftime("%H:%M:%S", time.gmtime())
        print(json.dumps(info, indent=1, ensure_ascii=False)); return 0
    finally:
        for lk in locks:
            fcntl.flock(lk, fcntl.LOCK_UN); lk.close()


if __name__ == "__main__":
    sys.exit(main())

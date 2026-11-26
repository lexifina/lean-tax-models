#!/usr/bin/env python3
"""patchcycle.py <region/cc> <module file name> <patch.json> <tag>: text replacements ([[old, new], ...], each old must
occur exactly once) in <Ns>/<module>, under both country locks: back up, patch, lake build, old exe against new exe on
every test set of relayer.py; a moved line without a concept key (or a failed build) restores the module and rebuilds.
Moved concept lines: work/moved/<cc>.<tag>.json."""
import json, os, sys, glob, time, shutil, fcntl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import relayer as R  # noqa: E402


def main():
    rel, mod, pj, tag = sys.argv[1:5]
    cc = rel.split("/")[1].upper()
    lean_dir = f"{R.G}/{rel}/lean"
    mp = glob.glob(f"{lean_dir}/*Global/Main.lean")[0]
    path = f"{os.path.dirname(mp)}/{mod}"
    exe = R.META[cc]["exe"]
    reps = json.load(open(pj))
    locks = []
    for nm in sorted({cc.lower(), cc}):
        lk = open(f"{R.COVER}/locks/{nm}.lock", "a"); fcntl.flock(lk, fcntl.LOCK_EX); locks.append(lk)
    info = {"cc": cc, "module": mod, "tag": tag}
    try:
        src = open(path).read()
        new = src
        for r in reps:
            o, n = r[0], r[1]
            want = r[2] if len(r) > 2 else 1
            if new.count(o) != want and not (len(r) > 3 and r[3] == "optional" and new.count(o) == 0):
                info["skip"] = f"pattern found {new.count(o)} times: {o[:60]}"
                print(json.dumps(info)); return 3
            new = new.replace(o, n)
        if new == src:
            info["skip"] = "nothing to patch"
            print(json.dumps(info)); return 0
        bk = f"{R.MF3}/work/bak/{cc.lower()}"
        os.makedirs(bk, exist_ok=True)
        open(f"{bk}/{mod}.{tag}", "w").write(src)
        if not os.path.exists(exe + ".preMF3"):
            shutil.copy2(exe, exe + ".preMF3")
        shutil.copy2(exe, exe + ".beforeP")
        open(path, "w").write(new)
        t0 = time.time()
        rc = R.build(lean_dir, os.path.basename(exe), cc, tag)
        info["build"] = [rc, round(time.time() - t0)]
        def restore(why):
            open(path, "w").write(src)
            info["restored"] = [why, R.build(lean_dir, os.path.basename(exe), cc, tag + ".restore")]
        if rc != 0:
            restore("build failed"); print(json.dumps(info)); return 5
        res = R.compare(rel, cc, exe + ".beforeP", exe)
        info.update(lines=res["lines"], regress=len(res["regress"]), moved_concept=len(res["moved_concept"]))
        os.makedirs(f"{R.MF3}/work/moved", exist_ok=True)
        json.dump({"info": info, **res}, open(f"{R.MF3}/work/moved/{cc.lower()}.{tag}.json", "w"), indent=1)
        if res["regress"]:
            restore(f"{len(res['regress'])} lines without concept keys moved"); print(json.dumps(info)); return 6
        R.log(cc, "patch ok " + json.dumps(info))
        print(json.dumps(info)); return 0
    finally:
        for lk in locks:
            fcntl.flock(lk, fcntl.LOCK_UN)


if __name__ == "__main__":
    sys.exit(main())

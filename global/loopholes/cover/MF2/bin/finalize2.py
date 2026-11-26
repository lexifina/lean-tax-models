#!/usr/bin/env python3
"""finalize2.py <region/cc> ...: for every model MF2 changed, the test sets with the exe before MF2 (.preMF2) against
the current exe (mf_diff.py), then changes/<cc>.md and FIXED.jsonl (mf_report.py; FIXED.jsonl rebuilt from scratch).
JP: its layer fixes and the homeLoanBalance source fix are explained together (jp_homeloan.md keeps the source fix's
own evidence)."""
import json, os, re, subprocess, sys, datetime
MF2 = os.path.expanduser("global/loopholes/cover/MF2")
G = os.path.expanduser("global")
open(os.path.join(MF2, "FIXED.jsonl"), "w").close()
for rel in sys.argv[1:]:
    cc = rel.split("/")[1]
    d = os.path.join(G, rel, "lean", ".lake", "build", "bin")
    exe = [f for f in os.listdir(d) if re.match(r"^[a-z-]+global$", f)][0]
    B = os.path.join(d, exe)
    fx = os.path.join(MF2, "work", "cfg", f"{cc}.fixes.json")
    if cc == "jp":
        a = json.load(open(fx))
        hl = json.load(open(os.path.join(MF2, "work", "patch", "jp_fixes.json")))
        a["homeloan"] = hl["homeloan"]
        a["_extra_lines"] = a.get("_extra_lines", []) + hl["_extra_lines"]
        fx = os.path.join(MF2, "work", "cfg", "jp.final.fixes.json")
        json.dump(a, open(fx, "w"), ensure_ascii=False, indent=1)
    r = subprocess.run(["nice", "-n", "10", "python3", "-W", "ignore", os.path.join(MF2, "bin", "mf_diff.py"), rel, B + ".preMF2", B, fx],
                       capture_output=True, text=True, timeout=1800)
    try:
        j = json.loads(r.stdout.strip().splitlines()[-1])
        print(rel, "lines", j["lines"], "moved", j["moved"], "explained", j["explained"], "unexplained", j["unexplained"], flush=True)
    except Exception:
        print(rel, "DIFF FAILED", (r.stdout + r.stderr)[-300:], flush=True)
        continue
    r2 = subprocess.run(["python3", "-W", "ignore", os.path.join(MF2, "bin", "mf_report.py"), rel], capture_output=True, text=True, timeout=900)
    if r2.returncode:
        print("  report failed", r2.stderr[-300:], flush=True)
    if cc == "jp":
        dj = json.load(open(os.path.join(MF2, "work", "diff", "jp.json")))
        hlm = sum(1 for m in dj["moved"] if "homeloan" in m["fixes"])
        with open(os.path.join(MF2, "FIXED.jsonl"), "a") as fo:
            fo.write(json.dumps({"error": "homeLoanBalance changes no line (household key aliased to a household mortgageBalance; the credit reads adults[].mortgageBalance)",
                                 "source": "maintainer (cover/CP/REPORT.md)", "country": "JP", "years": [2025, 2026],
                                 "provision": "租税特別措置法 41条", "files": [f"{rel}/lean/JpGlobal/HouseholdConcepts.lean"],
                                 "tests_before": {"sets": len(dj["sets"]), "lines": dj["total"]["lines"]},
                                 "tests_after": {"lines": dj["total"]["lines"], "moved": dj["total"]["moved"], "explained": dj["total"]["explained"], "unexplained": dj["unexplained"]},
                                 "outputs_changed": hlm, "note": "source fix (act aliasAdult); evidence changes/jp_homeloan.md",
                                 "at": datetime.datetime.now(datetime.timezone.utc).isoformat()}, ensure_ascii=False) + "\n")

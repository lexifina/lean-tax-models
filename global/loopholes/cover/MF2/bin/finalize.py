#!/usr/bin/env python3
"""finalize.py <region/cc> ...: for every model MF2 changed, the test sets with the exe before MF2 (.preMF2) against the
current exe (mf_diff.py), then changes/<cc>.md and FIXED.jsonl (mf_report.py; FIXED.jsonl rebuilt from scratch).
JP (source fix, no MF2 layer entry) gets its own changes file. The last cycle's diff is kept as work/diff/<cc>.cycle.json."""
import json, os, re, shutil, subprocess, sys, datetime
MF2 = os.path.expanduser("global/loopholes/cover/MF2")
G = os.path.expanduser("global")
open(os.path.join(MF2, "FIXED.jsonl"), "w").close()
for rel in sys.argv[1:]:
    cc = rel.split("/")[1]
    d = os.path.join(G, rel, "lean", ".lake", "build", "bin")
    exe = [f for f in os.listdir(d) if re.match(r"^[a-z-]+global$", f)][0]
    B = os.path.join(d, exe)
    dp = os.path.join(MF2, "work", "diff", f"{cc}.json")
    if os.path.exists(dp) and not os.path.exists(dp.replace(".json", ".cycle.json")):
        shutil.copy(dp, dp.replace(".json", ".cycle.json"))
    fx = os.path.join(MF2, "work", "patch", "jp_fixes.json") if cc == "jp" else os.path.join(MF2, "work", "cfg", f"{cc}.fixes.json")
    r = subprocess.run(["nice", "-n", "10", "python3", "-W", "ignore", os.path.join(MF2, "bin", "mf_diff.py"), rel, B + ".preMF2", B, fx],
                       capture_output=True, text=True, timeout=1800)
    print(rel, (r.stdout.strip() or r.stderr.strip())[-300:], flush=True)
    if cc != "jp":
        r2 = subprocess.run(["python3", "-W", "ignore", os.path.join(MF2, "bin", "mf_report.py"), rel], capture_output=True, text=True, timeout=900)
        print("  report", (r2.stdout.strip() or r2.stderr.strip())[-200:], flush=True)
        continue
    dj = json.load(open(dp))
    L = ["# JP: statutory correction (MF2): household homeLoanBalance reaches the housing-loan credit", "",
         f"Model `{rel}`; old exe `{exe}.preMF2`, new exe `{exe}`; run {dj['at']}.", "",
         "## Provision", "",
         "租税特別措置法 41条: the housing-loan credit (0.7 % of the year-end balance up to the borrowing limit of the home's class) "
         "belongs to the individual who borrowed. The household key `homeLoanBalance` (registry, CXH) was aliased to a household "
         "`mortgageBalance`, while the model's credit (Cover.lean `loanCredit`) reads `adults[].mortgageBalance`, so the key changed "
         "no line. Fix (source, under the country locks; backup in work/srcbak/): HouseholdConcepts.lean gets the act `aliasAdult`, "
         "and the rule gives the household balance to adult 1's `mortgageBalance` (the line names no borrower). The home's class and "
         "move-in year stay adult keys (`homeKind`, `homeMovedInYear`); without them the model takes a new home of the 'other' class "
         "moved in 2024, whose borrowing limit the model sets to 0 for homes entered from 2024 (措法 41条; Cover.lean `loanCap`), so a line with only "
         "`homeLoanBalance` still books no credit, as the statute says for such a home.", "",
         "## Test sets (old exe vs new exe, both years)", "",
         f"Lines {dj['total']['lines']}, moved {dj['total']['moved']}, explained {dj['total']['explained']}, unexplained {dj['unexplained']}.", "",
         "Trigger: the line has a household `homeLoanBalance`; charges allowed to move: `住宅借入金等特別控除`.", "",
         "## Moved outputs", ""]
    for m in dj["moved"]:
        L.append(f"* {m['set']} `{m['id']}`: total {m['total'][0]} -> {m['total'][1]}; " +
                 "; ".join(f"{c}: {a} -> {b}" for c, (a, b) in m["charges"].items()) + f"; input {m['input'][:220]}")
    L += ["", "Not moved (as expected): the line with only `homeLoanBalance` (class 'other', limit 0) in both years and the line "
          "giving `mortgageBalance` on the adult directly (unchanged path)."]
    open(os.path.join(MF2, "changes", "jp.md"), "w").write("\n".join(L) + "\n")
    with open(os.path.join(MF2, "FIXED.jsonl"), "a") as fo:
        fo.write(json.dumps({"error": "homeLoanBalance changes no line (household key aliased to a household mortgageBalance; the credit reads adults[].mortgageBalance)",
                             "source": "maintainer (cover/CP/REPORT.md)", "country": "JP", "years": [2025, 2026],
                             "provision": "租税特別措置法 41条", "files": [f"{rel}/lean/JpGlobal/HouseholdConcepts.lean"],
                             "tests_before": {"sets": len(dj["sets"]), "lines": dj["total"]["lines"]},
                             "tests_after": {"lines": dj["total"]["lines"], "moved": dj["total"]["moved"], "explained": dj["total"]["explained"], "unexplained": dj["unexplained"]},
                             "outputs_changed": dj["total"]["moved"], "note": "source fix (act aliasAdult); class and move-in year stay adult keys",
                             "at": datetime.datetime.now(datetime.timezone.utc).isoformat()}, ensure_ascii=False) + "\n")
    print("  jp changes written", flush=True)

#!/usr/bin/env python3
"""CXV fixes to CXX rules (statute checks 2026-11-25): IE s. 825C arrivals 2026-2030 (FA 2025); FR social levies 18.6 % (LFSS 2026)."""
import os, shutil
X = os.path.expanduser("global/loopholes/cover/CXX/rules")
B = os.path.expanduser("global/loopholes/cover/CXV/backup")
os.makedirs(B, exist_ok=True)
def edit(f, pairs):
    p = f"{X}/{f}"
    if not os.path.exists(f"{B}/CXX.rules.{f}.orig"):
        shutil.copy(p, f"{B}/CXX.rules.{f}.orig")
    t = open(p, encoding="utf-8").read()
    for a, b in pairs:
        assert t.count(a) == 1, (f, a[:60], t.count(a))
        t = t.replace(a, b)
    open(p, "w", encoding="utf-8").write(t)
edit("ie.lean", [(
    "        part := fun w _ => mulBp (max 0 (min w 1000000 - 100000)) 3000 }] }",
    "        part := fun w _ => mulBp (max 0 (min w 1000000 - 100000)) 3000 },\n"
    "      { name := \"Special Assignee Relief Programme (TCA s. 825C), arrivals 2026-2030\",\n"
    "        statute := \"TCA 1997 s. 825C as amended by Finance Act 2025: 30 % of employment income between EUR 125,000 and EUR 1,000,000 relieved for five tax years; base salary at least EUR 125,000; not resident in the five previous tax years; arrivals 2026 to 2030; employer certificate (Revenue Tax and Duty Manual Part 34-00-10)\",\n"
    "        years := 5, minAbsent := 5, arrivalFrom := 2026, arrivalTo := 2030, minWages := 125000, election := true,\n"
    "        part := fun w _ => mulBp (max 0 (min w 1000000 - 125000)) 3000 }] }")])
edit("fr.lean", [
    ("art. 200 A (12.8 %) and social levies 17.2 %\",", "art. 200 A (12.8 %) and social levies (CSS art. L136-6, L136-8: 17.2 %; 18.6 % in 2026, LFSS 2026)\","),
    ("kind := .flat 3000 }", "kind := .flat (if _yr == \"2026\" then 3140 else 3000) }")])
print("rules edited")

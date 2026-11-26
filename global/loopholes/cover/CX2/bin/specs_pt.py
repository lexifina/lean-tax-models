#!/usr/bin/env python3
"""CX2 item 3: household unit (assessmentUnit) in PT; CXH engine gains an act `.copy field` (the concept's raw value
passed to the model's own household input)."""
import os, sys, shutil
C = os.path.expanduser("global/loopholes/cover")
eng = f"{C}/CXH/bin/engine.lean"
s = open(eng, encoding="utf-8").read()
if "| copy (field : String)" not in s:
    if not os.path.exists(f"{C}/CX2/backup/CXH.engine.lean.orig"):
        shutil.copy(eng, f"{C}/CX2/backup/CXH.engine.lean.orig")
    a1 = "  | alias (key : String)\n"
    assert s.count(a1) == 1
    s = s.replace(a1, a1 + "  /-- the concept's own value (any JSON) passed to the model's household or person input `field` -/\n  | copy (field : String)\n", 1)
    a2 = "  | .levy o br lv name rate =>\n"
    assert s.count(a2) == 1
    s = s.replace(a2, '''  | .copy field =>
    let h' := if r.who == .household then h.setObjVal! field (h.getObjValD r.key)
      else if r.who == .adult then mapIdx h "adults" i (fun a => a.setObjVal! field (a.getObjValD r.key))
      else mapIdx h "children" i (fun a => a.setObjVal! field (a.getObjValD r.key))
    let g' := withHh g h'
    { g := g', out := st.out ++ delta m args g g' .every r.name r.statute x }
''' + a2, 1)
    open(eng, "w", encoding="utf-8").write(s)

pt = open(f"{C}/CXH/specs/PT.lean", encoding="utf-8").read()
if "assessmentUnit" not in pt:
    a = "def rules25 : List Rule := [\n"
    assert pt.count(a) == 1
    pt = pt.replace(a, a + '''  { key := "assessmentUnit", who := .household, name := "IRS: tributação separada ou conjunta do casal",
    statute := "CIRS art. 13.º n.º 2 e art. 59.º n.º 1 (casados ou unidos de facto são tributados separadamente, salvo opção pela tributação conjunta), art. 69.º (quociente conjugal: o rendimento coletável conjunto dividido por 2)",
    taxable := fun h _ => if str h "assessmentUnit" == "joint" || str h "assessmentUnit" == "separate" then 1 else 0,
    acts := [.copy "pt_unit"] },
''', 1)
open(f"{C}/CX2/specs/PT.lean", "w", encoding="utf-8").write(pt)
print("engine .copy act; PT spec written; rules26 =", "rules25" if "def rules26 : List Rule := rules25" in pt else "own list")

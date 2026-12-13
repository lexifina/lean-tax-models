import SoGlobal.Corporate

/-!
# SoGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 10877), in force: Law No. 37 of 11 May 2025 (Income Tax Law), First Schedule art. 3; in force on signature, no 2026 amendment found; Y2026 key carries the same rule: "Shirkaddaha ee sanad canshuureedka waxa lagu canshuuraayaa bogolkiiba shan iyo toban (15%)". Reviewed.B. -/
theorem anchor_SoGlobal_citR : SoGlobal.citR.sched.tax TaxKernel.Rule.unitDown 100000 = 15 * 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/law37_2025_schedules_ocr_go11.txt (sha256 6b20cb899e0fe11c, offset 12527), in force: Law No. 37 of 2025 First Schedule art. 5(1)(t)(i)-(ii); royalty 15 % (t)(v) and art. 92(1)(t) services 10 % read in the same file; in force 2026: "(dividend), waxaa lagu canshuurayaa bogolkiiba shan (5%); ii. haddii ay tahay faa’idada ka dhalata qaamaha (returns on debt claims), waxaa lagu canshuurayaa bogolkiiba toban (10%)". Reviewed.B. -/
theorem anchor_SoGlobal_whtR : SoGlobal.whtR.rules.map (·.rateBp) = [5 * 100, 10 * 100, 15 * 100, 10 * 100] := by decide

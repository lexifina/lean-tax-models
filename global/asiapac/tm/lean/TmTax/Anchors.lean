import TmTax.Basic

/-!
# TmTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tm_tk_art172_mirror.md (sha256 b1ac07cb8f477920, offset 1332), in force: Bitewi kanun 'Salgytlar hakynda' (Unified Tax Law), Mejlis consolidation https://mejlis.gov.tm/single-code/10?lang=tm with amendments to 2025-09-30 (mirror lexifina/turkmenistan-law, saved law/tm_tk_art172_mirror.md); in force 2026, same figure for the 2025 and 2026 keys, art. 172: "Düşewüntler we beýleki ýuridik şahslara paýçy bolup gatnaşmakdan alynýan beýleki serişdeler görnüşindäki girdejiler üçin salgydyň möçberi 15 göterim ölçegde bellenýär". Reviewed. -/
-- provenance: statute (art. 172(2): 'Düşewüntler ... üçin salgydyň möçberi 15 göterim ölçegde bellenýär' -> 1500 bp (legacy household path; the 2026 global PIT path uses art. 192(1) 10 %))
theorem anchor_TmTax_divRate_o5 : TmTax.divRate = 1500 := by decide

import TzGlobal.Y2026.Consumption

/-!
# TzGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/tz_finance_act_2026.pdf.txt (sha256 61c57d9b993b0a66, offset 11352), in force: Finance Act 2026 (No. 2), Part amending the Excise (Management and Tariff) Act Cap. 147 Fourth Schedule, New column from 1 July 2026: waters 72.47, beer from imported barley 1,002.24, imported beer 1,051.81, wine (domestic grapes > 75 %) 232.20, other wine 6,064.20, spirits 4,763.94 Tshs per litre (TRA PDF via an archived copy, law/tz_finance_act_2026.pdf): "2202.10.00 - Waters, including mineral waters and aerated waters, 11 No. 2 The Finance Act, 2026 containing added sugar or other sweetening matter or flavoured Locally produced l Tshs. Tshs. 67.10 72.47 per per litre litre Imported l Tshs. Tshs. 67.10 72.47 per per litre litre -Other 2202.91.00 -- Non-alcoholic beer ɭ Locally produced l Tshs. Tshs. 673.20 727.06 per per litre litre Imported l Tshs". Reviewed. -/
theorem anchor_TzGlobal_Y2026_newRate : (TzGlobal.Y2026.newRate "Excise duty (beer, local)").map (fun x => (x.1, x.2.1)) = some (100224, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (beer, imported)").map (fun x => (x.1, x.2.1)) = some (105181, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (spirits)").map (fun x => (x.1, x.2.1)) = some (476394, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (sweetened / flavoured waters)").map (fun x => (x.1, x.2.1)) = some (7247, 100) ∧ (TzGlobal.Y2026.newRate "Excise duty (wine, domestic grapes > 75 %)").map (fun x => (x.1, x.2.1)) = some (2322, 10) ∧ (TzGlobal.Y2026.newRate "Excise duty (wine, other)").map (fun x => (x.1, x.2.1)) = some (60642, 10) := by decide

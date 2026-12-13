import BnGlobal.Consumption

/-!
# BnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bn_bttc2012_excise_extract.txt (sha256 ae2cd0c8e033fc57, offset 1037), in force: Brunei Darussalam Tariff and Trade Classification 2012, excise column, as republished by customs.gov.bn in 2026-03 (current tariff); 2023-05-17 amendments (law/bn_mofe_duty_amendments_20230517.pdf) change e-cigarette lines only, not 2402.20 or 2203.00; cigarettes "$0.25 per stick" = 25/100; beer 2203.00.90.00 "$30/dal" = $3 per litre = 3/1 (same file, same column): "2402.20.90.00 - - Other kg Nil $0.25 per". Reviewed. -/
theorem anchor_BnGlobal_Consumption_exciseRules_o8 : BnGlobal.Consumption.exciseRules.map (fun r => (r.perUnitNum, r.perUnitDen)) = [(25, 100), (3, 1)] := by decide

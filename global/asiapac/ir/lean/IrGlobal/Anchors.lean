import IrGlobal.Other

/-!
# IrGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mefa_dta_81_143bis_1404.txt (sha256 28ba545c7107862e, offset 14835), in force: Direct Taxes Act art. 143 bis (ماده ۱۴۳ مکرر), MEFA republication 1404 (https://www.mefa.ir/news/731658/); no later amendment of the rate found; carried to 1405/2026: 0.5 % of sale value, 1000 -> 5: "مالیات مقطوعی به میزان نیم‌درصد (۰. ۵%) ارزش فروش سهام". Reviewed.C. -/
theorem anchor_IrGlobal_Other_shareTransferTax : IrGlobal.Other.shareTransferTax { kind := .listedShares, proceeds := 1000, cost := 0 } = 5 := by decide

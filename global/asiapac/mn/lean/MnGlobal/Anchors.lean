import MnGlobal.Capital
import MnGlobal.Corporate

/-!
# MnGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_pit2019_zuil21_mirror.md (sha256 16156829d3e11bdb, offset 2181), in force: PIT law 2019 art. 21.2.1, legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "21.2.1.энэ хуулийн 17.1.1-д заасан орлогын дүнд 2 хувиар;". Reviewed. -/
theorem anchor_MnGlobal_Capital_pitRealEstateRateBp_o7 : MnGlobal.Capital.pitRealEstateRateBp = 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_pit2019_zuil21_mirror.md (sha256 16156829d3e11bdb, offset 2297), in force: PIT law 2019 art. 21.2.3, legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "21.2.3.энэ хуулийн 19.1.2-т заасан орлогын дүнд 40 хувиар;". Reviewed. -/
theorem anchor_MnGlobal_Capital_pitLotteryRateBp_o7 : MnGlobal.Capital.pitLotteryRateBp = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_cit2019_zuil20_mirror.md (sha256 337516b78080204c, offset 1013), in force: CIT law 2019 (lawId 14407) art. 20.2.3, legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "20.2.3.энэ хуулийн 18.6.5-д заасан орлогод 40 хувиар;". Reviewed. -/
theorem anchor_MnGlobal_Corporate_citLotteryRateBp_o7 : MnGlobal.Corporate.citLotteryRateBp = 4000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_cit2019_zuil20_mirror.md (sha256 337516b78080204c, offset 937), in force: CIT law 2019 art. 20.2.2, legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "20.2.2.энэ хуулийн 18.6.4-т заасан албан татвар ногдуулах орлогод 2 хувиар;". Reviewed. -/
theorem anchor_MnGlobal_Corporate_citRealEstateRateBp_o7 : MnGlobal.Corporate.citRealEstateRateBp = 200 := by decide

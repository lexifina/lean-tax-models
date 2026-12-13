import MnTax.Basic

/-!
# MnTax: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_pit2019_zuil23_mirror.md (sha256 7b7441441427f0b6, offset 480), in force: PIT law 2019 (lawId 14410) art. 23.1 table, legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "0-6 000 000 хүртэл | 240 000". Reviewed. -/
theorem anchor_MnTax_credit_o7 : MnTax.credit 6000000 = 240000 ∧ MnTax.credit 6000001 = 216000 ∧ MnTax.credit 12000000 = 216000 ∧ MnTax.credit 18000000 = 192000 ∧ MnTax.credit 24000000 = 168000 ∧ MnTax.credit 30000000 = 144000 ∧ MnTax.credit 36000000 = 120000 ∧ MnTax.credit 36000001 = 0 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_pit2019_zuil21_mirror.md (sha256 16156829d3e11bdb, offset 3798), in force: PIT law 2019 art. 21.5 (5 % listed) and 21.2.4 (10 %), legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "ногдол ашгийн орлогод 5 хувиар албан татвар ногдуулна.". Reviewed. -/
theorem anchor_MnTax_dividendTax_o7 : MnTax.dividendTax 2026 Lean.Json.null 23760001 = 2376000 ∧ MnTax.dividendTax 2026 (Lean.Json.mkObj [("listed", Lean.Json.bool true), ("issuerResident", Lean.Json.bool true)]) 23760001 = 1188000 := by exact ⟨rfl, rfl⟩

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/mn_sigl2023_zuil18_mirror.md (sha256 d8f7dfc5a5188433, offset 641), in force: Social Insurance General Law 2023 (lawId 16760148379551) art. 18.1 table (insured 9.5 %, unchanged by the law of 2026-07-02 which takes effect 2027-01-01) and art. 19.4.1 (cap 10 x minimum wage), legalinfo.mn text via lexifina/mongolia-law mirror commit bc88a9d9; in force 2026: "Шимтгэлийн дүн | 10.4,11.3,12.3 | 9.5". Reviewed. -/
theorem anchor_MnTax_siMonthlyWithMinimum_o7 : MnTax.siMonthlyWithMinimum 792000 10000000 = 752400 ∧ MnTax.siMonthlyWithMinimum 792000 5123457 = 486728 := by decide

import SsGlobal.Consumption
import SsGlobal.Customs

/-!
# SsGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 59540), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "Locally manufactured goods 18%". Reviewed.B. -/
-- provenance: statute (Financial Act 2024/25 Sch. 1(A) item 2 Sales Tax 18 % = 1800 bp)
theorem anchor_O2B_SsGlobal_vatX : SsGlobal.vatX.standard = 1800 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 60858), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "22.03__| Beer made from malt - 50% 50%". Reviewed.B. -/
-- provenance: statute (Financial Act 2024/25 Sch. 1(A) item 7: 22.03 beer 50 %, 22.08 spirits 100 %, 22.02 5 %, 27.10 5 %)
theorem anchor_O2B_SsGlobal_accises : SsGlobal.accises.map (·.advBp) = [5000, 5000, 10000, 10000, 500, 500, 500] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 61577), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "spirits, liqueurs and other spirituous 100% 100%". Reviewed.B. -/
-- provenance: statute (FA 2024/25 Sch. 1(A) item 7: 22.08 spirits 100 %)
theorem anchor_O2B_SsGlobal_accises_spirits : (SsGlobal.accises.map (·.advBp))[2]? = some 10000 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 60682), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "22.02 containing added sugar or other sweetening matter or 5% 5%". Reviewed.B. -/
-- provenance: statute (FA 2024/25 Sch. 1(A) item 7: 22.02 sweetened waters 5 %)
theorem anchor_O2B_SsGlobal_accises_sweet : (SsGlobal.accises.map (·.advBp))[4]? = some 500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/fa2425_ocr1-45_20261213.txt (sha256 4fea82c4bf69c7c2, offset 62301), in force: Financial Act 2024/25 (NRA, in force 1 Jul 2024); latest enacted Act: the FY2025/26 and FY2026/27 Finance Bills (MoFP) are unsigned drafts, so it continues for 2026 (Taxation Act 2009 rates stand until amended): "containing by weight 70 % or more of petroleum 5% 5%". Reviewed.B. -/
-- provenance: statute (FA 2024/25 Sch. 1(A) item 7: 27.10 petroleum oils 5 %)
theorem anchor_O2B_SsGlobal_accises_fuel : (SsGlobal.accises.map (·.advBp)).getLast? = some 500 := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eac_cet_20261121.txt (sha256 b7752d0cb80c17e1, offset 136075), in force: EAC Common External Tariff 2022 Version (Legal Notice EAC/117/2022, in force 1 Jul 2022; updated June 2025), applied by South Sudan as EAC Partner State in 2026: "2208.30.00 - Whiskies l 35%". Reviewed.B. -/
-- provenance: statute (EAC CET 2022: 2202.10.00/2203.00.90/2204.x/2208.30.00/2402.20.90 35 %, 6109.10.00 and 8703.23.90 25 %, fuels/medicines/phones 0 %)
theorem anchor_O2B_SsGlobal_tariff : SsGlobal.tariff.lines.map (·.adValoremBp) = [3500, 3500, 3500, 3500, 3500, 3500, 0, 0, 0, 0, 0, 0, 2500, 0, 2500] := rfl

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/eac_cet_20261121.txt (sha256 b7752d0cb80c17e1, offset 783604), in force: EAC Common External Tariff 2022 Version (Legal Notice EAC/117/2022, in force 1 Jul 2022; updated June 2025), applied by South Sudan as EAC Partner State in 2026: "8703.23.90 --- Other u 25%". Reviewed.B. -/
-- provenance: statute (EAC CET 2022: 8703.23.90 cars 25 %)
theorem anchor_O2B_SsGlobal_tariff_cars : (SsGlobal.tariff.lines.map (·.adValoremBp)).getLast? = some 2500 := rfl

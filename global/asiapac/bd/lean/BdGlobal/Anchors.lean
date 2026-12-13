import BdGlobal.Consumption
import BdGlobal.Y2026.Pit

/-!
# BdGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_ita2023_s78_bdlaws_20261211.txt (sha256 53fd1b7e931dcc8f, offset 776), in force: Income Tax Act 2023 (Act 12 of 2023) s. 78 (ক)-(গ), bdlaws consolidated text with Finance Act 2026 (Act 96 of 2026) s. 61 (ক)-(খ) (0.15 -> 0.10, 10 -> 7.50 lakh), in force 1 July 2026 (income year 2026-27); boundary points: 3 % binds, 10 % binds, Tk 7.50 lakh cap: "(ক) ০.০৩ × ‘ক’; বা (খ) 1[০.১০] × ‘খ’; বা (গ) 2[৭.৫০ (সাত দশমিক পাঁচ শূন্য)] লক্ষ টাকা". Reviewed. -/
theorem anchor_BdGlobal_Y2026_Pit_rebate26 : BdGlobal.Y2026.Pit.rebate26 1000000 10000000 = 30000 ∧ BdGlobal.Y2026.Pit.rebate26 100000000 1000000 = 100000 ∧ BdGlobal.Y2026.Pit.rebate26 100000000 100000000 = 750000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_fa2026_s158_bdlaws_20261211.txt (sha256 9ae183a26353d3e4, offset 1043), in force: Finance Act 2026 (Act 96 of 2026) s. 158 (খ) substituting ITA 2023 Seventh Schedule para 2 (ক) (natural-person dividends 15 %), in force 1 July 2026; rebate points from ITA 2023 s. 78 as amended by FA 2026 s. 61 (law/bd_ita2023_s78_bdlaws_20261211.txt: 0.03 / 0.10 / 7.50 lakh): "(ক) স্বাভাবিক ব্যক্তি কর্তৃক অর্জিত লভ্যাংশের উপর ১৫% (পনেরো শতাংশ);". Reviewed. -/
theorem anchor_BdGlobal_Y2026_Pit_person26 : (BdGlobal.Y2026.Pit.person26 { id := "a", adults := [{ age := 40 }] } 0 { age := 40 } 0 0 1000000).taxRates = 150000 ∧ (BdGlobal.Y2026.Pit.person26 { id := "a", adults := [{ age := 40, selfEmployment := 100000000 }] } 0 { age := 40, selfEmployment := 100000000 } 0 1000000 0).reb = 100000 ∧ (BdGlobal.Y2026.Pit.person26 { id := "a", adults := [{ age := 40, selfEmployment := 100000000 }] } 0 { age := 40, selfEmployment := 100000000 } 0 100000000 0).reb = 750000 ∧ (BdGlobal.Y2026.Pit.person26 { id := "a", adults := [{ age := 40, selfEmployment := 1000000 }] } 0 { age := 40, selfEmployment := 1000000 } 0 100000000 0).reb = 30000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 35081), in force: VAT and SD Act 2012 s15(3); bdlaws consolidated text retrieved 2026-12-12: "করযোগ্য সরবরাহ বা করযোগ্য আমদানির ক্ষেত্রে মূসক হার হইবে ১৫ শতাংশ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_standardRateBp_o8 : BdGlobal.Consumption.standardRateBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 11940), in force: VAT and SD Act 2012 s2(48) as amended by Act 77/2026 s2(ক), in force 09-01-2025; bdlaws consolidated text retrieved 2026-12-12: "27 [৩০ (ত্রিশ) লক্ষ] লক্ষ টাকার সীমা, কিন্তু নিম্নবর্ণিত মূল". Reviewed. -/
theorem anchor_BdGlobal_Consumption_enlistmentLimit_o8 : BdGlobal.Consumption.enlistmentLimit = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 155637), in force: VAT and SD Act 2012 s2(48) text replaced by Act 77/2026 s2(ক) (pre-09-01-2025 value); bdlaws consolidated text retrieved 2026-12-12: "27 ৩০ (ত্রিশ) লক্ষ” সংখ্যা, শব্দগুলি ও বন্ধনী "৫০ (পঞ্চাশ) লক্ষ" সংখ্যা, শব". Reviewed. -/
theorem anchor_BdGlobal_Consumption_enlistmentLimitBefore_o8 : BdGlobal.Consumption.enlistmentLimitBefore = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 13444), in force: VAT and SD Act 2012 s2(57) as amended by Act 77/2026 s2(খ), in force 09-01-2025; bdlaws consolidated text retrieved 2026-12-12: "28 [৫০ (পঞ্চাশ) লক্ষ] টাকার সীমা, কিন্তু নিম্নবর্ণিত মূল্য উ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_registrationLimit_o8 : BdGlobal.Consumption.registrationLimit = 5000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 155878), in force: VAT and SD Act 2012 s2(57) text replaced by Act 77/2026 s2(খ) (pre-09-01-2025 value); bdlaws consolidated text retrieved 2026-12-12: "28 "৫০ (পঞ্চাশ) লক্ষ” সংখ্যা, শব্দগুলি ও বন্ধনী"৩ (তিন) কোটি" সংখ্যা, শব্দগ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_registrationLimitBefore_o8 : BdGlobal.Consumption.registrationLimitBefore = 30000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 35081), in force: VAT and SD Act 2012 s15(3); bdlaws consolidated text retrieved 2026-12-12; headlineBp returns standardRateBp for standard-rated domestic goods: "করযোগ্য সরবরাহ বা করযোগ্য আমদানির ক্ষেত্রে মূসক হার হইবে ১৫ শতাংশ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_headlineBp_o8 : BdGlobal.Consumption.standardRateBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 35081), in force: VAT and SD Act 2012 s15(3); bdlaws consolidated text retrieved 2026-12-12; outputVat = sales.net * standardRateBp / BP: "করযোগ্য সরবরাহ বা করযোগ্য আমদানির ক্ষেত্রে মূসক হার হইবে ১৫ শতাংশ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_outputVat_o8 : BdGlobal.Consumption.standardRateBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 35081), in force: VAT and SD Act 2012 s15(3); bdlaws consolidated text retrieved 2026-12-12; inputVat = inputs.net * standardRateBp / BP: "করযোগ্য সরবরাহ বা করযোগ্য আমদানির ক্ষেত্রে মূসক হার হইবে ১৫ শতাংশ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_inputVat_o8 : BdGlobal.Consumption.standardRateBp = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 11940), in force: VAT and SD Act 2012 s2(48) as amended by Act 77/2026 s2(ক), in force 09-01-2025; bdlaws consolidated text retrieved 2026-12-12; enlistment uses enlistmentLimit from 09-01-2025, enlistmentLimitBefore earlier: "27 [৩০ (ত্রিশ) লক্ষ] লক্ষ টাকার সীমা, কিন্তু নিম্নবর্ণিত মূল". Reviewed. -/
theorem anchor_BdGlobal_Consumption_enlistment_o8 : BdGlobal.Consumption.enlistmentLimit = 3000000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bd_vatsd2012_bdlaws_act1106_20261212.txt (sha256 f6b01866a0f90220, offset 13444), in force: VAT and SD Act 2012 s2(57) as amended by Act 77/2026 s2(খ), in force 09-01-2025; bdlaws consolidated text retrieved 2026-12-12; registration uses registrationLimit from 09-01-2025, registrationLimitBefore earlier: "28 [৫০ (পঞ্চাশ) লক্ষ] টাকার সীমা, কিন্তু নিম্নবর্ণিত মূল্য উ". Reviewed. -/
theorem anchor_BdGlobal_Consumption_registration_o8 : BdGlobal.Consumption.registrationLimit = 5000000 := by decide

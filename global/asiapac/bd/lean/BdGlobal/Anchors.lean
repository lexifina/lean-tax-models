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

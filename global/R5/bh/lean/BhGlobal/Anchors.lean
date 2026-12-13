import BhGlobal.Consumption
import BhGlobal.Corporate
import BhGlobal.Social
import BhGlobal.Transfers
import BhGlobal.Y2026.Payroll

/-!
# BhGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x1, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/FullEn_K4017.txt (sha256 979233680d368cf9, offset 3464), in force: Excise Tax Law (Decree-Law 40/2017) art. 3, LLOC English text, in force from 30 Dec 2017, no amendment of art. 3 rates in law/ for 2026; list order soft drinks 50 %, energy drinks 100 %, cigarettes 100 %, other tobacco 100 %: "1-Tobacco (100%) 2-Soft Drinks (50%) 3-Energy Drinks (100%)". Reviewed.C. -/
theorem anchor_BhGlobal_excise : BhGlobal.excise.map (·.adValoremBp) = [5000, 10000, 10000, 10000] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lloc_FullEn_L2279.txt (sha256 1ab4c674cca77221, offset 4964), in force: Income Tax Law (Legislative Decree 22/1979) art. 2, LLOC English text (May 2024), in force 2026: "forty-six per cent (46%)". Reviewed.C. -/
theorem anchor_BhGlobal_it : BhGlobal.it.sched = TaxKernel.Schedule.flat 4600 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bh_K1313.txt (sha256 d204de0c9e98529b, offset 28574), in force: Real Estate Registration fees (bh_K1313, LLOC text), sale agreement registration fee 2 %, in force 2026: "First: Sale Agreement Registration Fee: 2% (Two percent) of the property's value.". Reviewed.C. -/
theorem anchor_BhGlobal_registration : BhGlobal.registration.sched = TaxKernel.Schedule.flat 200 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lloc_full_L2476.txt (sha256 76e85894d5f3d7eb, offset 15463), in force: Social Insurance Law (Decree-Law 24/1976) art. 17, LLOC consolidated Arabic text: maximum monthly insurable wage BHD 4,000; annual 4000 x 12 = 48000: "ويكون الحد الأقصى للأجر الشهري الخاضع للاشتراك (4000 دينار) أربعة آلاف دينار". Reviewed.C. -/
theorem anchor_BhGlobal_bhCap : BhGlobal.bhCap = 4000 * 12 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/bh_RCAB7925.txt (sha256 f7274a3048bfef66, offset 1591), in force: PM Decision 79/2025 (replacing art. 1 of Decision 26/2008), 2026 column: BHD 7.5 a month each for the first five workers ('لأول خمسة عمال 7.5'), 12.5 for each further one ('لأكثر من خمسة عمال 12.5'); in force 1 Jan 2026. 5 x 7.5 x 12 = 450; 5 x 90 + 2 x 12.5 x 12 = 450 + 300 = 750: "لأول خمسة عمال 7.5". Reviewed.C. -/
theorem anchor_BhGlobal_Y2026_lmraYear26 : BhGlobal.Y2026.lmraYear26 5 = 450 ∧ BhGlobal.Y2026.lmraYear26 7 = 750 ∧ BhGlobal.Y2026.lmraYear26 0 = 0 := by decide

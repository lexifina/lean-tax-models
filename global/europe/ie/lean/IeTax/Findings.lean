import IeTax.Theorems

/-!
# The findings as Lean statements (FINDINGS.md F-numbers)

Kernel-checked (`theorem ... := by decide`) where the computation is small; household-level figures (which run the
whole household function) are `#guard`s, evaluated when the file is compiled.
-/

namespace IeTax
open TaxKernel

/-! ## F9: the PRSI notch at €352.01 grows with every scheduled rate rise (the €12 credit is fixed) -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 4 % (2016-Sep 2024): €2.0804 a week.
Inputs anchored in the in-force text: `anchor_IeTax_prsiCredit` (the PRSI rate is the statement's own argument). -/
theorem prsi_notch_400 : prsiWeekX 400 35201 = 12482400 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 4.1 % (Oct 2024-Sep 2025): €2.4324.
Inputs anchored in the in-force text: `anchor_IeTax_prsiCredit` (the PRSI rate is the statement's own argument). -/
theorem prsi_notch_410 : prsiWeekX 410 35201 = 14594460 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 4.2 % (Oct 2025-Sep 2026): €2.7845.
Inputs anchored in the in-force text: `anchor_IeTax_prsiCredit` (the PRSI rate is the statement's own argument). -/
theorem prsi_notch_420 : prsiWeekX 420 35201 = 16706520 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- 4.7 % (from 1 Oct 2028, SW(MP)A 2024 s. 3(5), Table col. (8)): €4.5444.
Inputs anchored in the in-force text: `anchor_IeTax_prsiCredit` (the PRSI rate is the statement's own argument). -/
theorem prsi_notch_470 : prsiWeekX 470 35201 = 27266820 := by decide

/-! ## F12: investment income held by the lower-earning spouse raises the s. 15(3) band -/
-- one earner €100,000 and €50,000 of dividends: all held by the earner vs all held by the other spouse
def f12a : HH := { persons := [{ wages := eur 100000, dividends := eur 50000 }, {}], married := true, kids := 0 }
def f12b : HH := { persons := [{ wages := eur 100000 }, { dividends := eur 50000 }], married := true, kids := 0 }
-- income tax: the band rises by €35,000 (20 points on €35,000 = €7,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (hhCalc f12a).it - (hhCalc f12b).it = eur 7000
-- with USC and PRSI (individual), the whole gain is €9,954 (results/search/s3_allocation.json)
#guard ((hhCalc f12a).it + (hhCalc f12a).usc + (hhCalc f12a).prsiS)
     - ((hhCalc f12b).it + (hhCalc f12b).usc + (hhCalc f12b).prsiS) = eur 9954

/-! ## F13: a one-earner married couple pays €3,800 less than the same unmarried couple -/
def f13m : HH := { persons := [{ wages := eur 60000 }, {}], married := true, kids := 0 }
def f13u : HH := { persons := [{ wages := eur 60000 }, {}], married := false, kids := 0 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (hhCalc f13u).it - (hhCalc f13m).it = eur 3800

/-! ## F16: the USC 70+ limit of €60,000 is a cliff of €326.18 -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_IeTax_usc_2025`, `anchor_IeTax_uscExempt`, `anchor_IeTax_uscReduced`, `anchor_IeTax_uscSurcharge` (Finance Act 2024 s. 2 for the 2025 bands; Revenue Tax and Duty Manual Part 18D-00-01 for TCA s. 531AM(2) and 531AN(1)-(2); PRSI is not part of `usc`). Checked by hand, A19. -/
theorem usc70_cliff : usc { age := 71, pension := eur 60000 + 1 } - usc { age := 71, pension := eur 60000 } = 32618 := by
  decide

/-! ## F17: the €20 minimum WFP ends in a cliff of €1,040 a year (52 × €20) -/
def lp (w : Int) : HH := { persons := [{ age := 35, wages := eur w }], married := false, kids := 2 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (hhCalc (lp 49090)).wfp = 52 * eur 20
#guard (hhCalc (lp 49100)).wfp = 0

/-! ## F19: Class S €650 minimum at €5,000 of reckonable income -/
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- Inputs anchored in the in-force text (2025): `anchor_IeTax_prsiClassSThreshold_2025` (€5,000, S.I. No. 684 of 2010 art. 6, the amount prescribed under SWCA 2005 Sch. 1 Pt 3 para. 3), `anchor_IeTax_prsiClassSMin_2025` (€650, SWCA 2005 s. 21(1)(a) as substituted from 1.10.2024 by SW(MP)A 2024 s. 5(b)), and `anchor_IeTax_bandIncreaseCap`, `anchor_IeTax_bands`, `anchor_IeTax_basicCredits`, `anchor_IeTax_earned`, `anchor_IeTax_employee`, `anchor_IeTax_homeCarer`, `anchor_IeTax_spcc`. (The rate, 4.1 % / 4.2 % in SW(MP)A 2024 or the blended 4.125 % reading, does not bind here: the €650 minimum applies.) -/
theorem classS_notch : prsiS { se := eur 5000 } - prsiS { se := eur 5000 - 1 } = eur 650 := by decide

end IeTax

import BgGlobal.Social
import BgGlobal.Y2026.Pit.Social
import TaxKernel.WellFormed

/-!
# Bulgaria 2026: employer contributions (2200/3000), in EUR (builder B2, reviewer R2 bg 11)

* ЗБДОО 2026 (ДВ бр. 68/2026) чл. 9, т. 1 в), т. 2 в): maximum monthly insurable income 2 111,64 EUR to 31.7.2026,
  2 300 EUR from 1.8.2026: household wages are capped month by month; the sum of all twelve maxima is 26 281,48 EUR.
* чл. 14, приложения № 2 (1.1-31.7) and № 2А (1.8-31.12): lowest work-accident group 0,4 % in both halves (A).
* The other rates for ordinary employees (18,92 % in all) unchanged per a secondary source (kik-info); the КСО amendments
  of 2025-26 were not read for чл. 6 ал. 3 (reviewer R2): grade B. Amounts of the 2026 key are in EUR (reviewer 2026-11-22).
-/

namespace BgGlobal.Y2026.Social
open TaxKernel TaxKernel.Global BgGlobal.Social

/-- Annual ceiling 2026 in EUR (7 × 2 111,64 + 5 × 2 300 = 26 281,48, whole euros down). -/
def ceil26 : Int := 26281
def c0_26 : Contribution := { c0 with ceiling := ceil26 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "КСО чл. 6, ал. 3; ЗБДОО 2026 (ДВ бр. 68/2026) чл. 9, 14 (приложения № 2, № 2А): 18,92 % (lowest work-accident group 0,4 %; the other rates unchanged per a secondary source, B); max 2 111,64 EUR a month to 31.7.2026, 2 300 EUR from 1.8.2026 (reviewer R2 bg 11)")]

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let base := BgTax26.insurableYearY 2026
    let basis := "ЗБДОО 2026 чл. 9, т. 1 и 2, б. в: месечен максимум 2 111,64 евро / 2 300 евро"
    (activityCharges g i a.wages BgTax26.erTotal (BgTax26.maxInsurableY 2026) basis).getD <|
    (declaredCharges g i a.wages base basis).getD <|
    contribs26.map fun (_, _, st) => monthlyEmployerCharge i a.wages BgTax26.erTotal base st

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs26.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges26 g ++ companyCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  BgGlobal.Social.unsupported args g
  ++ (if g.household.adults.any (fun a => 0 < a.wages) || (g.entity == .company && g.company.payroll > 0) then ["2200 2026: the employer rates other than work accident (18,52 %) taken as unchanged from a secondary source (КСО 2025-26 amendments not read)"] else [])

-- below both ceilings the 2026 charge equals the 2025 one (18,92 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 20000 == 3784
#guard c0.amount 20000 == 3784
-- the ceiling: 26 281 EUR in 2026, 48 420 BGN in 2025, both sides in both years
#guard c0_26.amount 26281 == 4972
#guard c0_26.amount 26000 == 4919
#guard c0_26.amount 30000 == 4972
#guard c0.amount 30000 == 5676
#guard c0.amount 50000 == 9161
#guard (contribs26.map (·.1.name)) == [c0.name]

end BgGlobal.Y2026.Social

import EgTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Egypt 2026: income tax of a resident individual and the employee social insurance

Income Tax Law 91/2005: Law 151/2026 (the 2026 amendment) does not touch arts. 7-8 (brackets and columns, EGP 20,000
exemption) (research eg.json pit, A). Law 148/2019 arts. 19 (1) (b), 36 (1), 70 (1) (b) (1): employee 11 % of the monthly contribution
wage, whose limits rise on 1 January 2026 from 2,300-14,500 to 2,700-16,700 a month (NOSI notice of 30/11/2025, the
source the 1.x model cites; official secondary: B). The employee rates were not re-read for 2026. Builder 3. -/

namespace EgGlobal.Y2026.Pit
open TaxKernel EgTax

/-- Law 148/2019 art. 70 (1) (b) (1): the 1 % employee sickness share supplements pension/reward, total 11 %. -/
def siMonth26 (m : Int) : Int := if m ≤ 0 then 0 else divR .halfUp (1100 * clamp 2700 16700 m) BP
/-- Law 148/2019 arts. 1 (8), 19 (1) (b), 36 (1), 70 (1) (b) (1), 115 (b) and NOSI notice of 30/11/2025
(https://www.nosi.gov.eg/ar/News/Pages/2025-11-30.aspx): «أن الحد الأدنى لأجر الاشتراك التأميني سيرتفع من
2300 جنيه إلى 2700 جنيه، بينما يرتفع الحد الأقصى من 14500 جنيه إلى 16700 جنيه» (effective 1 January 2026).
For a full-year insured employee with positive annual wages, all 12 months are subject to at least the
EGP 2,700 monthly floor (12 × 297 = 3,564 EGP/year), matching `EgGlobal.Y2026.employerWage26` and avoiding
integer-quotient splitting of `1 ≤ wages < 12` into zero-wage months. -/
def socialInsurance26 (wages : Int) : Int :=
  if wages ≤ 0 then 0
  else perPeriod 12 (fun m => divR .halfUp (1100 * clamp 2700 16700 m) BP) wages

/- Law 91/2005 art. 12(1) exempts pensions. Law 151/2026 art. 1 does not replace art. 12.
+   The pension input is excluded from income tax on this key. -/
/-- G-res, in force throughout 2026: Income Tax Law 91/2005 art. 11 (Official Gazette 23 (follow-up) of 9 June 2005,
p. 12; not among the articles amended by Law 30/2023 or Law 151/2026): «استثناء من أحكام المادة (8) من هذا القانون ،
تسرى الضريبة على جميع المبالغ التى تدفع لغير المقيمين أيًا كانت الجهة أو الهيئة التى تستخدمهم لأداء خدمات تحت إشرافها
... وذلك بسعر (10٪) بغير أى تخفيض لمواجهة التكاليف ودون إجراء أى خصم آخر». An adult with `resident` (or
`taxResident`) false is not resident (art. 2): the pay bears 10 % of the gross, without the art. 13 exemption or the
social-insurance deduction; other income stays on the art. 8 scale. -/
def residentAdult (c : HouseholdLine) (k : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null
  TaxKernel.K.«resident».bool a true && TaxKernel.K.«taxResident».bool a true

def nonResidentWageTax (w : Int) : Int := divR .halfUp (1000 * pos w) BP

def out26 (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let netRent := privateRentNet c
  let rs := c.adults.zipIdx.map fun (a, k) =>
    let si := if w5 then socialInsurance26 a.wages else 0
    if residentAdult c k then
      -- Income Tax Law No. 91 of 2005 art. 13 (3)-(4) as amended by Law No. 30 of 2023: the employee's contributions to
      -- private insurance funds and premiums for a pension are exempt up to 15 % of the net taxable income or 10 000
      -- pounds a year, whichever is less (household `pensionContributions`, first adult).
      let wageNet := pos (a.wages - si - exemption)
      let pc := if k == 0 then min (pos c.pensionContributions) (min 10000 (15 * wageNet / 100)) else 0
      -- art. 23 (8): donations to registered Egyptian associations and institutions are deducted from business or
      -- professional profit up to 10 % of the year's net profit (household `charitable`, first adult).
      let don := if k == 0 then min (pos c.charitable) (pos a.selfEmployment / 10) else 0
      let ni := (wageNet - pc) + (a.selfEmployment - don) + netRent.getD 0
      (taxOn ni, ni, si)
    else
      let ni := a.selfEmployment + netRent.getD 0
      (nonResidentWageTax a.wages + taxOn ni, ni + pos a.wages, si)
  Out.make c "EG" "EGP" (sumInts (rs.map (·.1))) (employeeSocial := sumInts (rs.map (·.2.2)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2.1))), Out.d "socialInsurance" (sumInts (rs.map (·.2.2)))])
    (unsupported := ["Universal Health Insurance Law 2/2018 employee contribution not reached",
      "dividends, interest and capital gains not modelled here; excluded",
      "2026: social insurance limits 2,700-16,700 a month from the NOSI notice of 30/11/2025 (official secondary); employee rates not re-read"] ++ privateRentNotes netRent)

def k26 : Country :=
  { EgTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax Law 91/2005 arts. 7-8 not amended by Law 151/2026 (A); Law 148/2019 contribution wage 2,700-16,700 a month from 1 January 2026 (NOSI notice 30/11/2025, official secondary: B); Y2026/Pit.lean (builder 3)"

/- Guards. Ceiling: 20,000 a month pays 11 % of 16,700 = 1,837 in 2026 (1,595 in 2025); floor 1,000 a month pays 297
(253). 10,000 a month: 1,100 in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard siMonth26 20000 = 1837 ∧ siMonth 20000 = 1595
#guard nonResidentWageTax 1200000 = 120000 ∧ nonResidentWageTax 0 = 0
#guard siMonth26 1000 = 297 ∧ siMonth 1000 = 253
#guard siMonth26 10000 = 1100 ∧ siMonth 10000 = 1100
def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 240000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).employeeSocial = 22044 ∧ (EgTax.country.computeWith [] hHi).employeeSocial = 19140
/- The tax moves only through the larger deduction: net income 240,000 - 22,044 - 20,000 = 197,956 in 2026. -/
#guard (k26.computeWith [] hHi).incomeTax = taxOn 197956
def hSe : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 500000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hSe).incomeTax = (EgTax.country.computeWith [] hSe).incomeTax

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard socialInsurance26 0 = 0 ∧ socialInsurance26 1 = 3564 ∧ socialInsurance26 2 = 3564 ∧ socialInsurance26 11 = 3564 ∧ socialInsurance26 12 = 3564 ∧ socialInsurance26 13 = 3564 ∧ socialInsurance26 32400 = 3564 ∧ socialInsurance26 100000 = 11004
def hLead1 : HouseholdLine := { id := "qa", adults := [{ age := 45, wages := 1 }] }
def hLead2 : HouseholdLine := { id := "qa", adults := [{ age := 45, wages := 2 }] }
def hOrd : HouseholdLine := { id := "qa", adults := [{ age := 45, wages := 100000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hLead1).employeeSocial = 3564 ∧ (k26.computeWith [] hLead2).employeeSocial = 3564
#guard (EgTax.country.computeWith [] hLead1).employeeSocial = 253 ∧ (EgTax.country.computeWith [] hLead2).employeeSocial = 506
#guard (k26.computeWith [] hOrd).employeeSocial = 11004 ∧ (k26.computeWith [] hOrd).incomeTax = 3598
#guard (EgTax.country.computeWith [] hOrd).employeeSocial = 11004 ∧ (EgTax.country.computeWith [] hOrd).incomeTax = 3598

end EgGlobal.Y2026.Pit

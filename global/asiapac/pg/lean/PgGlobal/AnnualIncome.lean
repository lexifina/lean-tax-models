import PgGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
PG national ordinary resident individual assessment, 2025 and 2026.
2026: ITA 2025 ss.11(2)-(6),13(7),17,18(1)(a),19(2)(g),23,24,29,
Sch.1 Part I(1), effective 1 January 2026. Certified 20 October 2025:
https://pdis.parliament.gov.pg/uploads/a5cc02a3-4bcb-4629-be8e-dac3ad307457
SHA256 615d12de792f570153375bc3858680f76694a232b57d8cad219e51c76d5a3d97.
"employment income, business income, and property income derived by the person";
"a pension ... received ... from an employer or former employer"; "rent".
2025: ITA 1959 ss.4(1)(e),46C,65I,65J,66; Rates Act 1984 s.3 and Sch.1
Table 5, inserted by No.13/2022 and continued "and onwards" by No.24/2023.
Rates: 0% to K20,000; 30% to K33,000; 35% to K70,000; 40% to K250,000;
42% above. Original quotations, hashes and scope: owners/PG/ANNUAL_ASSESSMENT.md.
Net business and rent inputs contain accepted current deductions, not gross turnover.
Ordinary periodic taxable pensions are included; identified exempt income and capital
withdrawals are separate. No amount is attributed to the other adult from a person record.
-/

namespace PgGlobal.AnnualIncome
open TaxKernel TaxKernel.Global Lean

def adultJson (c : HouseholdLine) (i : Nat) : Json := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null

def excludedPension (j : Json) : Bool :=
  TaxKernel.K.«pensionExempt».bool j || TaxKernel.K.«pensionKind».str j == "capitalWithdrawal"

def taxablePension (a : Adult) (j : Json) : Int :=
  if excludedPension j then 0 else pos a.pension

/-- Income records are additional to the canonical amounts, assigned to their recipient. -/
def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.companyOnly then c else
  let js := TaxKernel.K.«incomes».arr g.raw
  let ofKind (i : Nat) (k : IncomeKind) : Int :=
    isum ((g.incomes.zipIdx.filter fun (r, n) => r.person == i && r.kind == k &&
      !TaxKernel.K.«exempt».bool (js[n]?.getD Json.null) &&
      !(k == .pension && excludedPension (js[n]?.getD Json.null))).map fun (r, _) => r.amount)
  let paid (i : Nat) : Int :=
    isum ((g.incomes.filter fun r => r.person == i && !r.foreign &&
      (r.kind == .wages || r.kind == .pension)).map fun r => pos r.withheld)
  let adults := c.adults.zipIdx.map fun (a, i) =>
    let w := ofKind i .wages
    let b := ofKind i .selfEmployment
    let p := ofKind i .pension
    { a with wages := a.wages + w, selfEmployment := a.selfEmployment + b, pension := a.pension + p }
  -- 2025 ITA 1959 s.46(1)(a): resident "gross income ... from all sources ... but shall not include exempt income".
  -- S.219BB: "such tax has been paid, the taxpayer is entitled to a credit". Held March 2018 official-text copy:
  -- world/B14-pacific/pg/law/paclii_pg_ita1959116.pdf, SHA256 416cf7b001273afd386381069a49ebc6842d7fc62bffb61548c8ff9bee1f3b00.
  -- Retrieval address https://www.paclii.org/pg/legis/consol_act/ita1959116.pdf refused 403; no retry.
  -- Certified 2025 scale above governs figures; ordinary nonexempt income only, no new 2025 exemption classification.
  -- 2026 ITA 2025 s.24(1)(b): property income includes "interest"; s.161 excludes s.151(4) from final tax.
  let ordinaryInterest (i : Nat) :=
    (g.incomes.zipIdx.filter fun (r, n) =>
      let j := js[n]?.getD Json.null
      r.person == i && r.kind == .interest && !r.foreign &&
      (TaxKernel.K.«payer».str j == "company" || TaxKernel.K.«payer».str j == "bank") &&
      TaxKernel.K.«payerResident».bool j && !TaxKernel.K.«exempt».bool j).map (·.1)
  let interestMeta := match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
    | .ok j => match j.getObjVal? TaxKernel.K.«interest».name with | .ok k => k | .error _ => Json.null
    | .error _ => Json.null
  let share (i : Nat) (x : Int) : Int :=
    let owner := TaxKernel.K.«person».int interestMeta (-1)
    if owner >= 0 && owner < (c.adults.length : Int) then
      if owner == (i : Int) then x else 0
    else if c.adults.length == 1 then x
    else if i == 0 then half1 x else half2 x
  let aggregate (i : Nat) : Int :=
    if TaxKernel.K.«exempt».bool interestMeta then 0 else share i (pos c.interest)
  let aggregatePaid (i : Nat) : Int :=
    -- ITA 1959 s.219BB / ITA 2025 s.160(2): actual credit belongs to its taxpayer; no unallocated couple split.
    if TaxKernel.K.«exempt».bool interestMeta || TaxKernel.K.«foreign».bool interestMeta ||
      !TaxKernel.K.«payerResident».bool interestMeta ||
      !(TaxKernel.K.«payer».str interestMeta == "company" || TaxKernel.K.«payer».str interestMeta == "bank") then 0 else
    if c.adults.length == 1 || (TaxKernel.K.«person».int interestMeta (-1) >= 0 &&
      TaxKernel.K.«person».int interestMeta (-1) < (c.adults.length : Int)) then share i (pos (TaxKernel.K.«withheld».int interestMeta)) else 0
  let bankAmount (i : Nat) : Int :=
    let rs := g.incomes.zipIdx.filter fun (r, n) =>
      let j := js[n]?.getD Json.null
      r.person == i && r.kind == .interest && !r.foreign && TaxKernel.K.«payer».str j == "bank" &&
      TaxKernel.K.«payerResident».bool j && !TaxKernel.K.«exempt».bool j
    (if m.year == 2026 then isum (rs.map fun (r, _) => pos r.amount) else 0) +
      (if TaxKernel.K.«payer».str interestMeta == "bank" && TaxKernel.K.«payerResident».bool interestMeta &&
        !TaxKernel.K.«foreign».bool interestMeta then aggregate i else 0)
  let rawAdults := c.adults.zipIdx.map fun (_, i) =>
    let a := adults[i]?.getD {}
    let j := ((((adultJson c i).setObjVal! TaxKernel.K.«wages».name (toJson a.wages)).setObjVal! TaxKernel.K.«selfEmployment».name
      (toJson a.selfEmployment)).setObjVal! TaxKernel.K.«pension».name (toJson a.pension)).setObjVal!
      TaxKernel.K.«annualRecordRent».name (toJson (ofKind i .rent)) |>.setObjVal! TaxKernel.K.«annualSalaryTaxPaid».name (toJson (paid i))
    -- ITA 2025 Sch.3 Part IV(1)(d): "the first PGK200.00 for a tax year" of a resident individual's financial-institution interest.
    let bankExempt := if m.year == 2026 then min (pos (200 - pos (TaxKernel.K.«pgBankInterestExemptionUsed».int (adultJson c i)))) (bankAmount i) else 0
    let interest := pos (aggregate i + isum ((ordinaryInterest i).map fun r => pos r.amount) - bankExempt)
    (j.setObjVal! TaxKernel.K.«annualRecordInterest».name (toJson interest)).setObjVal!
      TaxKernel.K.«annualInterestTaxPaid».name (toJson (aggregatePaid i + isum ((ordinaryInterest i).map fun r => pos r.withheld)))
  { c with adults, raw := c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr rawAdults.toArray) }

def rentShare (c : HouseholdLine) (i : Nat) : Int :=
  (if c.adults.length == 1 then c.rentalIncome else
    if i == 0 then half1 c.rentalIncome else half2 c.rentalIncome) +
    TaxKernel.K.«annualRecordRent».int (adultJson c i)

def otherIncome (c : HouseholdLine) (a : Adult) (i : Nat) : Int :=
  (if TaxKernel.K.«smallBusinessTaxApplies».bool (adultJson c i) then 0 else a.selfEmployment) + rentShare c i +
    TaxKernel.K.«annualRecordInterest».int (adultJson c i)

/-- 2026-11-30: an adult declared non-resident (`resident` or `taxResident` false). -/
def nonResident (j : Json) : Bool := !TaxKernel.K.«resident».bool j true || !TaxKernel.K.«taxResident».bool j true

/-- 2026-11-30: ITA 2025 Sch.1 Part I(2) (certified print p.100): "The rates of income tax applicable to a
non-resident individual" are the resident rates of Part I(1) except "The part of taxable income that does not exceed K20,000"
at 22% (resident 0%); Part I(4) gives the same for a non-resident employee's salary and wages tax. So a non-resident pays
22% of the first K20,000 on top of the resident scale. Whole kina, down. -/
def nrBand (x : Int) : Int := min (pos x) 20000 * 22 / 100

def needsAssessment (c : HouseholdLine) : Bool :=
  c.adults.zipIdx.any fun (a, i) => a.pension != 0 || a.selfEmployment != 0 ||
    rentShare c i != 0 || TaxKernel.K.«annualRecordInterest».int (adultJson c i) != 0 ||
    TaxKernel.K.«annualSalaryTaxPaid».int (adultJson c i) != 0 ||
    (c.year == 2026 && nonResident (adultJson c i))

/-- One combined liability per person, not the wage-only liability plus a second full scale. -/
def output (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  if !needsAssessment c then m.pit args c else Id.run do
    let perAdult := c.adults.zipIdx.map fun (a, i) =>
      let j := adultJson c i
      let nr := m.year == 2026 && nonResident j
      if !nr && !TaxKernel.K.«resident».bool j true then (0, 0, 0)
      else
        let employment := pos a.wages + taxablePension a j
        let wageTax := PgTax.swt employment + (if nr then nrBand employment else 0)
        -- a non-resident's PNG interest and dividends bear the final non-resident tax (s.14), not this assessment
        let other := if nr then otherIncome c a i - TaxKernel.K.«annualRecordInterest».int j else otherIncome c a i
        let taxableInc := pos (employment + other)
        let gross := if other == 0 then wageTax else
          PgTax.table1.tax Rule.unitDown taxableInc + (if nr then nrBand taxableInc else 0)
        (wageTax, gross, taxableInc)
    -- ITA 2025 ss.11(5)(a), 56, Sch.1 Part II(8)-(12): dependant tax credit for 2026 resident individuals,
    -- offset first against assessed income tax before withholding credits. 2025 unchanged.
    let depCredits := if m.year == 2026 then
      PgGlobal.Y2026.dependantCredits26 c (perAdult.map (·.2.1)) (perAdult.map (·.2.2))
    else c.adults.map (fun _ => 0)
    let mut total := 0
    let mut grossTax := 0
    let mut depCreditTotal := 0
    let mut paidTax := 0
    let mut interestCredit := 0
    let mut salaryTax := 0
    let mut notes : List String := []
    for (a, i) in c.adults.zipIdx do
      let j := adultJson c i
      let nr := m.year == 2026 && nonResident j
      if !nr && !TaxKernel.K.«resident».bool j true then
        notes := notes ++ [s!"adult {i + 1}: non-resident individual assessment not computed by the resident annual family"]
      else
        let (wageTax, gross, _) := perAdult[i]?.getD (0, 0, 0)
        if nr then
          notes := notes ++ [s!"adult {i + 1}: non-resident individual: ITA 2025 Sch.1 Part I(2)/(4) rates (22% on the first K20,000); final non-resident tax on PNG dividends and interest (s.14) not computed here"]
        let depCr := depCredits[i]?.getD 0
        let afterDep := pos (gross - depCr)
        let paid := pos (TaxKernel.K.«annualSalaryTaxPaid».int j)
        -- ITA 2025 s.160(2): credit "against the income tax ... liability of the taxpayer"; actual withholding only.
        let interestPaid := pos (TaxKernel.K.«annualInterestTaxPaid».int j)
        let salaryUsed := min afterDep paid
        let interestUsed := min (pos (afterDep - salaryUsed)) interestPaid
        salaryTax := salaryTax + wageTax
        grossTax := grossTax + gross
        depCreditTotal := depCreditTotal + depCr
        paidTax := paidTax + salaryUsed
        interestCredit := interestCredit + interestUsed
        total := total + pos (afterDep - salaryUsed - interestUsed)
        if paid + interestPaid > afterDep then
          notes := notes ++ [s!"adult {i + 1}: excess withholding credit requires separate statutory refund or debt application"]
        if TaxKernel.K.«pensionKind».str j == "capitalWithdrawal" then
          notes := notes ++ [s!"adult {i + 1}: capital superannuation withdrawal not computed as an ordinary periodic pension"]
        if TaxKernel.K.«smallBusinessTaxApplies».bool j then
          notes := notes ++ [s!"adult {i + 1}: small-business tax requires gross turnover and statutory eligibility; net profit is not the turnover base"]
    let statute := if m.year == 2026 then
      "Income Tax Act 2025 ss.11,13(7),17,18,19(2)(g),23,24,29,55,56,151(4),160(2),161 and Sch.1 Part I(1) & Part II(8)-(12); ordinary resident annual assessment with s.56 dependant tax credit; net business/rent after accepted deductions; ordinary aggregate interest and confirmed domestic resident-company/bank records included per recipient; Sch.3 Part IV(1)(d) bank exemption; actual withholding credit per person; employment tax counted once"
      else "Income Tax Act 1959 ss.4(1)(e),46(1)(a),46C,65I,65J,66,186(1),(3),219BB; Rates Act 1984 s.3, Sch.1 Table 5 (No.13/2022, continued by No.24/2023); ordinary nonexempt resident interest included per recipient, actual eligible withholding credit; existing whole-kina annual-equivalent convention; new exemption-specific 2025 classifications not determined from the March 2018 held principal copy"
    let uncomputed := ["superannuation employee contribution (Superannuation (General Provisions) Act): not read; employeeSocial = 0"] ++ notes ++
      (if c.dividends != 0 || c.capitalGains != 0 then
        ["investment annual assessment and final-tax classification remain separate from ordinary business/rent/pension assessment"] else [])
    let detailFields := if m.year == 2026 then
      [Out.d "salaryOrWagesTax" salaryTax, Out.d "grossOrdinaryIncomeTax" grossTax,
        Out.d "dependantTaxCredit" depCreditTotal,
        Out.d "salaryTaxCreditUsed" paidTax, Out.d "interestTaxCreditUsed" interestCredit, Out.dStr "note" statute]
      else
      [Out.d "salaryOrWagesTax" salaryTax, Out.d "grossOrdinaryIncomeTax" grossTax,
        Out.d "salaryTaxCreditUsed" paidTax, Out.d "interestTaxCreditUsed" interestCredit, Out.dStr "note" statute]
    return (Out.make c "PG" "PGK" total
      (detail := detailFields)
      (unsupported := uncomputed)).toJson

def model (m : GlobalModel) : GlobalModel :=
  { m with pit := output m, route := route m }

def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }

end PgGlobal.AnnualIncome

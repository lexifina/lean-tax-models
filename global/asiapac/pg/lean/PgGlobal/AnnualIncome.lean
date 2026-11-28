import PgGlobal.MF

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
42% above. Original quotations, hashes and scope
Net business and rent inputs contain accepted current deductions, not gross turnover.
Ordinary periodic taxable pensions are included; identified exempt income and capital
withdrawals are separate. No amount is attributed to the other adult from a person record.
-/

namespace PgGlobal.AnnualIncome
open TaxKernel TaxKernel.Global Lean

def adultJson (c : Canon) (i : Nat) : Json := (arrField c.raw "adults")[i]?.getD Json.null

def excludedPension (j : Json) : Bool :=
  boolField j "pensionExempt" || strField j "pensionKind" == "capitalWithdrawal"

def taxablePension (a : Adult) (j : Json) : Int :=
  if excludedPension j then 0 else pos a.pension

/-- Income records are additional to the canonical amounts, assigned to their recipient. -/
def route (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  if g.companyOnly then c else
  let js := arrField g.raw "incomes"
  let ofKind (i : Nat) (k : IncomeKind) : Int :=
    isum ((g.incomes.zipIdx.filter fun (r, n) => r.person == i && r.kind == k &&
      !boolField (js[n]?.getD Json.null) "exempt" &&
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
  --, SHA256 416cf7b001273afd386381069a49ebc6842d7fc62bffb61548c8ff9bee1f3b00.
  -- Retrieval address https://www.paclii.org/pg/legis/consol_act/ita1959116.pdf; no retry.
  -- Certified 2025 scale above governs figures; ordinary nonexempt income only, no new 2025 exemption classification.
  -- 2026 ITA 2025 s.24(1)(b): property income includes "interest"; s.161 excludes s.151(4) from final tax.
  let ordinaryInterest (i : Nat) :=
    (g.incomes.zipIdx.filter fun (r, n) =>
      let j := js[n]?.getD Json.null
      r.person == i && r.kind == .interest && !r.foreign &&
      (strField j "payer" == "company" || strField j "payer" == "bank") &&
      boolField j "payerResident" && !boolField j "exempt").map (·.1)
  let interestMeta := match g.raw.getObjVal? "incomePayers" with
    | .ok j => match j.getObjVal? "interest" with | .ok k => k | .error _ => Json.null
    | .error _ => Json.null
  let share (i : Nat) (x : Int) : Int :=
    let owner := intField interestMeta "person" (-1)
    if owner >= 0 && owner < (c.adults.length : Int) then
      if owner == (i : Int) then x else 0
    else if c.adults.length == 1 then x
    else if i == 0 then half1 x else half2 x
  let aggregate (i : Nat) : Int :=
    if boolField interestMeta "exempt" then 0 else share i (pos c.interest)
  let aggregatePaid (i : Nat) : Int :=
    -- ITA 1959 s.219BB / ITA 2025 s.160(2): actual credit belongs to its taxpayer; no unallocated couple split.
    if boolField interestMeta "exempt" || boolField interestMeta "foreign" ||
      !boolField interestMeta "payerResident" ||
      !(strField interestMeta "payer" == "company" || strField interestMeta "payer" == "bank") then 0 else
    if c.adults.length == 1 || (intField interestMeta "person" (-1) >= 0 &&
      intField interestMeta "person" (-1) < (c.adults.length : Int)) then share i (pos (intField interestMeta "withheld")) else 0
  let bankAmount (i : Nat) : Int :=
    let rs := g.incomes.zipIdx.filter fun (r, n) =>
      let j := js[n]?.getD Json.null
      r.person == i && r.kind == .interest && !r.foreign && strField j "payer" == "bank" &&
      boolField j "payerResident" && !boolField j "exempt"
    (if m.year == "2026" then isum (rs.map fun (r, _) => pos r.amount) else 0) +
      (if strField interestMeta "payer" == "bank" && boolField interestMeta "payerResident" &&
        !boolField interestMeta "foreign" then aggregate i else 0)
  let rawAdults := c.adults.zipIdx.map fun (_, i) =>
    let a := adults[i]?.getD {}
    let j := ((((adultJson c i).setObjVal! "wages" (toJson a.wages)).setObjVal! "selfEmployment"
      (toJson a.selfEmployment)).setObjVal! "pension" (toJson a.pension)).setObjVal!
      "annualRecordRent" (toJson (ofKind i .rent)) |>.setObjVal! "annualSalaryTaxPaid" (toJson (paid i))
    -- ITA 2025 Sch.3 Part IV(1)(d): "the first PGK200.00 for a tax year" of a resident individual's financial-institution interest.
    let bankExempt := if m.year == "2026" then min (pos (200 - pos (intField (adultJson c i) "pgBankInterestExemptionUsed"))) (bankAmount i) else 0
    let interest := pos (aggregate i + isum ((ordinaryInterest i).map fun r => pos r.amount) - bankExempt)
    (j.setObjVal! "annualRecordInterest" (toJson interest)).setObjVal!
      "annualInterestTaxPaid" (toJson (aggregatePaid i + isum ((ordinaryInterest i).map fun r => pos r.withheld)))
  { c with adults, raw := c.raw.setObjVal! "adults" (Json.arr rawAdults.toArray) }

def rentShare (c : Canon) (i : Nat) : Int :=
  (if c.adults.length == 1 then c.rentalIncome else
    if i == 0 then half1 c.rentalIncome else half2 c.rentalIncome) +
    intField (adultJson c i) "annualRecordRent"

def otherIncome (c : Canon) (a : Adult) (i : Nat) : Int :=
  (if boolField (adultJson c i) "smallBusinessTaxApplies" then 0 else a.selfEmployment) + rentShare c i +
    intField (adultJson c i) "annualRecordInterest"

def needsAssessment (c : Canon) : Bool :=
  c.adults.zipIdx.any fun (a, i) => a.pension != 0 || a.selfEmployment != 0 ||
    rentShare c i != 0 || intField (adultJson c i) "annualRecordInterest" != 0 ||
    intField (adultJson c i) "annualSalaryTaxPaid" != 0

/-- One combined liability per person, not the wage-only liability plus a second full scale. -/
def output (m : GlobalModel) (args : List String) (c : Canon) : Json :=
  if !needsAssessment c then m.pit args c else Id.run do
    let mut total := 0
    let mut grossTax := 0
    let mut paidTax := 0
    let mut interestCredit := 0
    let mut salaryTax := 0
    let mut notes : List String := []
    for (a, i) in c.adults.zipIdx do
      let j := adultJson c i
      if !boolField j "resident" true then
        notes := notes ++ [s!"adult {i + 1}: non-resident individual assessment not computed by the resident annual family"]
      else
        let employment := pos a.wages + taxablePension a j
        let wageTax := PgTax.swt employment
        let other := otherIncome c a i
        let gross := if other == 0 then wageTax else PgTax.table1.tax Rule.unitDown (pos (employment + other))
        let paid := pos (intField j "annualSalaryTaxPaid")
        -- ITA 2025 s.160(2): credit "against the income tax ... liability of the taxpayer"; actual withholding only.
        let interestPaid := pos (intField j "annualInterestTaxPaid")
        let salaryUsed := min gross paid
        let interestUsed := min (pos (gross - salaryUsed)) interestPaid
        salaryTax := salaryTax + wageTax
        grossTax := grossTax + gross
        paidTax := paidTax + salaryUsed
        interestCredit := interestCredit + interestUsed
        total := total + pos (gross - salaryUsed - interestUsed)
        if paid + interestPaid > gross then
          notes := notes ++ [s!"adult {i + 1}: excess withholding credit requires separate statutory refund or debt application"]
        if strField j "pensionKind" == "capitalWithdrawal" then
          notes := notes ++ [s!"adult {i + 1}: capital superannuation withdrawal not computed as an ordinary periodic pension"]
        if boolField j "smallBusinessTaxApplies" then
          notes := notes ++ [s!"adult {i + 1}: small-business tax requires gross turnover and statutory eligibility; net profit is not the turnover base"]
    let statute := if m.year == "2026" then
      "Income Tax Act 2025 ss.11,13(7),17,18,19(2)(g),23,24,29,151(4),160(2),161 and Sch.1 Part I(1); ordinary resident annual assessment; net business/rent after accepted deductions; ordinary aggregate interest and confirmed domestic resident-company/bank records included per recipient; Sch.3 Part IV(1)(d) bank exemption; actual withholding credit per person; employment tax counted once"
      else "Income Tax Act 1959 ss.4(1)(e),46(1)(a),46C,65I,65J,66,186(1),(3),219BB; Rates Act 1984 s.3, Sch.1 Table 5 (No.13/2022, continued by No.24/2023); ordinary nonexempt resident interest included per recipient, actual eligible withholding credit; existing whole-kina annual-equivalent convention; new exemption-specific 2025 classifications not determined from the March 2018 held principal copy"
    let uncomputed := ["superannuation employee contribution (Superannuation (General Provisions) Act): not read; employeeSocial = 0"] ++ notes ++
      (if c.dividends != 0 || c.capitalGains != 0 then
        ["investment annual assessment and final-tax classification remain separate from ordinary business/rent/pension assessment"] else [])
    return (Out.make c "PG" "PGK" total
      (detail := [Out.d "salaryOrWagesTax" salaryTax, Out.d "grossOrdinaryIncomeTax" grossTax,
        Out.d "salaryTaxCreditUsed" paidTax, Out.d "interestTaxCreditUsed" interestCredit, Out.dStr "note" statute])
      (unsupported := uncomputed)).toJson

def model (m : GlobalModel) : GlobalModel :=
  { m with pit := output m, route := route m }

def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }

end PgGlobal.AnnualIncome

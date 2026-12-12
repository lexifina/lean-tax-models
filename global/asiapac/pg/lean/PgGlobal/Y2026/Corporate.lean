import PgGlobal.Model
import PgGlobal.TreatyCa
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Papua New Guinea 2026: company income tax and the non-resident tax (1200), builder B14 (research pg 2, 3, reviewer R14, B)

PwC Worldwide Tax Summaries PNG (reviewed 23.9.2026, after the Income Tax Act 2025 took effect on 1.1.2026) and the 2026
National Budget Vol. 1 ch. 5 (the complete list of 2026 revenue measures):
* resident companies and PEs: 30 % under ITA 2025, as in 2025 (entry 2);
* ITA 2025 s. 14 non-resident tax (final, Schedule 1 Part 1) replaces the separate withholding taxes (entry 3):
  ordinary dividends 15 % in both years, interest 15 %, royalties 10 % (30 % to associates), technical fees (administrative,
  management, technical, professional, consultancy) 15 % (management fees 2025: 17 %).
Not modelled (listed): royalties to associates (30 %), the new kinds (insurance premiums 3 %, entertainment fees 10 %,
annuities and natural resource amounts 15 %), the 15 % branch profits tax on PEs' notional remittances, non-resident
company and resource project rates.
-/

namespace PgGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global PgGlobal.Corporate

def ev : String := "PwC WTS PNG reviewed 23.9.2026; 2026 National Budget Vol. 1 ch. 5 (research pg 2, 3, reviewer R14, B; builder B14)"

def cit26 : CorpRegime := { cit with sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit26_valid : TaxKernel.Global.CorpRegime.wf cit26 = true := by decide

def citStatute26 : String := "Income Tax Act 2025 (from 1.1.2026): resident companies and PEs 30 % (" ++ ev ++ ")"

/-! National PNG, ITA 2025 No.11 s.77, certified 20 October 2025, effective
1 January 2026 (s.165(2)). Official certified text, PDF pp.64-65:
https://pdis.parliament.gov.pg/uploads/a5cc02a3-4bcb-4629-be8e-dac3ad307457
Held: global/loopholes/cover/XQ1/sources/pg_income2025_cert453.pdf;
SHA256 615d12de792f570153375bc3858680f76694a232b57d8cad219e51c76d5a3d97.
Scope: "more than 50% of the membership interests" held by non-residents;
"other than a financial institution"; "ratio in excess of 2 to 1".
Denial: "A x B/C", A deductible interest expenditure before s.77,
B excess average debt, C average debt. Debt/equity averages have the same
business-month denominator, which cancels in this formula. The input totals
are month-end statutory debt (excluding payables outstanding under 120 days)
and equity, for the same business months. They are not a single balance-sheet
snapshot. Gross deductible interest is separate from net interest expense.
Eligibility, PNG PE attribution (s.77(5)), and treaty non-discrimination
conditions (s.77(3)-(4)) are explicit facts. Amounts below are not inferred
from related-party debt or EBITDA. Negative equity needs separate treatment.
The 2026 Budget Amendment No.29/2025 amends ss.128,129A,133 and Sch.1,
not s.77. This 2026 rule is not applied to the former 1959 Act's 2025 key.
-/

def thinCapJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => .null

def thinCapReady (g : CanonGlobal) : Bool :=
  let j := thinCapJson g
  (TaxKernel.K.«pgForeignControlledResident».bool j || TaxKernel.K.«pgNonResidentCompanyPngPE».bool j) &&
  TaxKernel.K.«pgNonFinancialInstitution».bool j &&
  decide (0 < TaxKernel.K.«pgBusinessMonths».int j && TaxKernel.K.«pgBusinessMonths».int j <= 12) &&
  decide (0 <= TaxKernel.K.«pgDebtMonthEndTotal».int j (-1)) &&
  decide (0 <= TaxKernel.K.«pgEquityMonthEndTotal».int j (-1)) &&
  decide (0 <= TaxKernel.K.«pgDeductibleInterest».int j (-1)) &&
  (!TaxKernel.K.«pgTreatyNonDiscriminationEligible».bool j ||
    decide (0 <= TaxKernel.K.«pgArmLengthDebtAmount».int j (-1)))

def thinCapDenial (g : CanonGlobal) : Int :=
  if !thinCapReady g then 0 else
  let j := thinCapJson g
  let ds := TaxKernel.K.«pgDebtMonthEndTotal».int j
  let es := TaxKernel.K.«pgEquityMonthEndTotal».int j
  let months := TaxKernel.K.«pgBusinessMonths».int j
  let interest := TaxKernel.K.«pgDeductibleInterest».int j
  let relief := TaxKernel.K.«pgTreatyNonDiscriminationEligible».bool j &&
    decide (ds <= months * TaxKernel.K.«pgArmLengthDebtAmount».int j)
  if ds <= 0 || relief then 0 else
    divR .down (interest * pos (ds - 2 * es)) ds

def companyForCit26 (g : CanonGlobal) : Company :=
  { g.company with addBacks := g.company.addBacks + thinCapDenial g }

def thinCapCitation (g : CanonGlobal) : String :=
  if thinCapReady g then
    "; ITA 2025 s.77(1)-(5): scoped 2:1 average debt/equity restriction, gross deductible interest and treaty arm's-length relief"
  else ""

def wht26 : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: non-resident tax on dividends 15 % (" ++ ev ++ ")" },
      { kind := .interest, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: interest 15 % (" ++ ev ++ ")" },
      { kind := .royalty, rateBp := 1000, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: royalties 10 % (30 % to associates, not distinguished) (" ++ ev ++ ")" },
      { kind := .services, rateBp := 1500, statute := "Income Tax Act 2025 s. 14, Schedule 1 Part 1: technical fees (administrative, management, technical, professional, consultancy) 15 % (" ++ ev ++ ")" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit26.citCharge (companyForCit26 g) (citStatute26 ++ thinCapCitation g)]
       ++ PgGlobal.TreatyCa.charges wht26 g }]

def unsupported26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if (g.company.interestExpense > 0 || TaxKernel.K.«pgDeductibleInterest».int (thinCapJson g) > 0) && !thinCapReady g then
    ["ITA 2025 s.77: interest restriction needs confirmed foreign-control or PNG PE scope, non-financial-institution status, business-month debt/equity totals and gross deductible interest; net expense and related-party debt alone do not establish these facts"]
   else []) ++
  ["ITA 2025: royalties to associates (30 %), insurance premiums (3 %), entertainment fees (10 %), annuities and natural resource amounts (15 %) paid to non-residents, the 15 % branch profits tax on PE remittances, non-resident company and resource project rates not modelled"] ++ (PgGlobal.TreatyAu.notes g ++ PgGlobal.TreatyCa.notes g)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit26.citTax { profit := 1000000 } == 300000
#guard cit.citTax { profit := 1000000 } == 300000
-- ordinary dividends 15 % in both years; management fees 17 % in 2025
#guard wht26.amount { kind := .dividend, amount := 1000 } == 150
#guard wht.amount { kind := .dividend, amount := 1000 } == 150
#guard wht26.amount { kind := .services, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000 } == 170
#guard wht26.amount { kind := .interest, amount := 1000 } == 150
#guard wht26.amount { kind := .royalty, amount := 1000 } == 100
#guard families.length == 1

end PgGlobal.Y2026.Corporate

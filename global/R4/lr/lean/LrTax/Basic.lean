import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Liberia: income tax of a resident natural person, Liberia Revenue Code (Revenue Code of 2000) as amended, tax year 2025

Sources (Liberia Revenue Authority, lra.gov.lr "Domestic Tax Laws & Regulations" and "Laws and Amendments" pages; files
in `lr/law/`):
* "Liberia Consolidated Revenue Code As Amended - 2020" (LRA, `REVENUE-CODE-LIBERIA-REVENUE-CODE-AMENDEMENT-2020-min.pdf`,
  250 pages, text layer) s. 200(a)(3)(A): "Tax Table for Resident Natural Persons | Taxable Income of— (Liberian Dollars)
  | Tax Rate and Computation (Liberian Dollars) | 1 | 0 to 70,000 | Nil | 2 | 70,001 to 200,000 | 5% of the excess
  over 70,000 | 3 | 200,001 to 800,000 | 6,500 + 15% of the excess over 200,000 | 4 | 800,001 and above | 96,500 + 25%
  of the excess over 800,000"; s. 205(a): "An annual standard deduction for a natural person, in an amount of up to
  $70,000, is reflected in the tax table of Section 200(a) as a zero bracket amount."
* Amending Acts on the LRA page, read by OCR: the Tax Amendment Act of 2024 (chapters 8 and 10: withholding, goods and
  services tax), the Tax Amendment Act of December 2024 (ss. 602, 702, 741, withholding on payments, excise), the Act
  amending ss. 1003 and 1066(a) (VAT 15 %), the Tax Amendment Act of December 2025 (excise; for 2026): none amends
  s. 200(a). Amendments between the 2020 consolidation and 2024 that the LRA page does not list were not searched
  (no other source): grade A with that caveat.
Currency: the table is in Liberian dollars (LRD); amounts in US dollars must be converted by the user.
NASSCORP employee contribution: 4 % of the adult's `socialContributionAssessmentBase`, or of the whole wage when it is not
given or 0 (model quality sweep, 1 Dec 2026); an input `nasscorpEmployee` (annual LRD) replaces it.
-/

namespace LrTax
open TaxKernel

/-- s. 200(a)(3)(A), annual, Liberian dollars. -/
def sched : Schedule := Schedule.ofList [(0, 0), (70000, 500), (200000, 1500), (800000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def personWithAdditionalIncome (adult : Adult) (additionalIncome : Int) : Int × Int :=
  let ti := pos (adult.wages + adult.selfEmployment + additionalIncome)
  (sched.tax Rule.unitDown ti, ti)

def person (a : Adult) : Int × Int := personWithAdditionalIncome a 0

/-- The employee's 4 % (Executive Law s. 89.16 (a); NASSCORP General Regulations 2023 reg. 15, Schedule I (b)) on the
adult's `socialContributionAssessmentBase` when it is given and positive, otherwise on the whole wage (an absent key and 0 read alike), as the employer's 4 % + 2 % in
`LrGlobal.Social` (no ceiling). Model quality sweep, 1 Dec 2026: the default had been no contribution. -/
def employeeContributionBases (c : HouseholdLine) : List Int :=
  c.adults.zipIdx.map fun (a, owner) =>
    let adult := (TaxKernel.K.«adults».arr c.raw)[owner]?.getD Lean.Json.null
    let given := pos (TaxKernel.K.«socialContributionAssessmentBase».int adult)
    if given > 0 then given else pos a.wages

def outWithAnnualIncome (c : HouseholdLine) (gains pensions dividends : List Int) : Out :=
  let ps := c.adults.zipIdx.map fun (adult, owner) =>
    -- LRC s. 201(b)(3): gross income includes interest, dividends and rents; s. 200(a): one annual table on the
    -- resident's taxable income; the tax withheld on such payments (s. 905) is a payment on account, not a final
    -- tax of a resident individual. The household scalars (net rent, which may be a loss) are the first adult's.
    personWithAdditionalIncome adult (gains[owner]?.getD 0 + pensions[owner]?.getD 0 + dividends[owner]?.getD 0
      + (if owner == 0 then pos c.interest + pos c.dividends + c.rentalIncome else 0))
  let suppliedSocial := c.int? "nasscorpEmployee"
  let bases := employeeContributionBases c
  let coveredPay := sumInts bases
  let assessed := suppliedSocial.isNone && coveredPay > 0
  let soc := suppliedSocial.getD (coveredPay * 4 / 100)
  let missingBase := (c.adults.zip bases).any fun (adult, base) => adult.wages > 0 && base == 0
  let socialNotes :=
    if !assessed then ["NASSCORP employee contribution: decree not reached (input nasscorpEmployee reported only)"]
    else if missingBase then ["NASSCORP employee contribution: wages without an insurable earnings base are not assessed"]
    else []
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and net rents: in the annual taxable income of the first adult (LRC ss. 200(a), 201(b)(3)); withholding (s. 905) is a credit and is not shown; the LRD 200 interest exclusion of s. 202 not applied"] else []) ++
    (if c.capitalGains ≠ 0 then ["gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled"] else [])
  Out.make c "LR" "LRD" (sumInts (ps.map (·.1))) (employeeSocial := pos soc)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.2))),
      Out.dStr "note" "individual taxation; s. 200(a) table (standard deduction 70,000 as the zero bracket, s. 205(a)); LRD"] ++
      (if gains.any (· ≠ 0) then [Out.d "taxableInvestmentGain" (sumInts gains)] else []) ++
      (if pensions.any (· ≠ 0) then [Out.d "taxablePrivatePension" (sumInts pensions)] else []) ++
      (if dividends.any (· ≠ 0) then [Out.d "taxableDividend" (sumInts dividends),
        Out.dStr "taxableDividendStatute" "LRC ss. 200(a)(3)(A), 201(b)(3) and 201(c)"] else []) ++
      (if assessed then [Out.d "nasscorpEmployeeAssessmentBase" coveredPay,
        Out.dStr "nasscorpEmployeeStatute" "Executive Law s. 89.16(a), (f) and (g); NASSCORP General Regulations 2023 reg. 15 and Schedule I(b)"] else []))
    (unsupported := unsup ++ socialNotes ++ [
      "business income taxed on the same table without business deductions", "amounts paid in US dollars must be converted to LRD by the user"])

def out (c : HouseholdLine) : Out := outWithAnnualIncome c [] [] []

def country : Country := { code := "LR", name := "Liberia (Revenue Code 2000 as amended)", currency := "LRD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The printed fixed amounts of the s. 200(a) table: 6,500 at 200,000 and 96,500 at 800,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 200000 = 6500 ∧ sched.tax Rule.unitDown 800000 = 96500
#guard sched.tax Rule.unitDown 70000 = 0

-- provenance: statute (law/lr_nasscorp_act_2016_20261213.txt line 478, NASSCORP Act s. 89.16(a): "4% employer contribution
-- and 4% employee contribution"): wages 1 234 567 -> 1234567*4/100 = 49382.68 -> 49382
#guard (out { id := "h", adults := [{ wages := 1234567 }] }).employeeSocial == 49382

end LrTax

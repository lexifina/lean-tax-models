import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Federated States of Micronesia: national wage and salary tax (54 F.S.M.C. ch. 1) and FSM Social Security
(53 F.S.M.C.), calendar year 2025

Sources (files in `fm/law/`): the Code of the Federated States of Micronesia Annotated 2014 edition, as published by
the FSM Legal Information System (fsmlaw.org, the publisher Global law uses for the FSM; `T54_Ch01_SubChpII_2014.html`,
`T53_Ch06_2014.html`, `T53_Ch09_2014.html`):
* 54 F.S.M.C. 121: "There shall be assessed, levied, collected, and paid a tax of six percent upon the first $11,000
  and ten percent upon the amount over the first $11,000 of all wages and salaries received by every employee, as
  defined, except as provided in section 122 of this chapter."
* 54 F.S.M.C. 122(1): "Every employee, as defined, except those whose gross annual wages and salaries are $5,000 or
  more, shall be allowed a deduction of $1,000 per year from all wages and salaries subject to tax levied by section
  121"; (2) claimed by refund under § 123.
* 54 F.S.M.C. 141 (gross revenue tax on a "business", which excludes employees): "$80 per year upon that portion of
  ... gross revenues ... which does not exceed $10,000", "three percent ... in excess of $10,000"; "(3) Businesses
  which earn gross revenues of not more than $2,000 per year are exempt".
* 53 F.S.M.C. 901(1)(g): employee tax "with respect to wages paid on and after January 1, 2013, the rate shall be seven
  point five (7.5) percent"; 53 F.S.M.C. 603(15)(a): wages exclude "that part of remuneration ... in excess of $9,000
  beginning on January 1, 2023, and in excess of $10,000 beginning on January 1, 2028, paid in a quarterly reporting
  period by one employer".
* Later amendments: Global law's record of FSM public laws (323 laws to 2026-11-03) holds no law amending §§ 121, 122,
  141, 603 or 901 (searches "121 of title 54", "122 of title 54", "chapter 1 of title 54", "section 603/901 of title
  53"); PL 21-145 (2020) adds § 161 (unemployment assistance, 10 %), not wages.
-/

namespace FmTax
open TaxKernel

/-- 54 F.S.M.C. 121. -/
def sched : Schedule := Schedule.ofList [(0, 600), (11000, 1000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- 54 F.S.M.C. 122: $1,000 deduction for employees with gross annual wages under $5,000. -/
def lowWageDeduction : Int := 1000
def lowWageLimit : Int := 5000
/-- 53 F.S.M.C. 901(1)(g) and 603(15)(a) (quarterly ceiling per employer, 2023-2027). -/
def ssRate : Int := 750
def ssQuarterCap : Int := 9000
/-- 54 F.S.M.C. 141. -/
def grtFlat : Int := 80
def grtBand : Int := 10000
def grtRate : Int := 300
def grtExempt : Int := 2000

def wageTax (w : Int) : Int :=
  let base := if w < lowWageLimit then pos (w - lowWageDeduction) else w
  sched.tax Rule.unitDown (pos base)

/-- Covered wages, paid evenly across four quarters and `n` employers in equal shares:
    53 F.S.M.C. 603(15)(a), "$9,000 beginning on January 1, 2023 ... by one employer".
    The next scheduled ceiling begins in 2028; this ceiling applies in 2025 and 2026. -/
def ssAssessable (n : Int) (w : Int) : Int :=
  min (pos w) (4 * ssQuarterCap * max 1 n)

/-- Final annual employee liability after the automatic section 904 refund: "the excess employee tax ...
    shall be refunded ... provided, that the excess employee taxes are one dollar or more".
    Covered wages are reported and contributions paid. The refund is measured before whole-dollar rounding.
    Section 904: "No refund ... to the employer or employers"; employer contributions retain each employer's cap. -/
def ssEmployee (n : Int) (w : Int) : Int :=
  let withheld := ssRate * ssAssessable n w
  let excess := pos (withheld - ssRate * ssAssessable 1 w)
  let refund := if excess ≥ BP then excess else 0
  divR .down (withheld - refund) BP

/-- Section141 arithmetic for a supplied gross-receipts base with no qualified deductions.
    This helper cannot assess the canonical selfEmployment field, which is net profit.
    Both-year source/contract review: owners/FM/SELF_EMPLOYMENT_BASE_REVIEW.md. -/
def grossRevenueTax (g : Int) : Int :=
  if g ≤ grtExempt then 0 else grtFlat + divR .down (grtRate * pos (g - grtBand)) BP

structure Person where
  wages : Int
  tax : Int
  grt : Int
  ss : Int

/-- 53 F.S.M.C. 603(10),(12),(15)(f), unchanged in 2025/2026 under the read amendment chain:
    covered employment excludes "family employment"; the worker may seek a Board determination
    that it is "bona fide covered employment". The adult exception flag fmFamilyEmployment states
    that all supplied annual wages are from employment by a household member, parent, son or daughter.
    fmFamilyEmploymentBoardCovered states an actual affirmative Board determination for those wages.
    Family ownership of a corporation or a pending application does not establish either fact.
    Sources, original words, year/version/hash and conditions: owners/FM/FAMILY_EMPLOYMENT_REVIEW.md. -/
def ssCovered (c : HouseholdLine) (k : Nat) : Bool :=
  let a := ((TaxKernel.K.«adults».arr c.raw)[k]?).getD Lean.Json.null
  !(TaxKernel.K.«fmFamilyEmployment».bool a) || TaxKernel.K.«fmFamilyEmploymentBoardCovered».bool a

/-- 53 F.S.M.C. 603(15): "cash value of all remuneration paid in any medium other than cash".
    Existing employerHousingValue is annual rental value additional to cash wages. Section603(15)(d)
    excludes noncash pay for service outside the employer's trade/business or domestic service in the
    employer's private home; fmHousingNonCashExcluded states those exception facts for this value.
    54 F.S.M.C.112(13)(c), PL21-250, excludes furnished housing from wage tax, so cash wages stay unchanged.
    Original words, both-year law versions and cash-net convention: owners/FM/HOUSING_REVIEW.md. -/
def ssRemuneration (c : HouseholdLine) (k : Nat) (a : Adult) : Int :=
  let raw := ((TaxKernel.K.«adults».arr c.raw)[k]?).getD Lean.Json.null
  let housing := if TaxKernel.K.«fmHousingNonCashExcluded».bool raw then 0 else pos (TaxKernel.K.«employerHousingValue».int raw)
  pos a.wages + housing

def person (n : Int) (a : Adult) (covered : Bool := true) (socialWages : Int := -1) : Person :=
  let w := pos a.wages
  { wages := w, tax := wageTax w, grt := 0, ss := if covered then ssEmployee n (if socialWages < 0 then w else socialWages) else 0 }

def out (c : HouseholdLine) : Out :=
  let n := (c.int? "fmEmployers").getD 1
  let ps := c.adults.zipIdx.map (fun (a, k) => person n a (ssCovered c k) (ssRemuneration c k a))
  let unsup :=
    (if c.adults.any (fun a => a.pension ≠ 0) then ["pension income: payer and source are unidentified; payments from a trust/annuity to or on behalf of an employee or beneficiary are excluded under 54 F.S.M.C. 112(13)(e) (PL21-250), but other pension classes are not modelled"] else []) ++
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employment: the input is net profit, not gross receipts; gross revenue tax under 54 F.S.M.C. 112(5),(8),141 cannot be assessed without gross receipts and qualifying deduction facts, so no GRT is computed from this amount; this is not an exemption; self-employed social security under 53 F.S.M.C. 603 requires prior-year gross revenue and employee-quarter facts and is not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["investment income: business classification is unresolved; 54 F.S.M.C. 112(1),(5) (PL21-250) includes receipts from business capital, including interest, rentals and royalties, in gross revenues subject to section 141; these receipts are not computed from generic investment fields; state taxes not modelled"] else [])
  Out.make c "FM" "USD" (sumInts (ps.map (·.tax)))
    (surtaxes := [("GrossRevenueTax", sumInts (ps.map (·.grt)))])
    (employeeSocial := sumInts (ps.map (·.ss)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.wages))), Out.d "socialSecurityEmployee" (sumInts (ps.map (·.ss))),
      Out.dStr "note" "national wage tax 6 % to $11,000 and 10 % above (§ 121); $1,000 deduction below $5,000 of wages (§ 122); employee social security 7.5 % to $9,000 a quarter after the annual excess-contribution refund (53 F.S.M.C. 603, 901, 904)"])
    (unsupported := unsup ++ ["covered wages reported and contributions paid evenly across quarters and employers (input fmEmployers, default 1); employee tax is final after the section 904 refund, employer tax retains each employer cap"])

def country : Country := { code := "FM", name := "Micronesia (54 F.S.M.C. ch. 1; 53 F.S.M.C.)", currency := "USD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- § 121: 6 % of 11,000 = 660. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageTax 11000 = 660
#guard wageTax 20000 = 660 + 900
/- § 122 cliff: at $4,999 of wages the tax is 6 % of 3,999 = 239; at $5,000 it is 300 (+61 for $1 more). -/
#guard wageTax 4999 = 239
#guard wageTax 5000 = 300
/- Social security ceiling: 7.5 % of 36,000 = 2,700 a year with one employer. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssEmployee 1 50000 = 2700
#guard ssEmployee 2 50000 = 2700
#guard ssAssessable 2 50000 = 50000
#guard ssEmployee 2 36013 = 2700 ∧ ssEmployee 2 36014 = 2700
#guard grossRevenueTax 2000 = 0 ∧ grossRevenueTax 2001 = 80 ∧ grossRevenueTax 20000 = 380

-- provenance: statute (54 FSMC 121 "six percent upon the first $11,000 and ten percent upon the amount over": 660 + 12456 x 10% = 1905.6 -> 1905)
#guard wageTax 23456 = 1905
-- provenance: statute (54 FSMC 122 $1,000 deduction below $5,000: (3456 - 1000) x 6% = 147.36 -> 147)
#guard wageTax 3456 = 147

end FmTax

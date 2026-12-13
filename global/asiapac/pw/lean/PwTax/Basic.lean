import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Palau: wage and salary tax, Palau National Code Title 40 ch 11 as amended by the Palau Tax Reform Act (RPPL No.
11-11), tax year 2025 (calendar year)

Sources (official; files in `pw/law/`):
* RPPL No. 11-11 (Passed as Senate Bill No. 11-15, SD1; palaugov.pw, `RPPL-11-11.pdf`, 107 pages with a text layer):
  Section 5 amends 40 PNC § 1101: "There shall be assessed, levied, collected, and paid a tax of six percent (6%) upon
  the first eight thousand dollars ($8,000), ten percent (10%) upon the amount over the first eight thousand dollars
  ($8,000) but not over forty thousand dollars ($40,000), and twelve percent (12%) upon the amount over the first
  forty thousand dollars ($40,000) of all wages and salaries received by every employee." and § 1104: "If it is shown
  upon application by an employee who is a citizen of the Republic that the employee earned fifteen thousand dollars
  ($15,000) or less in a tax year, then the Director shall refund ... the entire amount of tax withheld from the
  citizen employee's wages or salary pursuant to Section 1101." plus a refund of tuition and donations "not exceed[ing]
  ten percent (10%) of the income taxes paid by that employee in that tax year". Section 21(a): "this Act shall be
  effective on January 1, 2023". § 1106: social assistance payment for the informal makit sector (not modelled).
* Palau National Code Title 40 (palaugov.pw, 2018 consolidation, `Palau-National-Code-Title-40.pdf`): background.
* RPPL 11-34 § 27 (2024-06-10), retained in 40 PNC § 1104 (2026-11-03): "earned more than fifteen thousand
  dollars ($15,000) and not more than thirty thousand dollars ($30,000) in a tax year" is eligible for the
  fixed refund, "the amount of four hundred eighty dollars ($480)". The two boundaries apply to earnings
  before rounding to whole dollars; the § 1101 base and charge retain the model's whole-dollar convention.
-/

namespace PwTax
open TaxKernel

/-- 40 PNC § 1101 as amended by RPPL 11-11 s 5 (from 1 January 2023). -/
def sched : Schedule := Schedule.ofList [(0, 600), (8000, 1000), (40000, 1200)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- 40 PNC § 1104: full refund for a citizen employee who "earned fifteen thousand dollars ($15,000) or less". -/
def citizenRefundLimit : Int := 15000
def citizenPartialRefundLimit : Int := 30000
def citizenPartialRefund : Int := 480

-- provenance: statute (40 PNC § 1101: 6 % on the first $8,000, 10 % to $40,000, 12 % above: 52,345 -> 480 + 3,200 + 12,345 x 12 % (1,481.4) = 5,161.4 -> 5,161)
#guard sched.tax Rule.unitDown 52345 == 5161

structure Person where
  wages : Int
  taxBeforeRefund : Int
  refund : Int
  tax : Int

/-- One employee: the tax is on "all wages and salaries received by every employee" (no allowance), withheld by the
    employer; § 1104 gives citizens a full or fixed refund on application, by annual earnings.
    "Earned" is read as wages and salaries (the tax base); the refund is modelled as claimed. -/
def person (citizen : Bool) (a : Adult) (wageInput : Option Lean.JsonNumber := none) : Person :=
  let w := pos a.wages
  let t := sched.tax Rule.unitDown w
  let wageInput := wageInput.filter fun amount => numToInt amount == a.wages
  let atMost (limit : Int) : Bool :=
    match wageInput with
    | some amount => decide (amount.mantissa ≤ limit * (10 : Int) ^ amount.exponent)
    | none => decide (w ≤ limit)
  let r := if !citizen then 0
    else if atMost citizenRefundLimit then t
    else if atMost citizenPartialRefundLimit then citizenPartialRefund
    else 0
  { wages := w, taxBeforeRefund := t, refund := r, tax := t - r }

-- provenance: statute (40 PNC § 1104: citizen «fifteen thousand dollars ($15,000) or less» -> full refund; «more than fifteen thousand dollars ($15,000) and not more than thirty thousand dollars ($30,000)» -> «four hundred eighty dollars ($480)». Tax at 30,000: 480 + 22,000 x 10 % = 2,680, less 480 = 2,200; at 30,001: 2,680.1 -> 2,680, no refund; at 15,000: 0; at 15,001: 480 + 7,001 x 10 % = 1,180.1 -> 1,180, less 480 = 700; non-citizen 30,000: 2,680)
#guard [(person true { wages := 30000 }).tax, (person true { wages := 30001 }).tax, (person true { wages := 15000 }).tax, (person true { wages := 15001 }).tax, (person false { wages := 30000 }).tax] == [2200, 2680, 0, 700, 2680]

def out (c : HouseholdLine) : Out :=
  let citizen := (c.bool? "citizen").getD true
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let ps := c.adults.zipIdx.map fun (adult, index) =>
    let wageInput : Option Lean.JsonNumber := do
      let rawAdult ← rawAdults[index]?
      match rawAdult.getObjVal? TaxKernel.K.«wages».name with
      | .ok (.num amount) => some amount
      | _ => none
    person citizen adult wageInput
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["business income: on the 2026 key the business profits tax (12 % of net income, gross revenue above $300,000) or the 4 % gross revenue tax of non-registered persons (gross revenue above $50,000) is a line of its own; the 2025 key does not compute it"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["investment income: not taxed by § 1101 (wages only); other provisions of RPPL 11-11 not modelled"] else [])
  Out.make c "PW" "USD" (sumInts (ps.map (·.tax)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.wages))), Out.d "taxBeforeCitizenRefund" (sumInts (ps.map (·.taxBeforeRefund))),
      Out.d "citizenRefund" (sumInts (ps.map (·.refund))),
      Out.dStr "note" "wage and salary tax 6/10/12 % (8,000/40,000), individual; § 1104 citizen refund assumed claimed (citizen defaults to true)"])
    (unsupported := unsup ++ ["social security (41 PNC) and Civil Service Pension Plan contributions not reached: employeeSocial = 0",
      "tuition and donation refund (§ 1104, up to 10 % of tax) needs inputs not in the contract"])

def country : Country := { code := "PW", name := "Palau (40 PNC ch. 11, RPPL 11-11)", currency := "USD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- § 1101: 6 % of 8,000 = 480; + 10 % of 32,000 = 3,200 at 40,000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 8000 = 480
#guard sched.tax Rule.unitDown 40000 = 3680
/- § 1104: the full and fixed citizen refunds have different upper limits. -/
#guard (person true { age := 30, wages := 15000, selfEmployment := 0, pension := 0 }).tax = 0
#guard (person true { age := 30, wages := 15001, selfEmployment := 0, pension := 0 }).tax = 700
#guard (person false { age := 30, wages := 15000, selfEmployment := 0, pension := 0 }).tax = 1180

end PwTax

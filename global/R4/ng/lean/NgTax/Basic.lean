import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Nigeria: personal income tax under the Personal Income Tax Act (Cap. P8), year of assessment 2025 (Lagos State PAYE)

The Nigeria Tax Act 2025 (Global law `nigeria/national/acts/tax`) applies from 1 January 2026 and is not used for 2025.
Statutes read (the Lagos State Internal Revenue Service's "Tax Legislations" page, lirs.gov.ng; scanned gazettes read
by OCR and checked against the page image; files in `ng/law/`):
* Personal Income Tax (Amendment) Act 2011 No. 20 (PITA-Ammendment.pdf, sha256 f8c30828…), s. 34, new Sixth Schedule:
  "(1) A consolidated relief allowance … ₦200,000 plus 20 per cent of gross income. (2) Tax Exempt: … (d) National
  Pension Scheme …"; "Graduated Tax rates … subject to a minimum tax of 1 per cent of Gross Income whichever is higher.
  1. First ₦300,000 @ 7 per cent 2. Next ₦300,000 @ 11 3. Next ₦500,000 @ 15 4. Next ₦500,000 @ 19 5. Next
  ₦1,600,000 @ 21 6. Above ₦3,200,000 @ 24 per cent" (page 13 image checked); s. 5: s. 33 (1) "consolidation relief
  allowance of ₦200,000.00 subject to a minimum of 1 percent of gross income whichever is higher plus 20 per cent of
  the gross income".
* Finance Act 2020 (FINANCEACT.pdf, sha256 9b9148fc…) s. 29: s. 33 (2) "gross income" = "income from all sources less
  all non-taxable income, income on which no further tax is payable, tax-exempt items listed in paragraph (2) of the
  Sixth Schedule"; s. 30: s. 37 proviso, minimum tax "shall not apply to a person … where such person earns the
  National Minimum Wage or less from an employment".
* Pension Reform Act 2014 (pencom.gov.ng PRA_2014.pdf, sha256 66c91953…, OCR) s. 4 (1) (b) "a minimum of eight per cent
  by the employee" of "monthly emoluments".
Unit: individual. PRA2014 s120 defines monthly emoluments as contract-defined total, not less than basic salary,
housing allowance and transport allowance (official enrolled copy visually read; owners/NG/PRA_HELD_REVIEW.md).
The ordinary contribution estimate still uses total wages; payment and employment-contract facts are not represented.
PRA5(1)(a) Nigerian Armed Forces membership removes the inferred compulsory contribution on both year keys.
Section4(7) permits voluntary contributions under guidelines; no actual voluntary amount is inferred.
-/

namespace NgTax
open TaxKernel

/-- Sixth Schedule tax table (PITA (Amendment) Act 2011 s. 34). -/
def sched : Schedule :=
  Schedule.ofList [(0, 700), (300000, 1100), (600000, 1500), (1100000, 1900), (1600000, 2100), (3200000, 2400)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def craFixed : Int := 200000
def craPct : Int := 2000
def craMinPct : Int := 100
def minTaxPct : Int := 100
def pension : Contribution := { name := "pension (PRA 2014 s. 4)", sched := Schedule.flat 800 }

-- provenance: property (well-formedness of the parameter record)
theorem pension_valid : TaxKernel.Contribution.wf pension = true := by decide

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- Finance Act 2020 s. 33 (Third Schedule para. 33): "The income of a person from an employment where such person
earns gross income of National Minimum Wage or less from such employment" is exempt; s. 30 (s. 37 proviso): the minimum
tax "under this section or as provided for under the Sixth Schedule ... shall not apply to a person in any year of
assessment where such person earns the National Minimum Wage or less from an employment" (s. 108: the extant National
Minimum Wage under the National Minimum Wage Act).
2025 statutory monthly amount: "the lowest-earning workers will now earn at least N70,000 a month"
(President's enacted-law broadcast, 4 August 2024, https://statehouse.gov.ng/president-tinubus-broadcast-on-the-nationwide-protest/;
SHA256 fa2a4c8f616dfc9e0870a321ed8c43e86cda48a0cd8d1fd6a2cecef0d98da237).
NSIWC implementation circular published 30 September 2024, held owners/NG/law/minimum_wage;
full source hashes, quotations and conditions in owners/NG/MINIMUM_WAGE.md.
The annual contract compares full-year employment wages with twelve monthly amounts; employment duration is not represented.
The country computation supplies the statute's amount, independently of the legacy optional case key. -/
def minimumWageMonthly2025 : Int := 70000

def earnsMinWageOrLess (nmw : Option Int) (a : Adult) : Bool :=
  match nmw with
  | some w => a.wages > 0 && a.wages ≤ 12 * w
  | none => false

/-- (tax, taxable income, gross income, pension) of one person.
PITA Cap. P8 s. 20(1)(b) ("interest on loans for developing an owner-occupied residential house"): deducted in
ascertaining income under Part II s. 20 before s. 33(1)-(2) consolidated relief allowance, leaving PRA 2014 s. 4(1)
pension and s. 37 / Third Schedule para. 33 minimum-wage checks on employment wages unchanged. -/
def person (nmw : Option Int) (a : Adult) (rental : Int) (praArmedForcesMember : Bool := false) (homeLoanInt : Int := 0) : Int × Int × Int × Int :=
  -- PRA2014 s5(1)(a), assented official enrolled copy: "including members of the Armed Forces".
  -- Per-adult Nigerian membership fact; voluntary s4(7) payments are not inferred.
  -- Official URL, hash, year qualifications and all conditions: owners/NG/PRA_HELD_REVIEW.md.
  let pen := if praArmedForcesMember then 0 else pension.amount a.wages
  let exempt := earnsMinWageOrLess nmw a
  let empIncome := if exempt then 0 else a.wages - pen
  let gi := pos (empIncome + a.selfEmployment + rental - pos homeLoanInt)
  -- PITA s. 33 (2) (Finance Act 2020 s. 29): "gross income" is income from all sources less the tax-exempt items of
  -- Sixth Schedule para. (2), which lists (d) National Pension Scheme: the relief base is AFTER pension (Q36).
  let cra := max craFixed (pct craMinPct gi) + pct craPct gi
  let ti := pos (gi - cra)
  let t := sched.tax Rule.unitDown ti
  (if exempt then t else max t (pct minTaxPct gi), ti, gi, pen)

/-- Allocate a household-level deduction across adults (50/50 when 2 earners, shifting any unused excess over a low/zero-income spouse's pre-deduction income to the other spouse). -/
def allocHhDed (incomes : List Int) (ded : Int) : Nat → Int :=
  let d := pos ded
  if d == 0 then fun _ => 0 else
  match incomes with
  | [_] => fun i => if i == 0 then d else 0
  | i0 :: i1 :: _ =>
    let b0 := pos i0
    let b1 := pos i1
    let u0 := min b0 (half1 d)
    let u1 := min b1 (half2 d)
    let s0 := min b0 (u0 + (half2 d - u1))
    let s1 := min b1 (u1 + (d - s0 - u1))
    fun i => if i == 0 then s0 else if i == 1 then s1 else 0
  | [] => fun _ => 0

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let nmw := some minimumWageMonthly2025
  let members := (TaxKernel.K.«adults».arr c.raw).toList.map (fun j => TaxKernel.K.«ngPraArmedForcesMember».bool j)
  let hli := pos ((c.int? "homeLoanInterest").getD ((c.int? "ngHomeLoanInterest").getD 0))
  let preGis := (c.adults.zip (List.range n)).map fun (a, i) =>
    let pen := if (members[i]?).getD false then 0 else pension.amount a.wages
    let emp := if earnsMinWageOrLess nmw a then 0 else a.wages - pen
    pos (emp + a.selfEmployment + share c.rentalIncome i)
  let hliFor := allocHhDed preGis hli
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    person nmw a (share c.rentalIncome i) ((members[i]?).getD false) (hliFor i)
  Out.make c "NG" "NGN" (sumInts (rs.map (·.1))) (employeeSocial := sumInts (rs.map (·.2.2.2)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2.1))), Out.d "grossIncome" (sumInts (rs.map (·.2.2.1))),
      Out.dStr "region" "Lagos State (PITA is uniform; administered by the State of residence)"])
    (unsupported := (if members.any id then ["PRA2014 s5(1)(a): declared Nigerian Armed Forces member has no compulsory scheme contribution; s4(7) voluntary contributions not represented", "2025 military-wage PIT exemption and later amendments unread; existing ordinary PIT computation with no inferred compulsory contribution deduction"] else []) ++ [
      "National Housing Fund (2.5 %) and NHIS contributions not modelled (Acts not read)",
      "interest and dividends: final withholding tax (no further tax), rates not read; excluded",
      "pensions and capital gains (Capital Gains Tax Act) not modelled",
      "PRA2014 s120 monthly emoluments are contract-defined total, not less than basic salary plus housing and transport; ordinary estimate uses total wages; actual payments, employer count and voluntary contributions not represented",
      "minimum tax (Sixth Schedule: 1 per cent of 'Gross Income') read on the s. 33 (2) gross income (net of the tax-exempt pension contribution), as the consolidated relief allowance in the same sentence"])

def country : Country := { code := "NG", name := "Nigeria (PITA, Lagos)", currency := "NGN", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The table's cumulative tax at the top of each band: -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.ticks 3200000 = (21000 + 33000 + 75000 + 95000 + 336000) * BP

/- FA 2020 Third Schedule para. 33/s. 37 proviso, statutory monthly amount for 2025: N70,000.
N840,000 annual employment wages are exempt; N840,001 remain under the ordinary tariff.
The direct helper's `none` guard below tests parameter mechanics, not the country year's statutory result. -/
def adultW (w : Int) : Adult := { age := 40, wages := w, selfEmployment := 0, pension := 0 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person (some 70000) (adultW 840000) 0).1 = 0
#guard (person (some 70000) (adultW 840001) 0).1 = 34006
#guard (person none (adultW 100000) 0).1 = 920

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "statutory-minimum-2025", adults := [adultW 840000] }).incomeTax = 0
#guard (out { id := "ordinary-above-minimum-2025", adults := [adultW 840001] }).incomeTax = 34006
-- PITA Cap. P8 s. 20(1)(b): wages N5,000,000 (pension N400,000), homeLoanInterest N600,000 -> gi N4,000,000, CRA N1,000,000, ti N3,000,000 -> tax N518,000 (vs N627,200 without loan interest).
#guard (out { id := "hli-2025", adults := [adultW 5000000], raw := Lean.Json.mkObj [("homeLoanInterest", Lean.Json.num 600000)] }).incomeTax = 518000


-- provenance: statute (PITA s. 33(1): CRA "N200,000 subject to a minimum of 1 percent of gross income whichever is higher plus 20 per cent"; wages 30,000,000: pension 8 % 2,400,000, gi 27,600,000, CRA max(200,000; 276,000) + 5,520,000 = 5,796,000, ti 21,804,000; tax 560,000 + 24 % x 18,604,000 = 5,024,960)
#guard (person none (adultW 30000000) 0).1 = 5024960

end NgTax

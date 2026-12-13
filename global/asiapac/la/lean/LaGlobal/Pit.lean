import LaTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys

/-! 2025 fix LA 2025-FIX-B17 (builder B17; research R14, errata "la pit, 8, 11"): social security is computed on the insured wage
up to LAK 4,500,000 a month, for the employee's 5.5 % and the employer's 6 % alike (PwC Worldwide Tax Summaries Lao PDR,
reviewed 7.8.2026: "base capped at LAK 4,500,000 a month"; Law on Social Security 54/NA art. 77: the government sets the
ceiling). The vendored 1.x code (LaTax/Basic.lean) applies no ceiling and is not edited: `out25` is its `out` (copied) with
`sscMonth25`. Legacy mode (no `--global`) is the 1.x program. -/
namespace LaGlobal
open TaxKernel LaTax

/-- The monthly ceiling of the insured wage (SSL art. 77; PwC 2026). -/
def sscCeiling : Int := 4500000

def sscMonth25 (m : Int) : Int := divR .down (550 * min (pos m) sscCeiling) BP
def ssc25 (wages : Int) : Int := perPeriod 12 sscMonth25 wages

/-- Input `adults[i].laPublicPersonnel` = true: the adult is public personnel insured in the civil-service scheme. Absent: not. -/
def pubAt (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (Lean.Json.arr xs) =>
    match xs[i]? with
    | some a => (match a.getObjVal? TaxKernel.K.«laPublicPersonnel».name with | .ok (Lean.Json.bool true) => true | _ => false)
    | none => false
  | _ => false

/-- SSL No. 54/NA art. 74(1.2): public employees pay 8 % of the insured pay (no ceiling applied: art. 77 amount not established). -/
def sscMonthPub (m : Int) : Int := divR .halfUp (800 * pos m) BP
/-- Instruction 0819/MoF art. 33 ex. 1-2 and Law 67/NA art. 35(9): the salary-tax base is the wage less the employee's social contribution. -/
def pubTax (wages : Int) : Int := perPeriodIdx 12 (fun i m => monthTax i (pos m - sscMonthPub m)) wages

def out25 (c : HouseholdLine) : Out :=
  let wt := sumInts (c.adults.zipIdx.map fun (a, k) => if pubAt c k then pubTax a.wages else salaryTax a.wages)
  let ss := sumInts (c.adults.zipIdx.map fun (a, k) => if pubAt c k then perPeriod 12 sscMonthPub a.wages else ssc25 a.wages)
  let divTax := divR .down (1000 * pos c.dividends) BP
  let rentTax := divR .down (1000 * pos c.rentalIncome) BP
  Out.make c "LA" "LAK" wt (surtaxes := [("dividendTax", divTax), ("rentalIncomeTax", rentTax)])
    (employeeSocial := ss)
    (detail := [Out.d "salaryTaxJanAug" (sumInts (c.adults.map fun a => perPeriodIdx 12 (fun i m => if i < 8 then monthTax i m else 0) a.wages)),
      Out.dStr "note" "Law 67/NA (2019) art. 39(1) for January-August, amended Law on Income Tax (2025) art. 38(1) from 1 September 2025 (art. 74); bank-deposit interest exempt (art. 35(11) / 34(12)); dividends and rent 10 %"])
    (unsupported := (if c.adults.any (fun a => a.wages > 0) then ["social security: the insured-wage ceiling of LAK 4,500,000 a month is PwC's (2026); the government decision of SSL art. 77 itself was not read"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) then ["self-employment: the law taxes gross receipts of unregistered professionals by activity (art. 39/38 items 3-5); not mapped from net income"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: 2 % of the sale price of shares or land (art. 39(3) / 38(3)) needs the price"] else []) ++
      ["minimum wage (2025 law art. 34(1) and the note to art. 38(1)): bands used as printed; a government minimum-wage change in Sep-Dec 2025 was not checked"])

/-- The 1.x country with the social-security ceiling (2025 fix). -/
def country25 : Country := { LaTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- LAK 10 000 000 a month: 5.5 % of 4 500 000 = 247 500 a month with the ceiling; 550 000 without
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out25 { id := "t", adults := [{ wages := 120000000 }] }).employeeSocial == 2970000
#guard (LaTax.out { id := "t", adults := [{ wages := 120000000 }] }).employeeSocial == 6600000
-- under the ceiling nothing changes
#guard (out25 { id := "t", adults := [{ wages := 36000000 }] }).employeeSocial == (LaTax.out { id := "t", adults := [{ wages := 36000000 }] }).employeeSocial
end LaGlobal

namespace LaGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the social-security ceiling (`ofCountry`; 2025 fix). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end LaGlobal

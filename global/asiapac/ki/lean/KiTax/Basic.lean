import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Kiribati: ordinary cash employment income, 2025 and 2026

National Income Tax Act 2023 Schedule 1, quoted by Kiribati Tax Division in its
January 2026 Tax Obligation pamphlet, page 2:
https://tax.gov.ki/wp-content/uploads/2026/01/JAN-2026-Tax-Obligation-pamphlet.pdf
SHA256 3a6e3b86782839eb99c0ae565b192613a7fd97cf6275b2784956f88407b5ece3.
"Resident Individual tax rate commencing from 1 January 2014 to date":
"$0 - $5,000 Nil";
"$5,001 - $15,000 20% on the excess over $5,000, @ 2,000";
"$15,001 - $30,000 25% on the excess over $15,000, @ 3,750";
"$30,001 above 30% on the excess over $30,000".
"Non resident Individual & Company tax rates 30%".
The explicit period statement applies to the resident scale in 2025 and 2026.
The non-resident 2026 rate is separately stated. The 2025-published return
quotes that rate but has an unfilled tax year; the exact 2025 period is unread.

Base/scope: Tax Division Individual Income Tax Return and Instructions 2023,
May 2025 publication, Boxes 21, 31, 34 and instructions pp.9-10, 16-17:
https://tax.gov.ki/wp-content/uploads/2025/05/Individual-income-tax-return-and-instructions-2023.pdf
SHA256 caf2e908acff82abe2af72d321a897fed8801db0ceac494e0b192cee06364a63.
Box 21: "Gross Income Received from Employment"; Box 31 adds employment to
chargeable income; Box 34 applies the individual scale. Tax is calculated per adult.
Wages here mean ordinary cash employment income in scope of Kiribati taxation.
Resident/taxResident false selects the non-resident rate; the caller supplies status
and Kiribati-source wages. Residence determination, special employment exemptions,
foreign-income relief, business/property income and provident-fund deductions are
outside this initial implementation. Non-wage inputs are explicitly listed as unread.
Whole-AUD flooring is the existing model unit convention, not a statutory rounding claim.
-/

namespace KiTax
open TaxKernel Lean

def residentScale : Schedule :=
  Schedule.ofList [(0, 0), (5000, 2000), (15000, 2500), (30000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem residentScale_valid : TaxKernel.Schedule.wf residentScale = true := by decide

/-- A non-null status input at a more specific level takes precedence over fallback. -/
def hasResidenceFlag (j : Json) : Bool :=
  (match j.getObjVal? TaxKernel.K.«resident».name with | .ok .null => false | .ok _ => true | _ => false) ||
  (match j.getObjVal? TaxKernel.K.«taxResident».name with | .ok .null => false | .ok _ => true | _ => false)

/-- Non-boolean, non-null residence inputs do not determine a status. -/
def invalidResidenceFlag (j : Json) : Bool :=
  let invalid := fun k => match j.getObjVal? k with
    | .ok (.bool _) => false
    | .ok .null => false
    | .error _ => false
    | .ok _ => true
  invalid "resident" || invalid "taxResident"

def adultResident (c : HouseholdLine) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null
  if hasResidenceFlag a then
    TaxKernel.K.«resident».bool a true && TaxKernel.K.«taxResident».bool a true
  else
    TaxKernel.K.«resident».bool c.raw true && TaxKernel.K.«taxResident».bool c.raw true

/-- Malformed status at the applicable level does not determine residence. -/
def residenceInvalid (c : HouseholdLine) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null
  invalidResidenceFlag (if hasResidenceFlag a then a else c.raw)

/-- Conflicting booleans at the applicable level do not determine residence. -/
def residenceConflict (c : HouseholdLine) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null
  let j := if hasResidenceFlag a then a else c.raw
  match j.getObjVal? TaxKernel.K.«resident».name, j.getObjVal? TaxKernel.K.«taxResident».name with
  | .ok (.bool r), .ok (.bool t) => r != t
  | _, _ => false

def wageTax (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  if residenceConflict c i || residenceInvalid c i then 0
  else if adultResident c i then residentScale.tax Rule.unitDown (pos a.wages)
  else divR .down (30 * pos a.wages) 100

def unread (c : HouseholdLine) : List String :=
  (if c.adults.zipIdx.any (fun (a, i) => 0 < a.wages && residenceInvalid c i) then
    ["1100 employment income: non-boolean residence flag at the applicable level; wage tax for affected adults is not computed (grade C)"] else []) ++
  (if c.adults.zipIdx.any (fun (a, i) => 0 < a.wages && residenceConflict c i) then
    ["1100 employment income: conflicting residence flags at the applicable level; wage tax for affected adults is not computed (grade C)"] else []) ++
  (if c.year == 2025 && c.adults.zipIdx.any (fun (a, i) => 0 < a.wages && !residenceConflict c i && !residenceInvalid c i && !adultResident c i) then
    ["1100 non-resident employment: exact 2025 rate period is not confirmed; the 30% estimate is shown (grade C)"] else []) ++
  (if c.adults.any (fun a => a.selfEmployment != 0) then
    ["1100 self-employment income: on the 2026 key the business profit is taxed on a line of its own, stacked on the employment income (individual return Boxes 29, 31, 34); the 2025 key shows the employment component only"] else []) ++
  (if c.adults.any (fun a => a.pension != 0) then
    ["1100 pension and annuity income: not modelled (grade C); only the employment component is computed"] else []) ++
  (if c.interest != 0 || c.dividends != 0 || c.rentalIncome != 0 || c.capitalGains != 0 then
    ["1100 property income and gains: not modelled (grade C); only the employment component is computed"] else []) ++
  (if c.pensionContributions != 0 then
    ["1100 pension contribution treatment: not modelled (grade C); employment income is computed before any such deduction"] else []) ++
  (if c.charitable != 0 then
    ["1100 charitable contribution treatment: not modelled (grade C); the existing employment component is shown"] else []) ++
  (if TaxKernel.K.«kiSpecialEmploymentTreatment».bool c.raw ||
      (TaxKernel.K.«adults».arr c.raw).any (fun a => TaxKernel.K.«kiSpecialEmploymentTreatment».bool a) then
    ["1100 special employment exemptions or foreign-income relief: not modelled (grade C); ordinary gross-wage tax is shown"] else [])

def out (c : HouseholdLine) : Out :=
  -- 2 Dec 2026: Kiribati Provident Fund (kpf.com.ki, FAQ «How is my Provident Fund contribution calculated?»): «employee
  -- share from Basic Salary/Wage of $120 * 7.5% is equal to $9.00 • employer share for the deduction made is $9.00 •
  -- both shares as a compulsory rate of 15%». The Provident Fund Act itself was not read; the employee share is not
  -- deducted for income tax here.
  Out.make c "KI" "AUD" (sumInts (c.adults.zipIdx.map fun (a, i) => wageTax c i a))
    (employeeSocial := sumInts (c.adults.map fun a => (pos a.wages * 75) / 1000))
    (detail := [Out.dStr "statute" "Income Tax Act 2023 Schedule 1; Tax Division January 2026 pamphlet p.2 (resident scale effective 2014 to date)",
                Out.dStr "scope" "Ordinary cash employment income only; supplied residence and source status; special exemptions and foreign relief not determined",
                Out.dStr "rounding" "Whole-AUD floor per adult (model convention)"])
    (unsupported := unread c)

def country : Country :=
  { code := "KI", name := "Kiribati (ordinary employment income)", currency := "AUD", year := "2025", compute := out }

end KiTax

-- O3b literal pins: begin (expected values worked by hand from law/ki_taxdiv_jan2026_tax_obligation_pamphlet.txt; not the model's output)
-- provenance: official-example (Tax Division Jan 2026 pamphlet: "$15,001 - $30,000 25% on the excess over $15,000, @ 3,750"; "$30,001 above 30% on the excess over $30,000"): 40,000 -> 2,000 + 3,750 + 30 % x 10,000 = 8,750
#guard KiTax.residentScale.tax TaxKernel.Rule.unitDown 40000 == 8750
-- provenance: official-example (same pamphlet, 25 % band): 23,450 -> 2,000 + 25 % x 8,450 = 2,000 + 2,112.5 = 4,112.5, floor 4,112
#guard KiTax.residentScale.tax TaxKernel.Rule.unitDown 23450 == 4112
-- provenance: official-example (same pamphlet: "Non resident Individual & Company tax rates 30%"): non-resident wages 123,450 -> 37,035
#guard (KiTax.out { id := "o3b", year := 2026, adults := [{ wages := 123450 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])] }).incomeTax == 37035
-- provenance: official-example (kpf.com.ki FAQ "How is my Provident Fund contribution calculated?": "employee share ... $120 * 7.5% is equal to $9.00"; Provident Fund Act not read): wages 123,450 -> 7.5 % = 9,258.75, floor 9,258
#guard (KiTax.out { id := "o3b", year := 2026, adults := [{ wages := 123450 }] }).employeeSocial == 9258
-- O3b literal pins: end

import CuTax.Basic
import TaxKernel.Keys
import TaxKernel.WellFormed

/-! The standalone household interface computes an ordinary resident's own-account
income when no other income and no deductions or payments are supplied.
Ley 113 art. 20 permits deductions for "los gastos" and "los tributos pagados";
omitted deductible costs and payments are assumed zero. Art. 22: "treinta y
nueve mil ciento veinte pesos cubanos (39 120.00 CUP)" in 2025 and 2026.
Official 12 January 2026 consolidation:
https://www.parlamentocubano.gob.cu/sites/default/files/documento/2026-02/goc-2026-es1.pdf
SHA256 a70b93c9551b4508a2954a4a8e66da63450427552b1f8c921169fceca597815e.

Ley 181/2025 art. 49.1 applies to "trabajadores por cuenta propia" and "por los
ingresos obtenidos en el año 2025" the following bands: "Hasta 25.000,00 5%;
El exceso de 25.000,00 hasta 50.000,00 10%; ... 50.000,00 hasta 100.000,00
15%; ... 100.000,00 hasta 200.000,00 20%; ... 200.000,00 hasta 350.000,00
25%; ... 350.000,00 hasta 500.000,00 30%; ... 500.000,00 hasta 650.000,00
35%; ... 650.000,00 hasta 800.000,00 40%; ... 800.000,00 hasta 1.000.000,00
45%; El exceso de 1.000.000,00 50%". Official 29 December 2025:
https://www.mfp.gob.cu/ficheros/publicaciones/P-GOC%5B139-2025%5D.pdf
SHA256 585c30985dedbc10012935ae9ce12c84ce09380e5789730df0a07922c12384cd.

For 2026 use the general Ley 113 art. 26.1 scale, pending any later settlement
law: "Hasta 10 000.00 15 %; El exceso de 10 000.00 hasta 20 000.00 20 %;
El exceso de 20 000.00 hasta 30 000.00 30 %; El exceso de 30 000.00 hasta
50 000.00 40 %; El exceso de 50 000.00 50 %". Other income, nonzero or
invalid deductions, nonresidence, and nonordinary regimes stay uncomputed.
The global interface continues to calculate its own charge separately.
-/

namespace CuLegacy
open TaxKernel Lean

def absentOrZero (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.num n) => n.mantissa == 0
  | _ => false

def absentOrFalse (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.bool false) => true
  | _ => false

def absentOrAllowed (j : Json) (k : String) (allowed : List String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.str s) => allowed.contains s
  | _ => false

def absentOrEmptyArray (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def rawAdult (c : HouseholdLine) : Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => (a[0]?).getD Json.null
  | _ => Json.null

def eligible (c : HouseholdLine) : Bool :=
  let a := c.adults.headD {}
  (c.year == 2025 || c.year == 2026) && c.adults.length == 1 &&
  -- Ley 113 art.18(f): classified social-security pensions are exempt.
  a.selfEmployment > 0 && a.wages == 0 && a.pension >= 0 &&
  (a.pension == 0 || c.str? "cuPensionSource" == some "socialSecurity") &&
  c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 &&
  c.capitalGains == 0 && c.charitable == 0 && c.pensionContributions == 0 &&
  ["incomes", "disposals", "transfers"].all (absentOrEmptyArray c.raw) &&
  [c.raw, rawAdult c].all (fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    ["cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions",
     "cuSelfSocialContributionPaid"].all (absentOrZero j))

def schedule25 : Schedule := Schedule.ofList
  [(0,500), (25000,1000), (50000,1500), (100000,2000), (200000,2500),
   (350000,3000), (500000,3500), (650000,4000), (800000,4500), (1000000,5000)]

-- provenance: property (well-formedness of the parameter record)
theorem schedule25_valid : TaxKernel.Schedule.wf schedule25 = true := by decide

/-- Ley 113 arts.17(e),18(f),20,22,26(1): one resident owner,
nonbusiness rent and an identified exempt social-security pension. -/
def rentalEligible (c : HouseholdLine) : Bool :=
  let a := c.adults.headD {}
  (c.year == 2025 || c.year == 2026) && c.adults.length == 1 &&
  c.rentalIncome > 0 && a.wages == 0 && a.selfEmployment == 0 && a.pension >= 0 &&
  (a.pension == 0 || c.str? "cuPensionSource" == some "socialSecurity") &&
  c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  ["incomes", "disposals", "transfers"].all (absentOrEmptyArray c.raw) &&
  [c.raw, rawAdult c].all (fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    (match j.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
     | .error _ => true
     | .ok (.num n) => n.exponent == 0 && n.mantissa == 1
     | _ => false) &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions",
     "cuRentalAdvancePaid", "cuSelfSocialContributionPaid"].all (absentOrZero j))

def out (c : HouseholdLine) : Out :=
  if rentalEligible c then
    let base := pos (c.rentalIncome - CuTax.minimoExento)
    let tax := CuTax.sched.tax Rule.unitDown base
    Out.make c "CU" "CUP" tax
      (detail := [Out.d "taxableIncome" base, Out.dStr "note" "Ley113 arts17(e),18(f),20,22,26(1)"])
      (unsupported := ["rental: omitted deductible costs, taxes and advance payments assumed zero; early-payment relief not computed"])
  else if !eligible c then CuTax.out c else
  let base := pos ((c.adults.headD {}).selfEmployment - CuTax.minimoExento)
  let tax := (if c.year == 2025 then schedule25 else CuTax.sched).tax Rule.unitDown base
  Out.make c "CU" "CUP" tax
    (detail := [Out.d "taxableIncome" base, Out.dStr "note" "Ley113 arts20,22,26; Ley181 art49.1 for 2025 income"])
    (unsupported := ["self-employment: omitted deductible expenses, taxes and advance payments assumed zero; special social contribution not computed"] ++
      if c.year == 2026 then ["2026 general scale in force; later settlement-year legislation may change this amount"] else [])

def country : Country := { CuTax.country with compute := out, computeWith := fun _ c => out c }
end CuLegacy

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain CuLegacy.country args

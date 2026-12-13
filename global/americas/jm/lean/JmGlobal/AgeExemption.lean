import JmGlobal.NisDeduction
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Jamaica: age exemption before the income-tax bands, 2025 and 2026

Income Tax Act section 12(1)(ab); national Jamaica resident-household income tax.
TAJ, Income Tax for Pensioners and Golden Agers, amended November 2026, pp.1-2:
"A golden ager is an individual who is at least 65 years of age in any year of
assessment"; "This exemption may be utilized against the golden ager's income
from all sources"; "statutory income (gross income from all sources less all
allowable deductions and exemptions)". Table: "2025 and onwards", "250,040";
the year-by-year table separately states 250,040 for 2025 and for 2026.
URL https://www.jamaicatax.gov.jm/documents/10194/20399532/2-Income+Tax+and+Pensioners+%28Amended+Nov+2026%29+Final.pdf/44824810-9994-5da4-8687-5c4d32833a19
SHA256 0e5c11d015dbcfc099d4c77f1b7f308b8119bb66039ded37a9ebdf53bf8fdff3.
The year's existing exemption and tax schedule are used. The exemption reduces
income before applying either band; it is not extra zero-rate threshold.

Primary text: Act 3 of 2025, section 3(b), substituting s.12(1)(ab)(iii):
"the income of an individual who has attained the age of sixty-five years or
attains that age at any time during"; (D) "any year of assessment after 2024,
$250,040.00 of his income". In force for both 2025 and 2026; Act assented to
12 March 2025, published 13 March 2025. The exemption belongs to the individual;
another adult's pension does not remove it.
URL https://lipj.gov.jm/cms/uploads/No_3_The_Income_Tax_Amendment_Act_2025_bdbb20a1f2.pdf
SHA256 5ae6e4262c0b01b4fd95efe50841a8ee7c76a696f6a06c52e854a6fe5de8e80c.

Scope: ordinary resident wage/self-employment adults with no pension of their
own, and no aggregate investment income. Other adults may have pensions; their
existing assessment is retained. Pension-fund qualification and nonresident
pension exemptions need separate facts. The dated global models apply the
individual correction in both years. The legacy interface retains its previous
whole-household pension condition and year-selection behavior. Existing contribution and pension-contribution calculations
are retained; this does not verify their unresolved conditions. At most the
person's positive income is exempted. No new confirmation input is introduced.
-/

namespace JmGlobal.AgeExemption
open TaxKernel TaxKernel.Global Lean

def eligible (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) &&
  c.interest == 0 && c.dividends == 0 && c.rentalIncome == 0 && c.capitalGains == 0 &&
  c.adults.any (fun a => a.age >= 65 && a.pension == 0) &&
  (TaxKernel.K.«adults».arr c.raw).all (fun a => match a.getObjVal? TaxKernel.K.«taxResident».name with
    | .ok (.bool false) => false
    | _ => true)

/-- Income-tax delta and exemption used, from the year's existing per-person SI. -/
def correction (c : HouseholdLine) : Int × Int :=
  (c.adults.zipIdx.map fun (a, i) =>
    if a.age < 65 || a.pension != 0 then (0, 0) else
    let pc := if i == 0 then c.pensionContributions else 0
    if c.year == 2026 then
      let p := JmTax26.person a pc
      let used := min (pos p.si) JmTax26.ageRelief
      (JmTax26.taxOf (p.si - used) JmTax26.threshold - p.tax, used)
    else
      let p := JmTax.person a pc
      let used := min (pos p.si) JmTax.ageRelief
      (JmTax.taxOf (p.si - used) JmTax.threshold - p.tax, used)
  ).foldl (fun acc p => (acc.1 + p.1, acc.2 + p.2)) (0, 0)

def jsonCorrect (j : Json) (change : Int × Int) : Json :=
  let j := j.setObjVal! TaxKernel.K.«incomeTax».name (toJson (TaxKernel.K.«incomeTax».int j + change.1))
  match j.getObjVal? TaxKernel.K.«detail».name with
  | .ok d => j.setObjVal! TaxKernel.K.«detail».name (d.setObjVal! TaxKernel.K.«taxableIncome».name (toJson (TaxKernel.K.«taxableIncome».int d - change.2)))
  | .error _ => j

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      if eligible c then jsonCorrect j (correction (NisDeduction.adjusted c)) else j }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

def legacyCompute (args : List String) (c : HouseholdLine) : Out :=
  if !eligible c || !(c.adults.all (fun a => a.pension == 0)) then
    NisDeduction.legacyCompute args c else
  let c' := NisDeduction.adjusted c
  let out := (if c.year == 2026 then JmTax26.country else JmTax.country).computeWith args c'
  let change := correction c'
  let si := TaxKernel.K.«taxableIncome».int (out.toJson.getObjValD TaxKernel.K.«detail».name)
  let newDetail := out.detail.map (fun (k, v) => if k == "taxableIncome" then
    (k, toJson (si - change.2)) else (k, v))
  { out with incomeTax := out.incomeTax + change.1, detail := newDetail }

def legacyCountry : Country :=
  { JmTax.country with compute := legacyCompute [], computeWith := legacyCompute }

def legacyMain (args : List String) : IO UInt32 := worldMain legacyCountry args

/- Exemption from age 65 (Income Tax (Amendment) Act 2025 s. 3(b): "attained the age of sixty-five years", held
exchange/law/JM/jm_income_amendment_2025.pdf). Age 65, wages 3,000,000, no pension, 2026: statutory income
2,910,000; exemption used min(2,910,000, 250,040) = 250,040; the 2026 PIT already gives the age relief, so the tax
delta is 0.25 x (2,659,960 - 1,876,614) = 195,836 (floor) minus 195,836 = 0. Age 64: not eligible, (0, 0). -/
-- provenance: statute (Income Tax (Amendment) Act 2025 s. 3(b); TAJ age relief 250,040)
#guard eligible { id := "o9", year := 2026, adults := [{ age := 65, wages := 3000000 }] } == true
#guard eligible { id := "o9", year := 2026, adults := [{ age := 64, wages := 3000000 }] } == false
#guard correction { id := "o9", year := 2026, adults := [{ age := 65, wages := 3000000 }] } == (0, 250040)
#guard correction { id := "o9", year := 2026, adults := [{ age := 64, wages := 3000000 }] } == (0, 0)

end JmGlobal.AgeExemption

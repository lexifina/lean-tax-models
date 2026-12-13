import JmGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Jamaica: deduction of the ordinary annual self-employed NIS charge, 2025/2026

Income Tax Act section 13: NIS paid is an allowable deduction. TAJ, Income Tax
and Statutory Contributions for Self-employed Individuals, updated November 2026,
pp.3, 5, 11-14: "Deductions ... as outlined at Section 13 of the Income Tax Act";
"NIS Paid (300,000.00)" is subtracted to obtain statutory income in both the
2025 and 2026 examples. The model already books the ordinary annual contribution
as a cash charge borne by the person; this layer deducts that same amount for PIT.
It does not introduce a second contribution or a new confirmation input.

URL https://www.jamaicatax.gov.jm/documents/10194/20399532/4-Income+Tax+and+Self+Employed+Individuals++%28+Updated+Nov.+2026+%29.pdf/c4f3878c-7a44-0a3b-d4a2-4a8cbef3f9ef
SHA256 92f852cfd24bb895c806c9b642d7240893659a2a22c77c539556ec433eba6b94.
The published table says "2022 onwards", "6%", "$5 Million", age "18 - 65yrs."
The rate/ceiling are read from the year's existing NIS family, not duplicated here.
Scope: each adult with pure self-employment, ages 18-65, including households
with another adult earning wages or with investment income. Section 13(1)(p)
and current S04 D4 (revised 2024/06/14, published May 2025): "NIS paid on income
from Self-employment"; D9 subtracts D4 from total income.
URL https://www.jamaicatax.gov.jm/documents/10194/18228/S04_Return_with_Schedules_June_2024_efillable_052025.pdf/9badfa01-8d06-3bd9-7461-e1ba6c0acb07
SHA256 27d3956d0935cb0be9abfafa4621807933da337cc927385e14023d6902f14114.
Wages and self-employment of the same adult, continued occupation beyond 65 and payment arrears need
their own contribution/payment facts. Pension deductibility is left to the year's
existing PIT, including its currently reported limitations. National rule, Jamaica.
-/

namespace JmGlobal.NisDeduction
open TaxKernel TaxKernel.Global Lean

def eligibleAdult (a : Adult) : Bool :=
  a.wages == 0 && a.selfEmployment > 0 && 18 <= a.age && a.age <= 65

def eligible (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && c.adults.any eligibleAdult

def nisFor (c : HouseholdLine) (i : Nat) : Int :=
  let levies := if c.year == 2026 then G2Wages7.levies26 else G2Wages7.levies25
  isum (((G2Wages7.charges levies (CanonGlobal.ofCanon c)).filter
    (fun ch => ch.isId JmGlobal.ChargeIds.NisSelfEmployed && ch.event == s!"adult {i + 1}")).map (·.due))

def deductionFor (c : HouseholdLine) (i : Nat) : Int :=
  if eligibleAdult (c.adults[i]!) then nisFor c i else 0

def adjusted (c : HouseholdLine) : HouseholdLine :=
  if !eligible c then c else
  let adults := c.adults.zipIdx.map fun (a, i) => { a with selfEmployment := a.selfEmployment - deductionFor c i }
  let raw := match c.raw with
    | .obj _ => c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr ((TaxKernel.K.«adults».arr c.raw).mapIdx
        fun i a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson ((c.adults[i]!).selfEmployment - deductionFor c i))))
    | _ => c.raw
  { c with adults := adults, raw := raw }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c => m.pit args (adjusted c) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

def legacyCompute (args : List String) (c : HouseholdLine) : Out :=
  if eligible c then
    (if c.year == 2026 then JmTax26.country else JmTax.country).computeWith args (adjusted c)
  else JmTax.country.computeWith args c

def legacyCountry : Country :=
  { JmTax.country with compute := legacyCompute [], computeWith := legacyCompute }

def legacyMain (args : List String) : IO UInt32 := worldMain legacyCountry args

/- TAJ, Income Tax and Statutory Contributions for Self-employed Individuals (updated Nov. 2026, URL and SHA-256 in the
header): NIS "6%", "$5 Million", age "18 - 65yrs."; its examples deduct "NIS Paid (300,000.00)" (= 6 % x 5,000,000).
Self-employment 6,543,210 in 2026: 6 % x min(6,543,210, 5,000,000) = 300,000. Ages 18 and 65 in, 17 and 66 out. -/
-- provenance: official-example (TAJ self-employed guide Nov 2026: table "18 - 65yrs.", "$5 Million"; "NIS Paid (300,000.00)")
#guard eligibleAdult { age := 18, selfEmployment := 1000000 } && eligibleAdult { age := 65, selfEmployment := 1000000 }
#guard !eligibleAdult { age := 17, selfEmployment := 1000000 } && !eligibleAdult { age := 66, selfEmployment := 1000000 }
#guard nisFor { id := "o9", year := 2026, adults := [{ age := 40, selfEmployment := 6543210 }] } 0 == 300000

end JmGlobal.NisDeduction

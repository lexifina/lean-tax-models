import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Florida state, F.S.196.031, 2025 and 2026 editions, read 2026-11-28.
Official DOR Additional Homestead Exemption Adjustment, Revised January 2026:
https://floridarevenue.com/property/Documents/cpi_homestead_exemption.pdf
SHA256 b55e7993ff02074e2ea846eb469abaa282a34fcba2472c5bf4358df77ce9549a.
Sources, original wording and conditions: cover/Y26D/FL_HOMESTEAD_INDEX_EVIDENCE.md.
Generated through cover/Y26D/tools/prepare_us_fl_homestead_route.py and its
source-backed generator_inputs/us_fl_homestead_route.json; no copy of another year.

flHomesteadApproved=true means the property appraiser has established the full,
unapportioned 196.031(1)(a)/(b) entitlement for this tax year, including the
ownership/residence/recording conditions, approved county roll, residential
portion, other-state restriction and any applicable cooperative/calamity rules
in (1)-(7). The flag is a supplied adjudicated fact, not a model entitlement test.
flAssessedValue is the actual final whole-dollar assessed value BEFORE these
homestead exemptions, AFTER all applicable assessment limitations/portability.
flNoOtherExemptions=true restricts this route to no other exemptions under (8).
Each line supplies an actual lawful integral millage and explicit school status;
special-benefit assessments are excluded. No assessment history is reconstructed.
Only exactly representable whole-dollar products are priced; fractional products
remain uncomputed because final settlement rounding has not been established.
-/
namespace UsGlobal.FloridaHomestead
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def boolean (j : Json) (key : String) : Option Bool :=
  ((j.getObjVal? key).toOption.bind fun v => v.getBool?.toOption)

def integer (j : Json) (key : String) : Option Int :=
  ((j.getObjVal? key).toOption.bind fun v => v.getInt?.toOption)

def requested (j : Json) : Bool := boolean j "flHomesteadApproved" == some true

def additionalMaximum (year : Nat) : Option Int :=
  -- DOR table, columns Year / CPI Change / Maximum Exemption Amount:
  -- "2025 2.9% $25,722"; "2026 2.7% $26,411". Percentages are rounded.
  if year == 2025 then some 25722 else if year == 2026 then some 26411 else none

def taxableBase (assessed maximum : Int) (school : Bool) : Int :=
  -- (1)(a): "up to the assessed valuation of $25,000".
  -- (1)(b): "on the assessed valuation greater than $50,000 for all levies
  -- other than school district levies". Each year uses its published maximum.
  max 0 (assessed - min 25000 assessed -
    (if school then 0 else min maximum (max 0 (assessed - 50000))))

def facts (year : Nat) (j : Json) : Option (Int × Int × Int) := do
  let maximum ← additionalMaximum year
  let assessed ← integer j "flAssessedValue"
  let millage ← integer j "millage"
  let school ← boolean j "schoolDistrictLevy"
  let .obj fields := j | none
  let allowed := ["id", "kind", "value", "propertyState", "homestead",
    "flHomesteadApproved", "flAssessedValue", "flNoOtherExemptions",
    "schoolDistrictLevy", "specialBenefitAssessment", "millage"]
  if !requested j || boolean j "homestead" != some true ||
      boolean j "flNoOtherExemptions" != some true ||
      boolean j "specialBenefitAssessment" != some false ||
      TaxKernel.K.«propertyState».str j != "FL" ||
      !(["home", "realEstate"].contains (TaxKernel.K.«kind».str j)) ||
      !fields.toArray.all (fun kv => allowed.contains kv.1) ||
      assessed < 0 || millage <= 0 then none
  else some (assessed, taxableBase assessed maximum school, millage)

def priced (year : Nat) (j : Json) : Option (Int × Int × Int) := do
  let (assessed, base, millage) ← facts year j
  let numerator := base * millage
  if numerator % 1000 != 0 then none
  else some (assessed, base, numerator / 1000)

def chargeFor (year : Nat) (j : Json) (event : String) : Option Charge := do
  let (assessed, base, due) ← priced year j
  some (charge .propertyRecurrent "Ad valorem tax (Florida, approved homestead)"
    assessed (fun _ => base) (fun _ => due) (event := event) (level := .local)
    (statute := s!"F.S.196.031(1)-(8), {year}; DOR Additional Homestead Exemption Adjustment, Revised January2026: 2025 maximum25722,2026 maximum26411; full appraiser-approved entitlement, actual final assessed value, no other exemptions, separately classified ordinary levy and actual integral millage supplied. Exact whole-dollar product only; no assessment or eligibility inference."))

def note (year : Nat) (j : Json) (event : String) : Option String :=
  if (priced year j).isSome then none
  else match facts year j with
    | some (_, base, millage) =>
      some s!"4100 grade C {event}: Florida approved homestead taxable base {base} USD; supplied millage gives {base * millage}/1000 USD before settlement. Fractional-dollar liability is uncomputed; final statutory settlement rounding is not modelled. Missing charge is not zero liability."
    | none =>
      some s!"4100 grade C {event}: Florida approved homestead route requires year2025/2026, full current appraiser-approved entitlement, explicit final whole-dollar flAssessedValue, flNoOtherExemptions=true, homestead=true, boolean schoolDistrictLevy, specialBenefitAssessment=false and positive integral lawful millage on a home/realEstate FL line, with no other asset facts. F.S.196.031(1)-(8); unsupported conditions leave the amount uncomputed, not zero."

end UsGlobal.FloridaHomestead

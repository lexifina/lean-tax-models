import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Missouri state motor fuel tax, consumer quantities, 2025 and 2026
Official statute responses fetched 2026-11-26.

RSMo 142.803, effective 2021-08-28, current text with that latest effective date:
https://revisor.mo.gov/main/OneSection.aspx?section=142.803
SHA256 7a9cfb06db5d8ec154ccb1146eddfe00eb0e19bbd651652da6ec3e8aaf79721e.
Subsection 1(1): "Motor fuel, seventeen cents per gallon" = 170 mills.
Subsection 3: "from July 1, 2024, to June 30, 2025, ten cents per gallon"
= 100 additional mills, hence 270 mills for January-June 2025;
"on and after July 1, 2025, twelve and a half cents per gallon" = 125
additional mills, hence 295 mills for July-December 2025 and all 2026.
Subsection 1(4)-(6), CNG/LNG/propane: "seventeen cents ... thereafter"
following December 31, 2024 = 170 mills in both years, per gasoline gallon
equivalent (CNG), diesel gallon equivalent (LNG), or gallon (propane).
Subsection 1(3): "Aviation fuel used in propelling aircraft with reciprocating
engines, nine cents per gallon" = 90 mills, both years.
Subsection 2: "All taxes, surcharges and fees are imposed upon the ultimate
consumer, but are to be precollected as described in this chapter".

RSMo 142.800(3),(37), effective 2017-08-28:
https://revisor.mo.gov/main/OneSection.aspx?section=142.800
SHA256 0a1c08d7e5ce69c0c1938e7224e183052af0ee994ab5fa295cb94a6c10b1bc66.
"Motor fuel", "gasoline, diesel fuel, kerosene and blended fuel";
"Aviation fuel", "specifically compounded for use in reciprocating aircraft engines".

RSMo 142.822(1),(2),(6), effective 2021-08-28:
https://revisor.mo.gov/main/OneSection.aspx?section=142.822
SHA256 754d5d791e6f32f20c45fceb1f41977b39b9738b10048b2f37597b0554e68e0a.
"an exemption and refund may be claimed ... provided that the taxpayer applies";
refund applications/eligibility are outside this gross unpaid-tax calculation.

Conditions: Missouri region, supported year, supplied tax-period month and fuel
category are modelled. Taxable Missouri use, tax not precollected, absence of
exemptions/refunds, and exclusive motor-fuel use are input flags. Alternative
fuel also requires an input flag excluding annual decal treatment. Aviation
requires a reciprocating-aircraft flag. Gallons or statutory equivalents are
supplied measured quantities; conversion, metering, exemption eligibility,
refund procedures, penalties and interest are not modelled. Integer dollars
use the existing API's final truncation; no claim of cent-exact bill rounding.
No authority calculator figures determine this statute-based family.
-/
namespace UsGlobal.MoFuel
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def rate (g : CanonGlobal) (j : Json) : Option Int :=
  let month := TaxKernel.K.«usMoTaxPeriodMonth».nat j
  if !(g.year == 2025 || g.year == 2026) || month < 1 || month > 12 ||
      TaxKernel.K.«region».str j != "MO" ||
      !(TaxKernel.K.«usMoTaxUnpaid».bool j) ||
      !(TaxKernel.K.«usMoTaxableUseEstablished».bool j) ||
      !(TaxKernel.K.«usMoNoExemptionOrRefund».bool j) ||
      !(TaxKernel.K.«usMoDedicatedMotorFuelUse».bool j) ||
      TaxKernel.K.«usMoTaxableGallonsEquivalent».int j < 0 then none
  else
    match TaxKernel.K.«usMoFuelCategory».str j with
    | "gasoline" | "diesel" | "kerosene" | "blended" =>
      some (if g.year == 2025 && month <= 6 then 270 else 295)
    | "CNG" | "LNG" | "propane" =>
      if TaxKernel.K.«usMoNoAlternativeFuelDecal».bool j then some 170 else none
    | "aviationGasoline" =>
      if TaxKernel.K.«usMoReciprocatingAircraft».bool j then some 90 else none
    | _ => none

def fuel : Family :=
  { name := "5121 Missouri consumer motor fuel tax", covers := [.excise],
    run := fun _ g _ => (TaxKernel.K.«consumption».arr g.raw).toList.zipIdx.flatMap fun (j,i) =>
      match rate g j with
      | none => []
      | some mills => [charge .excise "Missouri state motor fuel excise"
          (TaxKernel.K.«usMoTaxableGallonsEquivalent».int j) id
          (fun qty => divR .down (qty * mills) 1000)
          (event := s!"consumption {i+1}") (level := .state)
          (statute := "RSMo 142.800(3),(37), 142.803(1)-(3), 142.822; effective 2017/2021 texts read on official Missouri Revisor; gross unpaid consumer fuel tax, supplied taxable gallons/equivalents and conditions; refunds/penalties/interest excluded")] }

def families : List Family := [fuel]

end UsGlobal.MoFuel

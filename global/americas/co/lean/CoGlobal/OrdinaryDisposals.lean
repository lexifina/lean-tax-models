import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Resident ordinary fixed-asset disposal income, 2025 and 2026

ET300: "No se considera ganancia ocasional sino renta líquida ... activo fijo ...
poseídos por menos de 2 años". ET335(3): "todos los que no se clasifiquen
expresamente en ninguna otra cédula", except dividends and occasional gains.
ET27(2),28(2): real-estate realization at "la fecha de la escritura pública".
Official original Spanish, URLs, versions, hashes and full conditions are in
owners/CO/FIXES.md candidate12/12B and SOURCES.json. Both rule years use their
independently sourced UVT and ET241 annual assessment through the current PIT.

The disposal confirmation asserts one resident individual, one owned fixed
asset, actual holding below the two-year anniversary, realization in the rule
year and a complete final taxable ordinary gain after fiscal valuation/costs
and adjustments, without special exemption or loss, already counted nowhere
else in canonical income. A historical acquisition cost is insufficient.
Inventories, companies, multiple owners/disposals and special classifications
are outside this profile. Gain absence/null under complete confirmation means
zero; fractional, negative and nonnumeric gains cannot certify the assessment.

Only the annual PIT increment is booked. The internal general-income adapter
does not turn the gain into legal interest or labour and grants no labour
exemption to it. Asset-income contributions, fiscal-gain calculation and
declaration/payment rounding require separate facts. Earlier contributions,
benefits, household PIT output and other taxes are preserved.
-/
namespace CoGlobal.OrdinaryDisposals
open TaxKernel TaxKernel.Global Lean

def record (g : CanonGlobal) : Json := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (TaxKernel.K.«disposals».arr g.raw).any (fun j => TaxKernel.K.«coOrdinaryDisposalScopeConfirmed».bool j)

def amount (j : Json) : Option Int :=
  match j.getObjVal? TaxKernel.K.«coOrdinaryDisposalTaxableGain».name with
  | .error _ => some 0
  | .ok Json.null => some 0
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def qualified (m : GlobalModel) (g : CanonGlobal) : Bool :=
  selected g && TaxKernel.K.«coOrdinaryDisposalScopeConfirmed».bool (record g) &&
    g.entity == .household && g.household.adults.length == 1 &&
    (m.route g).adults.length == 1 && g.incomes.isEmpty &&
    ((g.household.raw.getObjVal? TaxKernel.K.«year».name).toOption.isNone || g.household.year == g.year) &&
    (TaxKernel.K.«disposals».arr g.raw).size == 1 &&
    match g.disposals with
    | [d] => [.home, .realEstate, .unlistedShares].contains d.kind &&
      !d.listed && d.heldMonths < 24 && d.person == 0 && (amount (record g)).isSome
    | _ => false

def family (m : GlobalModel) : Family :=
  { name := "1100 ordinary fixed-asset disposal income", covers := [.pit],
    run := fun args g _ =>
      if !qualified m g then [] else
      let gain := (amount (record g)).getD 0
      if gain == 0 then [] else
      let c := { m.route g with year := g.year }
      let delta := stackedTax (fun h => jsonIncomeTax (m.pit args h)) c { interest := gain }
      [flatCharge .pit "Renta ordinaria por enajenacion de activo fijo" delta
        (base := gain) (event := "annual disposal income")
        (statute := "ET300: owned fixed asset held under two actual years; ET335(3) nonlabour general income; ET27(2)/28(2) statutory annual realization; ET241 current-year resident PIT; complete declared fiscal gain and scope, one resident/one disposal. Official sources/conditions owners/CO/FIXES.md candidate12/12B")] }

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !selected g then [] else
  if !qualified m g then
    ["1100 uncomputed: confirmed ordinary disposal requires one resident adult, one home/real-estate/unlisted fixed asset, first-person ownership, actual holding below two years, consistent annual/household year, no additional income records, and a nonnegative integer final taxable fiscal gain; no historical-cost or other-scope inference."]
  else
    ["Ordinary disposal PIT: declared resident, fixed-asset ownership/holding, current-year statutory realization and complete final fiscal gain; one taxpayer and one disposal. Fiscal valuation, gain adjustments, asset-income contributions and declaration/payment rounding are not inferred. Existing signed annual PIT increment preserves the printed ET241 endpoint behavior before declaration approximations."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == "2025" || m.year == "2026") then m else
  { m with families := m.families ++ [family m], unsupported := fun args g =>
      let old := m.unsupported args g
      let retained := if qualified m g then old.filter (fun s =>
        s != "disposals other than listed shares held over 12 months (real estate, unlisted shares, short holdings): gains rules not modelled" &&
        s != "gains on assets held under two years (ordinary income, cédula general) not modelled") else old
      retained ++ notes m g }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.OrdinaryDisposals

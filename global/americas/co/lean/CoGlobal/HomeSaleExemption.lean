import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.FamilyIds

/-! # Home-sale occasional-gain relief, 2025 and 2026

ET311-1: "primeras cinco mil (5.000) UVT", "la totalidad de los dineros
recibidos". Current Decree1625/2016 art1.2.3.1, amended Decree1920/2023art1:
"uno o varios" qualifying destinations; AFC account titular "única y
exclusivamente el vendedor"; direct sold-home mortgage payment provable.
ET300: actual fixed-asset possession two years or more and final fiscal cost.
ET314: "quince por ciento (15%)". UVT2025/2026 original Res193/2024 and238/2025
art1 give49799/52374. National Colombia. Official URLs, dates, hashes, Spanish
and every condition: owners/CO/FIXES.md candidate15 and SOURCES.json.

disposals[].coHomeSaleScopeConfirmed declares ONE ordinary resident natural
taxpayer and ONE actually owned habitational fixed asset, statutory realization
in the selected year, actual possession at least two years, and
coHomeSaleTaxableFiscalGain as COMPLETE FINAL FISCAL GAIN after all adjustments,
with no inventory,
recapture, shared ownership, special exclusion or duplicated income. It also
affirms documentary qualification of the disjoint actual sale-proceeds amounts:
coHomeSaleQualifyingAfcDeposit in sole-seller AFC accounts for another home,
still deposited or withdrawn solely for the permitted modalities; and
coHomeSaleQualifyingMortgagePayment directly to sold-home-linked mortgages.
The flag certifies facts, not the resulting entitlement: both amounts must
sum to ALL proceeds. Missing/null allocation under confirmation means zero.

The previous unconditional mainHome relief is withdrawn when these facts are
unconfirmed or outside this narrow checked profile. In that case the ordinary
15% charge on the existing gain basis remains and relief is marked uncomputed;
this does not certify historical-cost inputs as fiscal costs. Later AFC
diversion/financial-institution withholding, multiple taxpayers/disposals,
valuation and declaration/payment rounding require separate facts. Existing
GO families supply independently dated UVT. Historical cost is not used to
infer a confirmed fiscal gain; the internal family-only adapter uses the final
declared gain and does not change canonical inputs. Other families are preserved.
-/
namespace CoGlobal.HomeSaleExemption
open TaxKernel TaxKernel.Global Lean

def record (g : CanonGlobal) : Json := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Json.null

def integerField (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def allocation (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .error _ => some 0
  | .ok Json.null => some 0
  | _ => integerField j key

def afc (g : CanonGlobal) : Option Int := allocation (record g) "coHomeSaleQualifyingAfcDeposit"
def mortgage (g : CanonGlobal) : Option Int := allocation (record g) "coHomeSaleQualifyingMortgagePayment"
def fiscalGain (g : CanonGlobal) : Option Int := integerField (record g) "coHomeSaleTaxableFiscalGain"

def affected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
    g.disposals.any (fun d => d.kind == .home && d.mainHome && d.heldMonths >= 24)

def scopeValid (m : GlobalModel) (g : CanonGlobal) : Bool :=
  affected g && TaxKernel.K.«coHomeSaleScopeConfirmed».bool (record g) &&
    g.entity == .household && g.household.adults.length == 1 &&
    (m.route g).adults.length == 1 &&
    ((g.household.raw.getObjVal? TaxKernel.K.«year».name).toOption.isNone || g.household.year == g.year) &&
    (TaxKernel.K.«disposals».arr g.raw).size == 1 &&
    match g.disposals with
    | [d] => d.kind == .home && d.mainHome && !d.listed && d.person == 0 &&
      d.proceeds > 0 && d.heldMonths >= 24 &&
      integerField (record g) "proceeds" == some d.proceeds &&
      integerField (record g) "heldMonths" == some (Int.ofNat d.heldMonths) &&
      (allocation (record g) "person") == some 0 &&
      (fiscalGain g).isSome && (fiscalGain g).getD 0 <= d.proceeds &&
      (afc g).isSome && (mortgage g).isSome &&
      (afc g).getD 0 + (mortgage g).getD 0 <= d.proceeds
    | _ => false

def eligible (m : GlobalModel) (g : CanonGlobal) : Bool :=
  let proceeds := ((g.disposals.head?).map (fun d => d.proceeds)).getD 0
  scopeValid m g && (afc g).getD 0 + (mortgage g).getD 0 == proceeds

def normalized (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  { g with disposals := g.disposals.map (fun d =>
      if d.kind == .home && d.mainHome && d.heldMonths >= 24
      then
        let newCost := if scopeValid m g then d.proceeds - (fiscalGain g).getD 0 else d.cost
        let newCosts := if scopeValid m g then 0 else d.costs
        { d with mainHome := eligible m g, cost := newCost, costs := newCosts }
      else d) }

def homeEvent (g : CanonGlobal) (event : String) : Bool :=
  g.disposals.zipIdx.any (fun (d, i) =>
    d.kind == .home && d.mainHome && d.heldMonths >= 24 && event == s!"disposal {i + 1}")

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !affected g then [] else if !scopeValid m g then
    ["1100 home-sale exemption uncomputed: complete actual taxpayer/property/fiscal-cost/holding/realization/AFC-and-mortgage facts are absent or outside the single-resident/single-home profile. No unconditional mainHome relief. Ordinary 15% charge on the prior gain basis retained; fiscal gain and later AFC diversion withholding are not inferred."]
  else if !eligible m g then
    ["Home-sale exemption not applied: verified qualifying AFC deposits plus direct sold-home mortgage payments do not cover ALL sale proceeds, as ET311-1 and Decree1625/2016 art1.2.3.1 require. Ordinary 15% tax remains on the confirmed fiscal gain."]
  else
    ["Home-sale exemption: confirmed ordinary resident, one owned habitational fixed asset, actual two-year possession and current-year realization; complete final fiscal gain declared independently of historical acquisition cost. ALL proceeds go to disjoint qualifying sole-seller AFC deposits and/or evidenced direct sold-home mortgage payments. Existing year-specific 5000UVT cap and 15% remaining GO tax apply. Later AFC diversion/withholding and declaration/payment precision require separate facts."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  let families := m.families.map (fun f =>
    if f.id == some CoGlobal.FamilyIds.fam1100GananciasOcasionales then
      { f with run := fun args g prior =>
          let charges := f.run args (if affected g then normalized m g else g) prior
          if !affected g then charges else charges.map (fun c =>
            if homeEvent g c.event then { c with statute := c.statute ++
              "; ET311-1/current Decree1625/2016 art1.2.3.1/Decree1920/2023art1: all sale proceeds in qualified sole-seller AFC deposits and/or direct sold-home mortgage payments required; exemption only under complete actual scope/fiscal-gain facts. owners/CO/FIXES.md candidate15" }
            else c) }
    else f)
  { m with families, unsupported := fun args g =>
      let old := m.unsupported args g
      let retained := if scopeValid m g then old.filter (fun s =>
        s != "ganancia ocasional on the historical cost (fiscal-cost adjustments of ET arts. 70, 73 not applied); losses not offset" &&
        s != "disposals other than listed shares held over 12 months (real estate, unlisted shares, short holdings): gains rules not modelled") else old
      retained ++ notes m g }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.HomeSaleExemption

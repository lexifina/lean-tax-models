import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import CoGlobal.FamilyIds
import CoGlobal.ChargeIds

/-! # Declared surviving-spouse cash succession, 2025 and 2026

ET302: "herencias, legados ... lo percibido como porción conyugal".
ET303(1): "sumas dinerarias ... valor nominal". ET307(3), Law2277/2022art30:
"primeras tres mil doscientas cincuenta (3.250) UVT ... porción conyugal o de
herencia o legado ... cónyuge supérstite". ET307(4) expressly excludes that
spouse from its inheritance20% branch. ET314: "quince por ciento (15%)".
Res193/2024art1:2025UVT49799; Res238/2025art1:2026UVT52374, separately read.
Original Spanish, official URLs/dates/hashes and all conditions are recorded
in owners/CO/FIXES.md candidate16 and work/spousal_cash_source_review.json.
National Colombia, no subnational rule.

transfers[].coSpousalCashSuccessionScopeConfirmed affirms ONE ordinary resident
natural surviving spouse, one finalized current-year succession assignment
(inheritance, legacy or spousal portion), owned cash denominated in COP and
the COMPLETE value of all this spouse's assignments to which the same personal
cap applies. No other estate/assignment, foreign valuation, property, trust,
usufruct, loss, disaster/special exemption or shared beneficiary is included.
Canonical value is actual nominal cash, not an inferred estate valuation.
assetKind="cash" is a declared actual cash class; no kernel enum is extended.
Missing/false is neutral. Invalid confirmation retains the previous upper
charge with an uncomputed note. Only the selected existing4300charge changes;
ordinary15% remains ON above the single3250UVTcap. Gift/property/non-spouse
exemptions and declaration/payment precision require separate facts.
-/
namespace CoGlobal.SpousalCashInheritance
open TaxKernel TaxKernel.Global Lean

def record (g : CanonGlobal) : Json := ((TaxKernel.K.«transfers».arr g.raw)[0]?).getD Json.null

def nonnegativeInteger (j : Json) (key : String) : Option Int :=
  match j.getObjVal? key with
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def selected (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (TaxKernel.K.«transfers».arr g.raw).any (fun j => TaxKernel.K.«coSpousalCashSuccessionScopeConfirmed».bool j)

def zeroField (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok Json.null => true
  | _ => nonnegativeInteger j key == some 0

def assessedValid (j : Json) (value : Int) : Bool :=
  match j.getObjVal? TaxKernel.K.«assessed».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    n.mantissa % denominator == 0 &&
      (n.mantissa / denominator == -1 || n.mantissa / denominator == value)
  | _ => false

def priorEmpty (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«prior».name with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def qualified (m : GlobalModel) (g : CanonGlobal) : Bool :=
  selected g && TaxKernel.K.«coSpousalCashSuccessionScopeConfirmed».bool (record g) &&
    g.entity == .household && g.household.adults.length == 1 &&
    (m.route g).adults.length == 1 &&
    ((g.household.raw.getObjVal? TaxKernel.K.«year».name).toOption.isNone || g.household.year == g.year) &&
    (TaxKernel.K.«transfers».arr g.raw).size == 1 &&
    TaxKernel.K.«kind».str (record g) == "inheritance" &&
    TaxKernel.K.«relation».str (record g) == "spouse" &&
    TaxKernel.K.«assetKind».str (record g) == "cash" &&
    match g.transfers with
    | [t] => t.kind == .inheritance && t.relation == .spouse && t.person == 0 &&
      t.homeValue == 0 && t.businessValue == 0 && t.prior.isEmpty &&
      nonnegativeInteger (record g) "value" == some t.value &&
      t.statutoryValue == t.value &&
      assessedValid (record g) t.value && priorEmpty (record g) &&
      ["person", "homeValue", "businessValue", "realPropertyValue"].all (zeroField (record g))
    | _ => false

def uvt (year : Nat) : Int := if year == 2026 then 52374 else 49799

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !selected g then [] else if !qualified m g then
    ["4300 spousal cash succession uncomputed: confirmation requires one resident surviving spouse, one finalized actual current-year assignment of COP cash, complete personal-cap assignment value, consistent year and no noncash/property/other-beneficiary/special-scope facts. Prior upper charge retained; statutory qualification is not inferred."]
  else
    ["Spousal cash succession: confirmed complete assignment to one resident surviving spouse. ET303(1) actual nominal COP cash; ET307(3) one3250current-yearUVTcap, ET314 ordinary15% above it. No ET307(4) inheritance20% exemption for the surviving spouse. Other estate/property/recipient qualifications and declaration/payment precision not inferred."]

def wrap (m : GlobalModel) : GlobalModel :=
  if !(m.year == 2025 || m.year == 2026) then m else
  let families := m.families.map (fun f =>
    if (f.id == some CoGlobal.FamilyIds.fam4300GananciaOcasionalHerenciasLegados) then
      { f with run := fun args g prior =>
          let old := f.run args g prior
          if !qualified m g then old else old.map (fun c =>
            if !(c.isId CoGlobal.ChargeIds.InheritanceTransfer && c.transfer == some 0) then c else  -- L057 (reviewer D18): typed id and transfer index, not the event text
            let taxable := pos (c.base - 3250 * uvt g.year)
            let amount := divR .down (1500 * taxable) BP
            let statute := "ET302/303(1)/307(3)/314; Law2277/2022arts30/33: confirmed complete nominal-COP-cash assignment to one resident surviving spouse,3250UVTpersonalcap,15% remaining gain. ET307(4) excludes surviving spouse from its inheritance20% branch. Res193/2024art1 UVT2025=49799; Res238/2025art1 UVT2026=52374. Official sources/conditions owners/CO/FIXES.md candidate16"
            { c with relieved := taxable, gross := amount, credit := 0, due := amount, statute }) }
    else f)
  { m with families, unsupported := fun args g =>
      let old := m.unsupported args g
      let retained := if qualified m g then old.filter (fun s =>
        !s.startsWith "4300 ET art.307(4): ordinary gifts use20% exemption") else old
      retained ++ notes m g }

def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end CoGlobal.SpousalCashInheritance

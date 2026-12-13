import MmGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import MmGlobal.FamilyIds

/-! Qualified 2026 Myanmar commercial-tax cases. Official Acts, original quotations,
     annual figures and conditions: global/owners/MM/COMMERCIAL_2026_REVIEW.md. -/

namespace MmGlobal.Qualified2026
open TaxKernel TaxKernel.Global MmGlobal.Consumption

def validDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let m := ms.toNat?.getD 0
    let d := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2026" && ms.length == 2 && ds.length == 2 && m >= 1 && m <= 12
      && d >= 1 && d <= (days[m-1]?).getD 0
  | _ => false

def rate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "mmOrdinaryDomestic" => some 500
  | .communication, "mmInternetService" => some 1500
  | .health, "mmHealthcareExceptFitness" => some 0
  | .health, "mmBodyFitness" => some 500
  | .education, "mmEducationService" => some 0
  | .insurance, "mmLifeInsurance" => some 0
  | .transport, "mmPublicPassengerTransport" => some 0
  | .transport, "mmAirPassengerTransport" => some 0
  | _, _ => none

def basketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let r ← rate s.good (TaxKernel.K.«sub».str line)
    if !validDate (mmLineDate line g) || s.amount < 0 || TaxKernel.K.«imported».bool line false
        || !TaxKernel.K.«ctSupplierLiable».bool line false then none
    else some (divR .down (s.amount * r) (10000 + r))

def basketReady (g : CanonGlobal) : Bool :=
  g.year == 2026 && validDate (TaxKernel.K.«date».str g.raw) && (basketAmounts g).all (·.isSome)

def businessActive (g : CanonGlobal) : Bool :=
  let regime := TaxKernel.K.«ctRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
  regime == "mmDomestic2026" || regime == "mmDomestic2025"

def businessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let r ← rate s.good (TaxKernel.K.«sub».str line)
    let exempt ← if r == 0 then some true else mmExemptStatus g
    if s.exported || s.net < 0 || TaxKernel.K.«imported».bool line false
        || !validDate (mmLineDate line g) then none
    else some (divR .down (s.net * (if exempt then 0 else r)) 10000)

def businessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2026 && TaxKernel.K.«ctRegime».str co == "mmDomestic2026"
    && validDate (TaxKernel.K.«date».str g.raw)
    && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
    && g.company.sales.length == 1
    && (businessAmounts g).all (·.isSome)

def statute : String :=
  "Union Taxation Law 2025 ss.14(b),(c),(f)(ii),15(b), to 31 March 2026; Union Taxation Law 2026 ss.14(b),(c),(f)(ii),15(b), from 1 April 2026; qualified domestic supply"

def addedService (line : Lean.Json) : Bool :=
  ["mmHealthcareExceptFitness", "mmBodyFitness", "mmEducationService", "mmLifeInsurance",
   "mmPublicPassengerTransport", "mmAirPassengerTransport"].contains (TaxKernel.K.«sub».str line)

def chargeStatute (g : CanonGlobal) : String :=
  if (TaxKernel.K.«consumption».arr g.raw).any addedService ||
      (TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)).any addedService then
    statute ++ "; Union Taxation Laws 2025 and 2026 ss.14(d)(9),(10),(12),(14),(18),14(e)"
  else statute

def qualifiedCharges (g : CanonGlobal) : List Charge :=
  (if mmBasketActive g && basketReady g && !g.consumption.isEmpty then
    [charge .salesTax vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((basketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := chargeStatute g)] else []) ++
  (if g.entity == .company && businessActive g && businessReady g && !g.company.sales.isEmpty then
    [charge .salesTax vat.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((businessAmounts g).map (·.getD 0)))
      (eventTag := some .supplies) (bearer := .consumer) (statute := chargeStatute g)] else [])

def wrapFamily (f : Family) : Family :=
  if f.id != some MmGlobal.FamilyIds.fam5112CommercialTax5121SpecificGoodsTax then f else
    { f with run := fun args g prev =>
      if !mmBasketActive g && !businessActive g then f.run args g prev else
      (f.run args g prev).filter (fun c => c.oecd != .salesTax ||
        (c.isEvent .basket && !mmBasketActive g) ||
        (c.isEvent .supplies && !businessActive g)) ++ qualifiedCharges g }

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let active := mmBasketActive g || businessActive g
  let old := MmGlobal.Y2026.model.unsupported args g
  let keep := if !active then old else old.filter (fun n =>
    !n.startsWith "5112 grade C:" && !(mmBasketActive g && basketReady g &&
      (n.startsWith "internet service is taxed" || n.startsWith "only life insurance is not taxed" ||
       n.startsWith "public transportation is not taxed")))
  keep ++ (if mmBasketActive g && !basketReady g then
    ["commercial tax: qualified 2026 basket category, date, supplier liability or import facts not modelled"] else []) ++
    (if businessActive g && !g.company.sales.isEmpty && !businessReady g then
    ["commercial tax: qualified 2026 business category, date, threshold status, exports or input credits not modelled"] else [])

def model : GlobalModel :=
  { MmGlobal.Y2026.model with
    families := MmGlobal.Y2026.model.families.map wrapFamily,
    unsupported := unsupported }

def dated : DatedModel := { base := MmGlobal.model, years := [model] }

end MmGlobal.Qualified2026

import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Factual supply classification and per-sale consumption-tax adjustments

Each `company.sales[]` record may state a neutral `supplyCategory`.  Icelandic
categories route through the classifications in VAT Act ss. 2, 4, 6, 10 and
14.  A qualifying used registered vehicle resale may state `acquisitionCost`;
its statutory base is 80.65% of the positive dealer margin under s. 10.

The record may also state `consumptionTaxTreatment` as `standard`,
`lower1`, `lower2`, `zero`, or `exempt`.  It may independently state a
non-negative `consumptionTaxBase`, the amount on which this sale's consumption
tax is computed (for example a statutory margin).  These are determinations
under the applicable statute, not product aliases.  Absent treatment and absent
base preserve the parsed sale exactly.  Only a family covering VAT or a general
sales tax sees the adjusted record.

Shared R8 concept layer. Country provisions and official URLs are recorded in
`loopholes/blockers/R8/FIXES.md` and `CONCEPT_KEYS.md`.
-/

namespace IsGlobal.SupplyTaxConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def saleJs (g : CanonGlobal) : List Json := (TaxKernel.K.«sales».arr (companyJ g)).toList
def consumptionJs (g : CanonGlobal) : List Json := (TaxKernel.K.«consumption».arr g.raw).toList

def factualSupply (s : Supply) (j : Json) : Supply :=
  match TaxKernel.K.«supplyCategory».str j with
  | "accommodation" => { s with good := .hotels, exported := false }
  | "publicPassengerTransport" => { s with good := .financial, exported := false }
  | "passengerTransport" => { s with good := .transport, exported := false }
  | "publication" => { s with good := .books, exported := false }
  | "food" => { s with good := .food, exported := false }
  | "alcohol" => { s with good := .spirits, exported := false }
  | "schoolCanteen" => { s with net := 0, exported := false }
  | "catering" => { s with good := .food, exported := false }
  | "commercialLeaseOpted" => { s with good := .other, exported := false }
  | "commercialLease" | "residentialLease" => { s with good := .rent, exported := false }
  | "financialService" | "securityTransfer" => { s with good := .financial, exported := false }
  | "exportedService" | "exportedGoods" => { s with exported := true }
  | "usedRegisteredVehicleResale" =>
      let cost := TaxKernel.K.«acquisitionCost».int j (-1)
      if cost >= 0 then { s with good := .other, net := divR .down (pos (s.net - cost) * 8065) 10000, exported := false }
      else { s with good := .other, exported := false }
  | "vehicle" | "domesticPropertyService" => { s with good := .other, exported := false }
  | _ => s

def classedSupply (s : Supply) (j : Json) : Supply :=
  let s := factualSupply s j
  let taxable := TaxKernel.K.«consumptionTaxBase».int j (-1)
  let s := if taxable >= 0 then { s with net := taxable } else s
  match TaxKernel.K.«consumptionTaxTreatment».str j with
  | "standard" => { s with good := .other, exported := false }
  | "lower1" => { s with good := .food, exported := false }
  | "lower2" => { s with good := .food, exported := false }
  | "zero" => { s with exported := true }
  | "exempt" => { s with good := .financial, exported := false }
  | "outside" => { s with net := 0, exported := false }
  | _ => s

def classedSpend (s : Spend) (j : Json) : Spend :=
  let s := match TaxKernel.K.«supplyCategory».str j with
    | "accommodation" => { s with good := .hotels }
    | "publicPassengerTransport" => { s with amount := 0 }
    | "passengerTransport" => { s with good := .transport }
    | "publication" => { s with good := .books }
    | "food" | "catering" => { s with good := .food }
    | "alcohol" => { s with good := .spirits }
    | "schoolCanteen" => { s with amount := 0 }
    | "commercialLeaseOpted" => { s with good := .other }
    | "commercialLease" | "residentialLease" => { s with good := .rent }
    | "financialService" | "securityTransfer" => { s with amount := 0 }
    | _ => s
  let taxable := TaxKernel.K.«consumptionTaxBase».int j (-1)
  let s := if taxable >= 0 then { s with amount := taxable } else s
  match TaxKernel.K.«consumptionTaxTreatment».str j with
  | "standard" => { s with good := .other }
  | "lower1" => { s with good := .food }
  | "lower2" => { s with good := .food }
  | "zero" => { s with amount := 0 }
  | "exempt" => { s with amount := 0 }
  | "outside" => { s with amount := 0 }
  | _ => s

def align : List Supply -> List Json -> List Supply
  | s :: ss, j :: js => classedSupply s j :: align ss js
  | ss, _ => ss

def alignSpend : List Spend -> List Json -> List Spend
  | s :: ss, j :: js => classedSpend s j :: alignSpend ss js
  | ss, _ => ss

def lineActive (j : Json) : Bool :=
  TaxKernel.K.«supplyCategory».str j != "" || TaxKernel.K.«acquisitionCost».int j (-1) >= 0 ||
    TaxKernel.K.«consumptionTaxTreatment».str j != "" || TaxKernel.K.«consumptionTaxBase».int j (-1) >= 0

def active (g : CanonGlobal) : Bool :=
  (g.entity == .company && (saleJs g).any lineActive) || (consumptionJs g).any lineActive

def adjusted (g : CanonGlobal) : CanonGlobal :=
  { g with company := { g.company with sales := align g.company.sales (saleJs g) },
           consumption := alignSpend g.consumption (consumptionJs g) }

def isConsumptionTax (f : Family) : Bool :=
  f.covers.any fun k => k == .vat || k == .salesTax

/-- Q1 correction 2026-11-26 (code audit 3, qa3 finding "R8 consumption noninterference"): a consumption-tax
determination (`consumptionTaxTreatment`, `consumptionTaxBase`) is a determination under the VAT / general sales
tax statute only. An excise duty is charged on the product under its own statute, whatever VAT rate the supply
bears. A family that books other headings beside VAT therefore keeps every non-VAT charge as computed WITHOUT
the determination; only its VAT / sales-tax charges come from the adjusted record. The factual `supplyCategory` affects the VAT or sales-tax calculation only. -/
def factOnly (j : Json) : Json :=
  match j with
  | .obj _ => (j.setObjVal! TaxKernel.K.«consumptionTaxTreatment».name (Json.str "")).setObjVal! TaxKernel.K.«consumptionTaxBase».name (toJson (-1 : Int))
  | _ => j

def factual (g : CanonGlobal) : CanonGlobal :=
  { g with company := { g.company with sales := align g.company.sales ((saleJs g).map factOnly) },
           consumption := alignSpend g.consumption ((consumptionJs g).map factOnly) }

def isConsumptionCharge (c : Charge) : Bool := c.oecd == .vat || c.oecd == .salesTax

def mergeCharges : List Charge → List Charge → List Charge
  | [], vs => vs
  | c :: cs, vs =>
    if isConsumptionCharge c then
      match vs with
      | v :: rest => v :: mergeCharges cs rest
      | [] => mergeCharges cs []
    else c :: mergeCharges cs vs

def wrapFamily (f : Family) : Family :=
  if isConsumptionTax f then
    { f with run := fun args g previous =>
        if active g then
          let adj := f.run args (adjusted g) previous
          if f.covers.all (fun k => k == .vat || k == .salesTax) then adj
          else mergeCharges (f.run args g previous) (adj.filter isConsumptionCharge)
        else f.run args g previous }
  else f

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard active { id := "absent", entity := .company, household := { id := "absent" }, raw := json% {"company": {"sales": [{"good": "other", "net": 1}]}} } == false
#guard active { id := "present", entity := .company, household := { id := "present" }, raw := json% {"company": {"sales": [{"good": "other", "net": 1, "consumptionTaxTreatment": "exempt"}]}} } == true

end IsGlobal.SupplyTaxConcepts

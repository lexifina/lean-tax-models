import TaxKernel.Global2

/- Moscow 2025 ordinary apartment property tax, supplied complete facts.
Official FNS propertyFL/2025/Moscow rate table reproduces Law 51 of
19 November 2014 (edition 14 December 2022): whole-object cadastral bands
10/20/50/300 million RUB with rates 0.1/0.15/0.2/0.3 percent.
NK RF articles 403, 407 and 408, as described by the official FNS:
20 square metre apartment deduction; confirmed selected-object personal
exemption; 1.1 times prior comparable annual tax limitation. Only pre-2018
ordinary apartments, full-year/full-interest, outside the commercial list
and business use, with no other benefits, are covered by this branch.
Qualification and prior comparable tax are supplied, not inferred.
https://www.nalog.gov.ru/rn77/service/tax/d1387579/
https://www.nalog.gov.ru/rn77/taxation/taxes/nnifz/
Direct statute corroboration, later amendment chain and whole-RUB payment
rounding remain unread. Whole-unit floor is a presentation convention;
the amount calculation retains the area fraction until the final floor.
Other property classes, years and incomplete facts require separate rules.
-/
namespace RuGlobal.MoscowProperty
open Lean TaxKernel TaxKernel.Global

def enabled (g : CanonGlobal) : Bool :=
  let p := g.raw.getObjValD "property"
  let v := intField p "cadastralValue" (-1)
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    0 < v && v <= 300000000 && 0 < intField p "area" &&
    strField p "use" == "residential" && intField p "assessedValue" (-1) == v &&
    g.assets.all (fun a => a.kind == .home && a.region == "Moscow" && a.assessed == v) &&
    strField g.raw "ruMoscowPropertyCity" == "Moscow" &&
    strField g.raw "ruMoscowPropertyKind" == "apartment" &&
    boolField g.raw "ruMoscowPropertyCompleteFacts" &&
    boolField g.raw "ruMoscowPropertyNoOtherBenefits" &&
    boolField g.raw "ruMoscowPropertyWholeYearFullInterest" &&
    boolField g.raw "ruMoscowPropertyNotCommercialList" &&
    boolField g.raw "ruMoscowPropertyNoBusinessUse" &&
    boolField g.raw "ruMoscowPropertyFormedBefore2018Confirmed" &&
    boolField g.raw "ruMoscowPropertyExemptionSelectedObjectConfirmed" &&
    0 <= intField g.raw "ruMoscowPropertyPreviousComparableTax2024" (-1)

def rateBp (v : Int) : Int :=
  if v <= 10000000 then 10 else if v <= 20000000 then 15
  else if v <= 50000000 then 20 else 30

def amount (v area previous : Int) (exempt : Bool) : Int :=
  if exempt then 0 else
    min (divR .down (v * pos (area - 20) * rateBp v) (area * BP))
      (divR .down (previous * 11) 10)

def family : Family :=
  { name := "4100 Moscow stated ordinary apartment", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      let p := g.raw.getObjValD "property"
      let v := intField p "cadastralValue"
      let area := intField p "area"
      [charge .propertyRecurrent "Налог на имущество физических лиц (Москва, квартира)" v
        (fun b => divR .down (b * pos (area - 20)) area)
        (fun _ => amount v area (intField g.raw "ruMoscowPropertyPreviousComparableTax2024")
          (boolField g.raw "ruMoscowPropertyPersonalExemption407Confirmed"))
        (level := .local)
        (statute := "FNS2025Moscowlaw51/19.11.2014rate-table;NK403/407/408officialFNSdescription;20sqm/1.1priorcap/confirmedselected-objectexemption;directstatute/roundingunread")] }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let m := dm.base.withFamily family
      { dm with base := { m with unsupported := fun args h =>
          (m.unsupported args h).filter (fun s => !(s.startsWith "4100 Recurrent property tax:")) } }
    else dm
end RuGlobal.MoscowProperty

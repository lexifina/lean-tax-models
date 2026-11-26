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

/- Ordinary Moscow apartment assessments, 2025 and 2026.
Official city-held Law51 (edition26November2025), art1(1)/(4.1);
Law30/2016 art1(2)(3), Law44/2025 arts3/8; NK403(3),(8),407(5),408(8.1),52(6).
https://www.mos.ru/depr/documents/view/159292220/
https://www.mos.ru/depr/documents/view/159294220/
https://www.mos.ru/depr/documents/view/343687220/
Hashes, original quotations and condition register:
loopholes/cover/Y26D/sources/ru_moscow_assessed_law_read.json.
AssessmentConfirmed certifies the resolved EGRN value, stable characteristics,
existence/use and benefit status throughout the year, and an ordinary completed
apartment outside special destruction/local relief. Other benefits/deductions
and commercial use/listing are excluded by the existing explicit declarations.
PreviousComparableTax is the statutory same-object prior-year amount before
art408(4),(5),(6) adjustments, not a prior final payment after personal relief.
The existing uncertified 2025 branch is separate.
-/
def assessedRequested (g : CanonGlobal) : Bool :=
  g.entity == .household && strField g.raw "ruMoscowPropertyCity" == "Moscow" &&
    boolField g.raw "ruMoscowPropertyAssessmentConfirmed"

def previousKey (year : Nat) : String :=
  if year == 2026 then "ruMoscowPropertyPreviousComparableTax2025"
  else "ruMoscowPropertyPreviousComparableTax2024"

def assessedEnabled (g : CanonGlobal) : Bool :=
  let p := g.raw.getObjValD "property"
  let v := intField p "cadastralValue" (-1)
  let statedExemption := match g.raw.getObjValD "ruMoscowPropertyPersonalExemption407Confirmed" with
    | .bool _ => true
    | _ => false
  assessedRequested g && (g.year == 2025 || g.year == 2026) &&
    g.assets.length == 1 && g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    0 < v && 0 < intField p "area" &&
    strField p "use" == "residential" && intField p "assessedValue" (-1) == v &&
    g.assets.all (fun a => a.kind == .home && a.region == "Moscow" && a.assessed == v) &&
    strField g.raw "ruMoscowPropertyKind" == "apartment" &&
    boolField g.raw "ruMoscowPropertyCompleteFacts" &&
    boolField g.raw "ruMoscowPropertyNoOtherBenefits" &&
    boolField g.raw "ruMoscowPropertyWholeYearFullInterest" &&
    boolField g.raw "ruMoscowPropertyNotCommercialList" &&
    boolField g.raw "ruMoscowPropertyNoBusinessUse" &&
    boolField g.raw "ruMoscowPropertyFormedBefore2018Confirmed" &&
    boolField g.raw "ruMoscowPropertyExemptionSelectedObjectConfirmed" && statedExemption &&
    0 <= intField g.raw (previousKey g.year) (-1)

def assessedAmount (v area previous : Int) (exempt : Bool) : Int :=
  -- Law51: «превышает 300 млн. рублей ... 2,0 процента»; NK407(5) excludes that object from personal relief.
  if exempt && v <= 300000000 then 0 else
    let bp := if v > 300000000 then 200 else rateBp v
    -- NK403(3): «20 квадратных метров»; NK408(8.1): «с учетом коэффициента 1,1».
    let numerator := min (v * pos (area - 20) * bp * 10) (previous * 11 * area * BP)
    -- NK52(6): «50 копеек и более округляется до полного рубля».
    divR .halfUp numerator (area * BP * 10)

def assessedFamily : Family :=
  { name := "4100 Moscow confirmed annual apartment assessment", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if !assessedEnabled g then [] else
      let p := g.raw.getObjValD "property"
      let v := intField p "cadastralValue"
      let area := intField p "area"
      [charge .propertyRecurrent "Налог на имущество физических лиц (Москва, квартира)" v
        (fun b => divR .down (b * pos (area - 20)) area)
        (fun _ => assessedAmount v area (intField g.raw (previousKey g.year))
          (boolField g.raw "ruMoscowPropertyPersonalExemption407Confirmed"))
        (level := .local)
        (statute := "MoscowLaw51art1(1),(4.1),edition26.11.2025;Law30/2016art1(2)(3);Law44/2025arts3/8;NK403(3),(8),407(5),408(8.1),52(6);2025/2026ordinarycompletedapartment;20sqm/1.1priorcap/wholeRUBhalf-up")] }

def withAssessed (m : GlobalModel) (confirmed : Bool) : GlobalModel :=
  let assessed := if confirmed then m.withFamily assessedFamily else m
  { assessed with unsupported := fun args g =>
      (if confirmed then (assessed.unsupported args g).filter (fun s => !(s.startsWith "4100 Recurrent property tax:"))
       else assessed.unsupported args g) ++
      if assessedEnabled g then
        ["4100 Moscow assessment: certified full-year stable ordinary apartment; supplied statutory prior comparable tax excludes art408(4),(5),(6) adjustments. Eligibility, EGRN valuation and other deductions are resolved inputs. Tax retains the area fraction until statutory whole-RUB rounding; displayed relieved base is truncated."]
      else ["4100 Moscow assessment: incomplete or unsupported assessment facts; no assessed charge calculated (incomplete)"] }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    let actual := { g with year := w.year }
    if (w.year == 2025 || w.year == 2026) && w.eventYear == w.year && assessedRequested actual then
      if w.year == 2025 then { dm with base := withAssessed dm.base (assessedEnabled actual) }
      else { dm with years := dm.years.map (fun m => if m.year == toString w.year then withAssessed m (assessedEnabled actual) else m) }
    else if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      let m := dm.base.withFamily family
      { dm with base := { m with unsupported := fun args h =>
          (m.unsupported args h).filter (fun s => !(s.startsWith "4100 Recurrent property tax:")) } }
    else dm
end RuGlobal.MoscowProperty

import RuGlobal.Place
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace RuGlobal.MoscowProperty
open Lean TaxKernel TaxKernel.Global

def rateBp (v : Int) : Int :=
  if v <= 10000000 then 10 else if v <= 20000000 then 15
  else if v <= 50000000 then 20 else 30

/- Ordinary Moscow apartment assessments, 2025 and 2026.
Official city-held Law51 (edition26November2025), art1(1)/(4.1);
Law30/2016 art1(2)(3), Law44/2025 arts3/8; NK403(3),(8),407(5),408(8.1),52(6).
https://www.mos.ru/depr/documents/view/159292220/
https://www.mos.ru/depr/documents/view/159294220/
https://www.mos.ru/depr/documents/view/343687220/
Hashes, original quotations and condition register:
loopholes/cover/Y26D/sources/ru_moscow_assessed_law_read.json.
The existing complete annual profile assumes the resolved EGRN value, stable characteristics,
existence/use and benefit status throughout the year, and an ordinary completed
apartment outside special destruction/local relief. Other benefits/deductions
and commercial use/listing are excluded by the existing explicit declarations.
PreviousComparableTax is the statutory same-object prior-year amount before
art408(4),(5),(6) adjustments, not a prior final payment after personal relief.
The singular property record supplies the object when assets is empty; a present
asset must match it. No duplicate object record or general-rule confirmation flag is required. Remaining annual-profile assumptions are reported.
Owner source record: global/owners/RU/MOSCOW_PROPERTY_SOURCE.md.
-/
def assessedRequested (g : CanonGlobal) : Bool :=
  g.entity == .household && TaxKernel.K.«ruMoscowPropertyCity».str g.raw == "Moscow"

def previousKey (year : Nat) : String :=
  if year == 2026 then "ruMoscowPropertyPreviousComparableTax2025"
  else "ruMoscowPropertyPreviousComparableTax2024"

def assessedEnabled (g : CanonGlobal) : Bool :=
  let p := g.raw.getObjValD TaxKernel.K.«property».name
  let v := TaxKernel.K.«cadastralValue».int p (-1)
  let statedExemption := match g.raw.getObjValD TaxKernel.K.«ruMoscowPropertyPersonalExemption407Confirmed».name with
    | .bool _ => true
    | .null => true
    | _ => false
  assessedRequested g && (g.year == 2025 || g.year == 2026) &&
    g.assets.length <= 1 && g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    0 < v && 0 < TaxKernel.K.«area».int p &&
    TaxKernel.K.«use».str p == "residential" && TaxKernel.K.«assessedValue».int p (-1) == v &&
    g.assets.all (fun a => a.kind == .home && RuGlobal.RuPlace.ofText a.region == RuGlobal.RuPlace.moscow && a.assessed == v) &&
    TaxKernel.K.«ruMoscowPropertyKind».str g.raw == "apartment" &&
    TaxKernel.K.«ruMoscowPropertyCompleteFacts».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyNoOtherBenefits».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyWholeYearFullInterest».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyNotCommercialList».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyNoBusinessUse».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyFormedBefore2018Confirmed».bool g.raw &&
    TaxKernel.K.«ruMoscowPropertyExemptionSelectedObjectConfirmed».bool g.raw && statedExemption &&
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
  { name := "4100 Moscow ordinary annual apartment assessment", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if !assessedEnabled g then [] else
      let p := g.raw.getObjValD TaxKernel.K.«property».name
      let v := TaxKernel.K.«cadastralValue».int p
      let area := TaxKernel.K.«area».int p
      [charge .propertyRecurrent "Налог на имущество физических лиц (Москва, квартира)" v
        (fun b => divR .down (b * pos (area - 20)) area)
        (fun _ => assessedAmount v area (intField g.raw (previousKey g.year))
          (TaxKernel.K.«ruMoscowPropertyPersonalExemption407Confirmed».bool g.raw))
        (level := .local)
        (statute := "MoscowLaw51art1(1),(4.1),edition26.11.2025;Law30/2016art1(2)(3);Law44/2025arts3/8;NK403(3),(8),407(5),408(8.1),52(6);2025/2026ordinarycompletedapartment;20sqm/1.1priorcap/wholeRUBhalf-up")] }

def withAssessed (m : GlobalModel) (confirmed : Bool) : GlobalModel :=
  let assessed := if confirmed then m.withFamily assessedFamily else m
  { assessed with unsupported := fun args g =>
      (if confirmed then (assessed.unsupported args g).filter (fun s => !(s.startsWith "4100 Recurrent property tax:"))
       else assessed.unsupported args g) ++
      if assessedEnabled g then
        ["4100 Moscow assessment: complete annual profile assumes stable characteristics, existence, use and benefit status; changes, destruction and valuation history are not modelled. Supplied statutory prior comparable tax excludes art408(4),(5),(6) adjustments. Existing declarations resolve full-year interest, other relief and the applicable EGRN value. Tax retains the area fraction until statutory whole-RUB rounding; displayed relieved base is truncated."]
      else ["4100 Moscow assessment: incomplete or unsupported assessment facts; no assessed charge calculated (grade C)"] }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    let actual := { g with year := w.year }
    if (w.year == 2025 || w.year == 2026) && w.eventYear == w.year && assessedRequested actual then
      if w.year == 2025 then { dm with base := withAssessed dm.base (assessedEnabled actual) }
      else { dm with years := dm.years.map (fun m => if (toString m.year) == toString w.year then withAssessed m (assessedEnabled actual) else m) }
    else dm
end RuGlobal.MoscowProperty

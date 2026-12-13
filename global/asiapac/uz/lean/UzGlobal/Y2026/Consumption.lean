import UzGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.Global2.ExciseRule
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Uzbekistan 2026: VAT (5111) and excise (5121)

* VAT: Tax Code art. 258 (12 %) carries no 2025-26 amendment note (lex.uz text in force; research uz.json entry 1, A).
* Excise, Tax Code art. 289-1 and 289-2 tables as in force (research entry 2, A): cigarettes one rate, produced or
  imported, 340 000 sum per 1 000 from 1 January 2026 and 365 000 from 1 July 2026; beer imported 6 000 -> 5 000 and
  produced 2 000 -> 3 000 sum a litre from 1 February 2026. Dated lines take the rate of their date; undated lines
  are split by days (`ExciseRule` windows). Ordinary spirits and naturally fermented wine restored from read official2026text; domesticbeer4000/litre from1July also restored. Classification and reliefs qualified.
Builder 3. -/

namespace UzGlobal.Y2026
open TaxKernel TaxKernel.Global

def cig (n : Int) (vf vt : Option TaxKernel.Global.CalDay) (st : String) : ExciseRule :=
  { good := .cigarettes, name := "Акцизный налог (сигареты)", perUnitNum := n, perUnitDen := 1000, validFrom := vf, validTo := vt,
    statute := st }

def beer (n : Int) (vf vt : Option TaxKernel.Global.CalDay) (st : String) : ExciseRule :=
  { good := .beer, name := "Акцизный налог (пиво)", perUnitNum := n, validFrom := vf, validTo := vt, statute := st }

def alcoholRate (good : Good) (n : Int) (pure : Bool) (vf vt : Option TaxKernel.Global.CalDay) : ExciseRule :=
  { good := good, name := if good == .spirits then "Акцизный налог (алкогольная продукция)" else "Акцизный налог (вино натуральное)",
    perUnitNum := n, onPureAlcohol := pure, validFrom := vf, validTo := vt,
    statute := "TaxCode289-2, Law1108 of25December2025, effective1January2026: officialUzbek LexUZ4674902 dated2026text and authority-hostedRussian translation read26November2026; ordinaryvodka/cognac/spirits perlitre pure and naturallyfermentedwine withoutaddedethanol perlitre. Declaredcategory/importer/release/strength assumed; rectifiedethanol, headfractions, otherwine/vermouth, reliefs, currencyrounding andlateramendments unverified." }

def excise26 (imported : Bool) : List ExciseRule :=
  [cig 340000 (some (TaxKernel.Global.CalDay.ymd 2026 1 1)) (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) "Налоговый кодекс ст. 289-1 (340 000 сум/1 000 штук с 1 января 2026 г., единая ставка)",
   cig 365000 (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) none "Налоговый кодекс ст. 289-1 (365 000 сум/1 000 штук с 1 июля 2026 г.)",
   beer (if imported then 6000 else 2000) (some (TaxKernel.Global.CalDay.ymd 2026 1 1)) (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) "OfficialTaxCode289-2, Law1108: beer6000import/2000domestic January2026; read26November2026",
   beer (if imported then 5000 else 3000) (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) "OfficialTaxCode289-2, Law1108: beer5000import/3000domestic February-June2026; read26November2026",
   beer (if imported then 5000 else 4000) (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) none "OfficialTaxCode289-2, Law1108: beer5000import/4000domestic from1July2026; read26November2026",
   alcoholRate .spirits (if imported then 76000 else 44000) true (some (TaxKernel.Global.CalDay.ymd 2026 1 1)) (some (TaxKernel.Global.CalDay.ymd 2026 2 1)),
   alcoholRate .spirits (if imported then 60000 else 48000) true (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) none,
   alcoholRate .wine (if imported then 14000 else 5000) false (some (TaxKernel.Global.CalDay.ymd 2026 1 1)) (some (TaxKernel.Global.CalDay.ymd 2026 2 1)),
   alcoholRate .wine (if imported then 12000 else 7000) false (some (TaxKernel.Global.CalDay.ymd 2026 2 1)) (some (TaxKernel.Global.CalDay.ymd 2026 7 1)),
   alcoholRate .wine (if imported then 12000 else 10000) false (some (TaxKernel.Global.CalDay.ymd 2026 7 1)) none]

/-- Per-item importer and date, retaining the legacy entity flag as an explicit default. -/
def exciseCharges26 (g : CanonGlobal) : List Charge :=
  let js := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.flatMap fun ((sp, x), i) =>
    let one := Lean.Json.arr #[(js[i]?).getD Lean.Json.null]
    let raw := match g.raw with
      | .obj _ => g.raw.setObjVal! TaxKernel.K.«consumption».name one
      | _ => Lean.Json.mkObj [("consumption", one)]
    exciseRuleCharges (excise26 (x.imported || UzGlobal.Consumption.imported g))
      { g with consumption := [sp], raw := raw }

def consumption26 : Family :=
  { name := "5111 НДС, 5121 акцизный налог", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [UzGlobal.Consumption.vat.basketCharge g.consumption (UzGlobal.Consumption.vatStatute ++ "; 2026: ст. 258 without a 2025-26 amendment note")])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [UzGlobal.Consumption.vat.businessCharge g.company UzGlobal.Consumption.vatStatute] else [])
      ++ exciseCharges26 g }

def consumptionFamilies26 : List Family := [consumption26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine) then
    ["Ordinaryspirits/naturallyfermentedwine read TaxCode289-2 Law1108, effective2026; genericgood classification assumed. Rectifiedethanol/headfractions/otherwine/vermouth, importer/release reliefs, currencyrounding andlateramendments notverified"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["petroleum excise (art. 289-3) is per tonne: not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .rent || s.good == .health || s.good == .medicines) then
    ["VAT on rent, health and medicines taken at the standard rate: their exemptions were not read"] else [])

/- 20 cigarettes (quantity 20 000): 6 800 sum dated in May, 7 300 in August (2025: 6 000 produced, 6 600 imported).
Beer, 1 litre produced (quantity 1 000): 2 000 in January, 3 000 from February. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((excise26 false).getD 0 default).dutyOn { good := .cigarettes, amount := 20000, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 5 1)) } == 6800
#guard ((excise26 false).getD 1 default).dutyOn { good := .cigarettes, amount := 20000, quantity := 20000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 1)) } == 7300
#guard (UzGlobal.Consumption.excise false).duty { good := .cigarettes, amount := 20000, quantity := 20000 } == 6000
#guard ((excise26 false).getD 2 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 2000
#guard ((excise26 false).getD 3 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 3000
#guard ((excise26 true).getD 3 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 5000

end UzGlobal.Y2026

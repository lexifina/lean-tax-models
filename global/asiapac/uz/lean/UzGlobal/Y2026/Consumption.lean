import UzGlobal.Consumption
import TaxKernel.Global2

/-! # Uzbekistan 2026: VAT (5111) and excise (5121)

* VAT: Tax Code art. 258 (12 %) carries no 2025-26 amendment note (lex.uz text in force).
* Excise, Tax Code art. 289-1 and 289-2 tables as in force (research entry 2): cigarettes one rate, produced or
  imported, 340 000 sum per 1 000 from 1 January 2026 and 365 000 from 1 July 2026; beer imported 6 000 -> 5 000 and
  produced 2 000 -> 3 000 sum a litre from 1 February 2026. Dated lines take the rate of their date; undated lines
  are split by days (`ExciseRule` windows). Spirits and wine: the 2026 rows were not compared: incomplete (not charged).
-/

namespace UzGlobal.Y2026
open TaxKernel TaxKernel.Global

def cig (n : Int) (vf vt : String) (st : String) : ExciseRule :=
  { good := .cigarettes, name := "Акцизный налог (сигареты)", perUnitNum := n, perUnitDen := 1000, validFrom := vf, validTo := vt,
    statute := st }

def beer (n : Int) (vf vt : String) (st : String) : ExciseRule :=
  { good := .beer, name := "Акцизный налог (пиво)", perUnitNum := n, validFrom := vf, validTo := vt, statute := st }

def excise26 (imported : Bool) : List ExciseRule :=
  [cig 340000 "2026-01-01" "2026-07-01" "Налоговый кодекс ст. 289-1 (340 000 сум/1 000 штук с 1 января 2026 г., единая ставка)",
   cig 365000 "2026-07-01" "" "Налоговый кодекс ст. 289-1 (365 000 сум/1 000 штук с 1 июля 2026 г.)",
   beer (if imported then 6000 else 2000) "2026-01-01" "2026-02-01" "Налоговый кодекс ст. 289-2 п. 4 (6 000 / 2 000 сум за литр до 1 февраля 2026 г.)",
   beer (if imported then 5000 else 3000) "2026-02-01" "" "Налоговый кодекс ст. 289-2 п. 4 (5 000 / 3 000 сум за литр с 1 февраля 2026 г.)"]

def consumption26 : Family :=
  { name := "5111 НДС, 5121 акцизный налог", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [UzGlobal.Consumption.vat.basketCharge g.consumption (UzGlobal.Consumption.vatStatute ++ "; 2026: ст. 258 without a 2025-26 amendment note")])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [UzGlobal.Consumption.vat.businessCharge g.company UzGlobal.Consumption.vatStatute] else [])
      ++ exciseRuleCharges (excise26 (UzGlobal.Consumption.imported g)) g }

def consumptionFamilies26 : List Family := [consumption26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine) then
    ["Акцизный налог (алкогольная продукция, вино): 2026 not modelled (incomplete)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["petroleum excise (art. 289-3) is per tonne: not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .rent || s.good == .health || s.good == .medicines) then
    ["VAT on rent, health and medicines taken at the standard rate: their exemptions were not read"] else [])

/- 20 cigarettes (quantity 20 000): 6 800 sum dated in May, 7 300 in August (2025: 6 000 produced, 6 600 imported).
Beer, 1 litre produced (quantity 1 000): 2 000 in January, 3 000 from February. -/
#guard ((excise26 false).getD 0 default).dutyOn { good := .cigarettes, amount := 20000, quantity := 20000 } { date := "2026-05-01" } == 6800
#guard ((excise26 false).getD 1 default).dutyOn { good := .cigarettes, amount := 20000, quantity := 20000 } { date := "2026-08-01" } == 7300
#guard (UzGlobal.Consumption.excise false).duty { good := .cigarettes, amount := 20000, quantity := 20000 } == 6000
#guard ((excise26 false).getD 2 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 2000
#guard ((excise26 false).getD 3 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 3000
#guard ((excise26 true).getD 3 default).dutyOn { good := .beer, amount := 10000, quantity := 1000 } {} == 5000

end UzGlobal.Y2026

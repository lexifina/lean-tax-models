import SkGlobal.Consumption
import TaxKernel.Global2.Dated

/-!
# SK 2026: DPH (5111), spotrebné dane (5121) (y2026 S3)

* **DPH**: official MinistryofFinance Act222/2004 consolidation effective1January2026,
  §§27/29/31 and Annex7/7a read. Standard23%, point1 goods19%, point2/3 goods5%.
  Ordinary CN1806 chocolate is excluded from point1 in2026 and is23%; listed dietetic
  CN1806 remains19%. Qualified potatoes/books/press/pharmaceuticals/accommodation retain5%,
  electricity and non-alcoholic restaurant beverages19%. Imported/unknown qualifications
  remain outside the implemented product/provider interface.
* **Cigarettes** (zákon 106/2004 § 7; research entry 4): from 1. 2. 2026 102,5 EUR per 1 000 + 25,0 % of the retail
  price, at least 166,2 EUR per 1 000 (TEDB SK record 4149, situation 1. 7. 2026, read in
  "102.5 EUR", "25.0 %", "166.2 EUR"; the next step is
  1. 2. 2028). January 2026 keeps the 2025 rule (91,3 EUR + 25 %, minimum 148 EUR).
* **Mineral oil** (zákon 98/2004 § 7 (1) a), d)): TEDB record 4148 situation 1. 7. 2026: petrol 514, gas oil 368 EUR per
  1 000 l, as 2025 (secondary): the 2025 rates are reused.
* **Beer, wine, spirits**: not read for 2026: carried forward, 2026 unverified.
-/

namespace SkGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global SkGlobal.Consumption

def isOil (r : ExciseRate) : Bool := r.good == .petrol || r.good == .diesel || r.good == .heatingOil

/-- zákon 106/2004 § 7 from 1. 2. 2026 (TEDB 4149, 1. 7. 2026): 102,5 EUR / 1 000 + 25 %, minimum 166,2 EUR / 1 000. -/
def cig26 : ExciseRate :=
  { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 41, perUnitDen := 400, adValoremBp := 2500,
    minNum := 831, minDen := 5000,
    statute := "zákon 106/2004 Z. z. § 7 from 1. 2. 2026: 102,5 EUR per 1 000 cigarettes + 25,0 % of the retail price, at least 166,2 EUR per 1 000 (TEDB SK 4149, situation 1. 7. 2026)" }

/-- 1. 1. - 31. 1. 2026: mineral oil and the 2025 cigarette rule. -/
def carriedDrinkRates : List ExciseRate :=
  (excise.rates.filter (fun r => r.good == .beer || r.good == .wine || r.good == .spirits)).map fun r => { r with statute := r.statute ++ "; carried forward, 2026 unverified" }

def exciseJan : Excise := { rates := excise.rates.filter (fun r => isOil r || r.good == .cigarettes) ++ carriedDrinkRates }
/-- From 1. 2. 2026: mineral oil and the 2026 cigarette rule. -/
def exciseFeb : Excise := { rates := excise.rates.filter isOil ++ [cig26] ++ carriedDrinkRates }

def vatStatute26 : String := "Act222/2004§27, Annex7/7a; MinistryofFinance consolidation effective1January2026, §§29/31 provider exemptions; https://www.mfsr.sk/files/archiv/21/222_2004from01012026-1.pdf"

/-- Representative domestic products; CN1806 ordinary and listed dietetic goods differ. -/
def productBp26 (s : Spend) (x : SpendX) : Option Int :=
  if x.imported || s.amount < 0 then none else
  if s.good == .food && x.sub == "chocolate" then some 2300 else
  if s.good == .food && x.sub == "dieteticListedChocolate" then some 1900 else
  explicitBp s x

def productReady26 (g : CanonGlobal) : Bool :=
  g.year == 2026 && (consumptionC g).all (fun (s,x,c) =>
    c.origin == "" && (x.date == "" || (dayOfYear? 2026 x.date).isSome)
    && (productBp26 s x).isSome)

def basketCharges26 (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !productRoute g then [vat.basketCharge g.consumption vatStatute26] else
  if !productReady26 g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let r := (productBp26 s x).getD 0
    divR .down (s.amount * r) (BP+r))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (event := "basket") (bearer := .consumer) (statute := vatStatute26)]

set_option linter.unusedVariables false in
def fam (e : Excise) : Family :=
  { name := "5111 DPH, 5121 SDMO", covers := [.vat, .excise],
    run := fun args g prev =>
      basketCharges26 g
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute26] else [])
      ++ e.charges g.consumption }

def families : List Family :=
  [Family.dated "5111 DPH, 5121 SDMO" [.vat, .excise] (versions [("2026-01-01", fam exciseJan), ("2026-02-01", fam exciseFeb)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.consumption.isEmpty then
    (if productRoute g && !productReady26 g then
      ["5111: imported supplies, customs origin, invalid2026 date or unknown product/provider qualification unpriced"] else []) ++
    ["5111: representative domestic2026 Annex7/7a products and §§29/31 providers; chocolate means ordinary CN1806, dieteticListedChocolate confirms statutory-list eligibility. Medicines mean chapter30 pharmaceutical goods, hotels CPA55 accommodation, electricity CN27160000. Other goods, import procedures, provider exemptions and classifications require separate facts."] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 SK beer, wine and spirits duties: carried forward, 2026 unverified"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["cigarettes: 2025 rule to 31. 1. 2026, 102,5 EUR / 1 000 + 25 % (minimum 166,2 EUR) from 1. 2. 2026, by the line's date (default 1 July)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .heatingOil) then ["heating oil read as gas oil (§ 6 (1) d), 368 eur / 1 000 l); a vykurovací olej of the e) codes bears 111,50 eur / 1 000 kg instead (per kg: not computed)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 SK: excise on electricity, natural gas and tobacco other than cigarettes not modelled"] else [])

-- 1 000 cigarettes at 5 000 EUR retail: 102,5 + 25 % x 5 000 = 1 352,5 from February 2026; 2025 and January 2026: 1 341,3
#guard exciseFeb.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1352
#guard exciseJan.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1341 && excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 1341
-- minimum: 1 000 at 200 EUR: 102,5 + 50 = 152,5 < 166,2; 2025: 91,3 + 50 = 141,3 < 148
#guard exciseFeb.duty { good := .cigarettes, amount := 200, quantity := 1000000 } == 166
#guard excise.duty { good := .cigarettes, amount := 200, quantity := 1000000 } == 148
#guard exciseFeb.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 514 && exciseFeb.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 368
-- beer not in the 2026 family (C)
#guard exciseFeb.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 17 && excise.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 17

end SkGlobal.Y2026.Consumption

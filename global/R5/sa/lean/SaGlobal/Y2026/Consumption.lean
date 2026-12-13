import SaGlobal.Sub
import SaGlobal.Consumption

/-! # Saudi Arabia 2026: excise (5121) from the amended Implementing Regulations; VAT kept (sixth session, B)

Implementing Regulations of the Excise Tax Law, art. 3 as amended by ZATCA Board resolution 25-06-06 (28 December 2025,
from 1 January 2026; ZATCA PDF `R5/sa/law/zatca/Regulations-of-Excise-Tax_2026.pdf`, research sa.json entry 9):
(1) tobacco 100 %; (2) energy drinks 100 %; (3) sweetened drinks by litre and total sugar (art. 2 tiers): sugar-free
with artificial sweeteners only and under 5 g per 100 ml 0 SAR; 5 to 7.99 g 0.79 SAR; 8 g or more 1.09 SAR
("الشريحة الثالثة: 0.79 ريال سعودي لكل لتر ... الشريحة الرابعة: 1.09 ريال سعودي لكل لتر"). The 2026 text names no
separate soft-drinks (carbonated) rate: the model's `softDrinks` lines take the sweetened-drinks tiers (builder 3
reading, BUILD_PROGRESS). A sweetened line without `"sugarMg100ml"` is in no tier (0 SAR; listed in unsupported).
VAT (VAT Law art. 2) was not read for 2026: the 2026 family books excise only. Builder 3. -/

namespace SaGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def sweet (sub : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "الضريبة الانتقائية", sugarBands := [(5000, 79, 100), (8000, 109, 100)],
    statute := "Excise Tax Implementing Regulations art. 3 (3) as amended by ZATCA Board resolution 25-06-06 (from 2026-01-01): per litre by total sugar, 0 / 0 / 0.79 / 1.09 SAR" }

def excise26 : List ExciseRule :=
  [sweet "softDrinks", sweet "sweetenedDrinks",
   { SaGlobal.drink "energyDrinks" 10000 "energy drinks 100 %" with
     statute := "Excise Tax Implementing Regulations art. 3 (2) (energy drinks 100 %, unchanged in the 2026 text)" },
   { good := .cigarettes, name := "الضريبة الانتقائية", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1500, minNum := 400, minDen := 1000,
     statute := "Excise Tax Law (M/86) art. 2; Implementing Regulations art. 3 (1) (tobacco 100 %, unchanged in the 2026 text)" },
   { good := .tobaccoOther, name := "الضريبة الانتقائية", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1500,
     statute := "Excise Tax Law (M/86) art. 2; Implementing Regulations art. 3 (1) (tobacco 100 %, unchanged in the 2026 text)" }]

/-- VAT (sixth session, research D2, B): VAT Law (M/113) art. 2 (15 %) identical in the BOE text captured 16.11.2025
(an archived copy; laws.boe.gov.sa unreachable from the build server), so the 2025 VAT charges are kept with the 2026 evidence. -/
def vatSt26 : String := "; 2026: text identical in the BOE capture of 16.11.2025 (reviewer D2, B)"

def consumption26 : Family :=
  { SaGlobal.consumption with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [SaGlobal.vatBasket g ("VAT Law (M/113) art. 2 (15 %); Implementing Regulations art. 29 (financial: exempt except explicit fee), art. 29(7)-(8) (life insurance exempt), ch. 6 (zero)" ++ vatSt26)])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [SaGlobal.vat.businessCharge g.company ("VAT Law (M/113) art. 2" ++ vatSt26)] else [])
      ++ exciseRuleCharges excise26 g }

def consumptionFamilies26 : List Family := [consumption26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && (SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«sweetenedDrinks» || SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«softDrinks») && x.sugarMg100ml == 0) then
    ["sweetened drinks without sugarMg100ml: tier not known, no excise applied (tiers 1-2 are 0 SAR)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise: the standard retail price list floor (higher of declared and listed price) not applied"] else [])

/- Guards. 10 litres at 8 g per 100 ml: 1.09 x 10 = 10.9, down to 10 SAR. 10 litres at 6 g: 7.9 -> 7. 10 litres at
4.99 g: 0. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 50, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 8000 } == 10
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 50, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 6000 } == 7
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 50, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 4990 } == 0
/- Year boundary: the 2025 rule takes 50 % of the price before excise and VAT (230 SAR line: 230 = 133.33 x 1.5 x 1.15,
duty 66); the 2026 rule charges by litre only (10 SAR on 10 litres at 8 g). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (SaGlobal.excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 230, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 8000 } > 0
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 230, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 8000 } == 10
/- Energy drinks unchanged: 230 = 100 + 100 + 15 % VAT. -/
#guard (excise26.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 230 } { sub := "energyDrinks" } == 100

/- VAT kept in 2026 (sixth session): 11,500 of food incl. 15 % VAT carries 1,500. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (consumption26.run [] { id := "t", household := { id := "t" }, consumption := [{ good := .food, amount := 11500 }] } []).map (·.due) == [1500]

-- provenance: statute (Excise Tax Implementing Regulations art. 3(1) tobacco 100 %, 2026 text; minimum 400/1000 per unit as in the 2025 key; art. 3(3) sugar band from 5 g per 100 ml at 0.79 SAR per litre)
-- arithmetic: 23000 incl. VAT 15 % -> 20000; value 20000/2 = 10000; 100 % -> 10000. Minimum floor(100000*400/(1000*1000)) = 40.
-- arithmetic: sugar exactly 5000 mg per 100 ml, 10 litres * 0.79 = 7.9 -> 7 (band applies at or above its lower bound).
#guard (excise26.getD 3 default).dutyOn { good := .cigarettes, amount := 23000 } {} == 10000
#guard (excise26.getD 4 default).dutyOn { good := .tobaccoOther, amount := 23000 } {} == 10000
#guard (excise26.getD 3 default).dutyOn { good := .cigarettes, amount := 23, quantity := 100000 } {} == 40
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 50, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 5000 } == 7

end SaGlobal.Y2026

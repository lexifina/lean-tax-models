import AeGlobal.Sub
import AeGlobal.Consumption

/-! # United Arab Emirates 2026: VAT (5111) and excise tax (5121)

* Excise: Cabinet Decision 197/2025 arts. 2, 10 (from 1 January 2026) replaces CD 52/2019 (research ae.json entry 7,
  A): tobacco and tobacco products, e-liquids and devices, energy drinks 100 % (unchanged); carbonated drinks are no
  longer an excise category; sweetened drinks are taxed by litre and sugar content: under 5 g per 100 ml AED 0, 5 to
  under 8 g AED 0.79, 8 g or more AED 1.09. A `softDrinks` line takes the sweetened tiers (a sweetened carbonated drink
  is a sweetened drink; without `"sugarMg100ml"` it is in no tier: 0). The minimum excise prices from 1 September 2026
  (AED 0.4 a cigarette, ...) are not applied, as the 2025 list floor was not (unsupported).
* VAT: the Executive Regulation articles the 2025 model uses carry no 2025 or 2026 amendment note in the FTA
  consolidation of September 2026 (`law/vat_fdl8_2017_consol_2026-09.pdf`, read for the 2025 build; 5 % via WAM):
  kept, grade B (builder 3 reading; research entry 6 unknown).
Builder 3. -/

namespace AeGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def sweet (sub : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "Excise Tax", sugarBands := [(5000, 79, 100), (8000, 109, 100)],
    statute := "Cabinet Decision 197/2025 arts. 2, 10 (from 2026-01-01): sweetened drinks per litre by sugar per 100 ml, AED 0 / 0.79 / 1.09" }

def excise26 : List ExciseRule :=
  [sweet "softDrinks", sweet "sweetenedDrinks",
   { AeGlobal.drink "energyDrinks" 10000 "energy drinks 100 %" with
     statute := "Cabinet Decision 197/2025 art. 10: energy drinks 100 %" },
   { good := .cigarettes, name := "Excise Tax", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 500,
     statute := "Cabinet Decision 197/2025 art. 10: tobacco and tobacco products 100 %" },
   { good := .tobaccoOther, name := "Excise Tax", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 500,
     statute := "Cabinet Decision 197/2025 art. 10: tobacco and tobacco products 100 %" }]

def consumption26 : Family :=
  { AeGlobal.consumption with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [AeGlobal.vat.basketCharge g.consumption "FDL 8/2017 art. 3 (5 %, via WAM); Exec. Reg. art. 40, 41 (zero), 42, 43, 45 (exempt); 2026: no amendment note in the FTA consolidation of September 2026 (B)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [AeGlobal.vat.businessCharge g.company "Exec. Reg. art. 7(1) (AED 375,000), art. 55 (apportionment); 2026: no amendment note in the FTA consolidation of September 2026 (B)"] else [])
      ++ exciseRuleCharges excise26 g }

def consumptionFamilies26 : List Family := [consumption26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .medicines) then ["medicines: zero-rating of designated medicines (Cabinet list) not read; taxed at 5 %"] else [])
  ++ (if g.consumption.any (·.good == .insurance) then ["insurance: life insurance exempt (art. 42), other insurance taxed: all taxed at 5 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise: the minimum excise prices of CD 197/2025 (from 2026-09-01) and the price list not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && (AeGlobal.AeSub.ofText x.sub == AeGlobal.AeSub.«sweetenedDrinks» || AeGlobal.AeSub.ofText x.sub == AeGlobal.AeSub.«softDrinks») && x.sugarMg100ml == 0) then
    ["sweetened drinks without sugarMg100ml: tier not known, no excise applied (under 5 g is AED 0)"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && AeGlobal.AeSub.ofText x.sub == AeGlobal.AeSub.unstated) then
    ["nonAlcoholic lines without sub (softDrinks/sweetenedDrinks/energyDrinks): no excise applied"] else [])

/- 10 litres (quantity 10 000) at 8 g: 10.9 -> 10; at 6 g: 7; at 4.99 g: 0; the 2025 rule took 50 % of the price
before tax (1 575 = 1 000 x 1.5 x 1.05: 500). Energy drinks unchanged: 210 -> 100. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 1575, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 8000 } == 10
#guard (excise26.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 1575, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 6000 } == 7
#guard (excise26.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 1575, quantity := 10000 } { sub := "softDrinks", sugarMg100ml := 4990 } == 0
#guard (AeGlobal.excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 1575, quantity := 10000 } { sub := "sweetenedDrinks", sugarMg100ml := 8000 } == 500
#guard (excise26.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 210 } { sub := "energyDrinks" } == 100

end AeGlobal.Y2026

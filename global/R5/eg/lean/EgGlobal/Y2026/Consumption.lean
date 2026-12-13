import EgGlobal.Consumption

/-! # Egypt 2026: VAT (5111) and table tax on cigarettes and soft drinks (5121)

* VAT: Law 149/2026 restates Law 67/2016 art. 3 para 1 keeping the general rate 14 % (research eg.json entry 6, A): the
  2025 VAT charge is kept.
* Cigarettes, Table أولاً 1/ب/3 as replaced by Law 157/2025 art. 1: 50 % of the consumer price plus 500 / 750 / 800
  piastres a pack; note (3) raises both price limits 12 % a year for three years from 5 November 2025: 53.76 / 77.28
  to 4 November 2026, 60.21 / 86.55 from 5 November 2026 (12 % on the 2025 model's limits, rounded to the piastre;
  research entry 7, A, rounding rule not checked). A dated line takes the limits of its date; an undated line is split
  by days, 308 at the first limits and 57 at the raised ones.
* Soft drinks, Table ثانياً item 1 (8 %): not amended (Law 149/2026 art. 4 repeals Table أولاً items 8 and 10 only).
Builder 3. -/

namespace EgGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def cigLimits26 (d : Nat) : Int × Int := if d < 308 then (5376, 7728) else (6021, 8655)

def cigPerPack26 (d : Nat) (packPt : Int) (imported : Bool) : Int :=
  let (lo, hi) := cigLimits26 d
  if !imported && packPt ≤ lo then 500 else if packPt ≤ hi then 750 else 800

def cigTax26 (amount quantity : Int) (imported : Bool) (day : Option Nat) : Int :=
  let adv := divR .down (pos amount * 5000) BP
  if quantity ≤ 0 then adv else
  let packPt := divR .down (pos amount * 100 * 20000) quantity
  let specPt := match day with
    | some d => divR .down (quantity * cigPerPack26 d packPt imported) 20000
    | none => divR .down (quantity * (cigPerPack26 0 packPt imported * 308 + cigPerPack26 308 packPt imported * 57)) (20000 * 365)
  adv + divR .down specPt 100

def cigStatute26 : String :=
  "VAT Law 67/2016 art. 12, Table أولاً 1/ب/3 as replaced by Law 157/2025 art. 1: 50 % of the consumer price + 500 / 750 / 800 piastres a pack; note (3) limits 53.76 / 77.28 to 4/11/2026, 60.21 / 86.55 from 5/11/2026"

def cigCharges26 (g : CanonGlobal) : List Charge :=
  ((consumptionX g).zipIdx.filter fun ((s, _), _) => s.good == .cigarettes).map fun ((s, x), i) =>
    charge .excise "ضريبة الجدول (السجائر)" s.amount id (fun _ => cigTax26 s.amount s.quantity x.imported (dayOfYear? g.year x.date.text))
      (event := s!"cigarettes {i + 1}") (bearer := .consumer) (statute := cigStatute26)

def consumption26 : Family :=
  { EgGlobal.consumption with
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [EgGlobal.vat.basketCharge (EgGlobal.vatBasketLines g) "Law 67/2016 art. 2-3 (14 %; art. 3 restated by Law 149/2026), art. 12 + Table (table-tax-only goods), exempt list (Law 3/2022, 157/2025)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
        [EgGlobal.vatCompanyCharge g "Law 67/2016 art. 3 (14 %; restated by Law 149/2026); input tax deduction"] else [])
      ++ cigCharges26 g
      ++ exciseRuleCharges [EgGlobal.softDrinks] g }

def consumptionFamilies26 : List Family := [consumption26]

/- Guards. 100 sticks (5 packs) for EGP 350 (70 a pack = 7,000 piastres): before 5/11/2026 the pack is above 53.76 and
at most 77.28: 750 pt; from 5/11/2026 a local pack at 70 is above 60.21 and below 86.55: 750 pt as well; a local pack at
58 (5,800 pt) is above 53.76 (750 pt) before and below 60.21 (500 pt) after. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigPerPack26 0 7000 false = 750 ∧ cigPerPack26 308 7000 false = 750
#guard cigPerPack26 0 5800 false = 750 ∧ cigPerPack26 308 5800 false = 500
/- 100 sticks (quantity 100 000: thousandths of a stick, as the 2025 code reads it) for EGP 290 (58 a pack): 145 + 5 x 7.50 = 182 (dated 1 June, day 151) and 145 + 5 x 5.00 = 170 (dated
10 November, day 313); the 2025 model at its third period gives 182 too. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigTax26 290 100000 false (some 151) = 182 ∧ cigTax26 290 100000 false (some 313) = 170
#guard EgGlobal.cigTax 290 100000 false (some 313) = 182
/- Pack above 86.55 (9,000 pt): 800 pt in both periods; imported at 58: 750 pt (no local band). -/
#guard cigPerPack26 308 9000 false = 800 ∧ cigPerPack26 308 5800 true = 750

end EgGlobal.Y2026

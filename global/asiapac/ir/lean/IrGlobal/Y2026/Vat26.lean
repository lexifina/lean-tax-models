import IrGlobal.Model
import TaxKernel.WellFormed

/-!
# Iran 2026: value added tax on household purchases (5111), added 1 Dec 2026 (rate cross-check, rc)

Calendar 2026 spans Iranian years 1404 (to 20 March 2026) and 1405 (from 21 March 2026); the rate is 10 % in both.
* VAT Law (قانون مالیات بر ارزش افزوده, approved 1400/03/02, permanent; rc.majlis.ir/fa/law/show/1654487): art. 7, the
  standard rate of tax and duties, 9 %; art. 9 (الف) exempt goods and (ب) exempt services; art. 26 sets its own rates
  for cigarettes and tobacco, petrol, jet fuel and other fuels (text of art. 9 read from the edalatsara.com copy).
* Budget Law 1404 (Part One) Note 1 (خ): "در سال ۱۴۰۴ نرخ مالیات بر ارزش افزوده موضوع ماده (۷) ... به میزان یک واحد درصد
  ... افزایش می‌یابد تا کل نرخ مالیات بر ارزش افزوده، برابر (۱۰) درصد گردد" (promulgated 13 Bahman 1403; ekhtebar.ir
  scan, see IrGlobal/Consumption.lean).
* 1405: the Law on the requirements and provisions needed by the annual budget laws (قانون الزامات و احکام مورد نیاز
  قوانین بودجه‌های سنواتی, approved 1404/09/30, Official Gazette No. 23535 of 1404/10/21) art. 1 clause (6) with the
  1405 Budget Law's table of requirements (approved 1404/12/25, promulgated 1404/12/26): one percentage point on the rate
  of art. 7 and art. 26 (ب) of the VAT Law, total 10 %, from 1405/01/01 (21 March 2026); circulated by the Tax
  Organization's circular 200/1005/ص of 1405/01/31, row 1-6-3. The government's two-point rise was rejected (Aftab News,
  25 Bahman 1404); the Tax Organization's spokesman, 2 Tir 1405: "در حال حاضر ۱۰ درصد است" (Taadol, news/392480).
Classes (art. 9): exempt: food (art. 9 (الف) 1, 5: unprocessed agricultural produce, dairy, eggs, flour and bread, meat,
rice, pulses, edible oils, infant formula; other processed foods are taxable and not distinguished), medicines (الف 15),
books and newspapers (الف 7), residential rent (immovable property, الف 10), health (ب 1), passenger transport by road,
rail and sea (ب 13; air not distinguished), education (ب 14), banking and financial services (ب 5-12), insurance (ب 8:
life, health, social; other insurance not distinguished). Standard 10 %: other goods, clothing, drinks, water,
electricity, gas, communication, recreation, restaurants, hotels (ب 15 exempts hotels of three stars or fewer: not
distinguished). Not computed (listed): cigarettes, tobacco and fuels (art. 26 rates), business supplies.
-/

namespace IrGlobal.Y2026.Vat26
open TaxKernel TaxKernel.Global

def classOf : Good → RateClass
  | .food | .medicines | .books | .newspapers | .rent | .health | .transport | .education | .financial | .insurance => .exempt
  | _ => .standard

def vat26 : Vat := { name := "VAT", standard := 1000, classOf := classOf }

-- provenance: property (well-formedness of the parameter record)
theorem vat26_valid : TaxKernel.Global.Vat.wf vat26 = true := by decide

/-- goods whose VAT the model does not compute: art. 26 rates -/
def notComputed : List Good := [.cigarettes, .tobaccoOther, .petrol, .diesel, .heatingOil]

def statute : String :=
  "VAT Law 1400 art. 7 (9 %) and art. 9 (exemptions); Budget Law 1404 Part One Note 1(خ): +1 point, total 10 % (to 20.3.2026); 1405 (from 21.3.2026): one point on art. 7 and art. 26 (ب), total 10 % (Law on budget requirements 1404/09/30 art. 1 cl. 6 and the 1405 Budget Law table; Tax Organization circular 200/1005/ص of 1405/01/31 row 1-6-3)"

def family : Family :=
  { name := "5111 VAT", covers := [.vat],
    run := fun _ g _ =>
      let xs := g.consumption.filter (fun s => !notComputed.contains s.good)
      if g.entity != .household || xs.isEmpty then [] else
      [vat26.basketCharge xs statute] }

def notes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => notComputed.contains s.good) then
    ["IR VAT on cigarettes, tobacco and fuels (VAT Law 1400 art. 26 rates) not computed"] else []) ++
  (if g.entity == .company && !g.company.sales.isEmpty then ["IR VAT on company supplies not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.basket [{ good := .other, amount := 11000 }] == 1000
#guard vat26.basket [{ good := .food, amount := 11000 }] == 0

end IrGlobal.Y2026.Vat26

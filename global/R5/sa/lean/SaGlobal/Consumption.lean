import SaGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed

/-!
# Saudi Arabia 2025: VAT (5111); excise not computed (5121)

Source: VAT Law (Royal Decree M/113, 2/11/1438H), laws.boe.gov.sa as archived on 2025-05-07
(`law/vat_2025.html`, `law/ARCHIVE_INDEX.tsv`), art. 2: "تطبق الضريبة بنسبة أساسية قدرها (15%) من قيمة التوريد أو
الاستيراد، مالم يرد نص الإعفاء أو فرض نسبة الصفر". The Law leaves the exempt and zero-rated supplies and the
registration threshold to the Implementing Regulations ("تحدد اللائحة التوريدات المعفاة من الضريبة، والتوريدات الخاضعة
للضريبة بنسبة الصفر"). Implementing Regulations (Board resolution 3839, 1438H, as amended to resolution 2-7-21,
1443H; ZATCA English text archived 2025-04-20, `law/zatca/vat_regs_en_2025.pdf`): Chapter Five exempts financial
services (margin-based, `financial`) and the lease or licence of residential real estate (`rent/residential`, sub != 'commercialLease'); commercial lease (`rent/commercialLease`) is taxable at 15 % (art. 30(1)(b) exempts only residential); Chapter Six
zero-rates qualifying medicines and medical goods (`medicines`). Insurance other than life insurance stays taxable
(`insurance` at 15 %, life cover not split out). The business registration threshold is not applied. Excise Tax Law (Royal Decree M/86): text not reached (no GUID found in the boe listing): not computed.
-/

namespace SaGlobal
open TaxKernel TaxKernel.Global R5Common

def vat : Vat :=
  { name := "ضريبة القيمة المضافة", standard := 1500,
    classOf := fun g => match g with
      | .financial | .rent => .exempt
      | .medicines => .zero
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

/-- VAT rate bp for a spend line, using sub-category.
    Implementing Regulations art. 29(1): financial services exempt except where consideration
    is by way of an explicit fee, commission or commercial discount — `financial/explicitFee`
    is therefore taxable at the standard rate (15 %).
    Art. 29(7)-(8): "The provision or transfer of a contract of life insurance ... is an Exempt
    Supply of Financial Services" — `insurance/qualifyingLifeContract` is exempt.
    All other insurance supplies remain taxable at 15 % (art. 29 applies only to Financial Services).
    Source: ZATCA Implementing Regulations art. 29(1)(7)(8), `law/zatca/vat_regs_en_2025.pdf`,
    archived 2025-04-20. Year in force: 2025. -/
def vatRateBp (s : Spend) (x : SpendX) : Int :=
  if s.good == .financial && SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«explicitFee» then 1500
  else if s.good == .insurance && SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«qualifyingLifeContract» then 0
  -- Implementing Regulations art. 30(1)(b): only residential real estate lease is exempt;
  -- commercial lease is a standard-rated supply (15 %).
  -- Source: ZATCA VAT Implementing Regulations art. 30(1)(b), law/zatca/vat_regs_en_2025.txt line 876,
  --   "The Supply of residential real estate through lease or license" [exempt].
  --   Year in force: 2025 (amended BoD Resolution 1-5-20, 14/02/1442H = 01/10/2020).
  else if s.good == .rent && SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«commercialLease» then 1500
  -- Implementing Regulations Chapter Six art. 1: only *Qualifying* Medicines are zero-rated;
  -- non-qualifying medicines (sub = "nonqualifyingMedicine") are standard-rated supplies at 15 %.
  -- Source: ZATCA VAT Implementing Regulations Chapter Six (Medicines and Medical Equipment) art. 1,
  --   law/zatca/vat_regs_en_2025.txt line 1022: "the Supply of any Qualifying Medicines ... is zero-rated".
  --   Year in force: 2025.
  else if s.good == .medicines && SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.«nonqualifyingMedicine» then 1500
  else vat.rate (vat.classOf s.good)

/-- VAT embedded in a tax-inclusive amount for a single line, using sub-category. -/
def vatEmbedded (s : Spend) (x : SpendX) : Int :=
  let r := vatRateBp s x
  divR .down (pos s.amount * r) (BP + r)

/-- Basket VAT charge using sub-category distinctions. -/
def vatBasket (g : CanonGlobal) (statute : String) : Charge :=
  let total := isum (g.consumption.map (·.amount))
  let due := isum ((consumptionX g).map fun (s, x) => vatEmbedded s x)
  charge .vat vat.name total id (fun _ => due) (eventTag := some .basket) (bearer := .consumer)
    (statute := statute)

def drink (sub : String) (bp : Int) (what : String) : ExciseRule :=
  { good := .nonAlcoholic, sub, name := "الضريبة الانتقائية", adValoremBp := bp, valueBase := .beforeTax, vatBp := 1500,
    statute := s!"ZATCA commodities subject to excise tax: {what}" }

def excise : List ExciseRule :=
  [drink "softDrinks" 5000 "soft drinks 50 %", drink "sweetenedDrinks" 5000 "sweetened beverages 50 %",
   drink "energyDrinks" 10000 "energy drinks 100 %",
   { good := .cigarettes, name := "الضريبة الانتقائية", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1500, minNum := 400, minDen := 1000,
     statute := "Excise Tax Law (M/86) art. 2; Implementing Regulations art. 3(1) (tobacco 100 %)" },
   { good := .tobaccoOther, name := "الضريبة الانتقائية", adValoremBp := 10000, valueBase := .beforeTax, vatBp := 1500,
     statute := "Excise Tax Law (M/86) art. 2; Implementing Regulations art. 3(1) (tobacco 100 %)" }]

def consumption : Family :=
  { name := "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [vatBasket g "VAT Law (M/113) art. 2 (15 %); Implementing Regulations art. 29 (financial: exempt except explicit fee), art. 29(7)-(8) (life insurance exempt), ch. 6 (zero)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company "VAT Law (M/113) art. 2"] else [])
      ++ exciseRuleCharges excise g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  []
  ++ (if g.entity == .company then ["VAT registration threshold (Implementing Regulations) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise: the standard retail price list floor (higher of declared and listed price) not applied"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && SaGlobal.SaSub.ofText x.sub == SaGlobal.SaSub.unstated) then
    ["nonAlcoholic lines without sub (softDrinks/sweetenedDrinks/energyDrinks): no excise applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 11500 } == 1500
#guard vat.embedded { good := .rent, amount := 11500 } == 0

-- 100 % on the price before excise and VAT: 230 = 100 + 100 + 15 % VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.getD 2 default).dutyOn { good := .nonAlcoholic, amount := 230 } { sub := "energyDrinks" } == 100

-- provenance: statute (VAT Law art. 2 / vat_2025.txt:197 "(15%)"; ZATCA Commodities Subject to Excise Tax v.01: "Sweetned Beverages is 50%", soft drinks 50 %, tobacco 100 %)
-- arithmetic: 17250 incl. VAT 15 % -> 15000; value before excise 15000/1.5 = 10000; 50 % -> 5000.
-- arithmetic: 23000 incl. VAT -> 20000; value 20000/2 = 10000; 100 % -> 10000. Minimum: floor(100000*400/(1000*1000)) = 40 > ad valorem 10.
#guard vatRateBp { good := .financial, amount := 1 } { sub := "explicitFee" } == 1500
#guard vatRateBp { good := .rent, amount := 1 } { sub := "commercialLease" } == 1500
#guard vatRateBp { good := .medicines, amount := 1 } { sub := "nonqualifyingMedicine" } == 1500
#guard (excise.getD 0 default).dutyOn { good := .nonAlcoholic, amount := 17250 } { sub := "softDrinks" } == 5000
#guard (excise.getD 1 default).dutyOn { good := .nonAlcoholic, amount := 17250 } { sub := "sweetenedDrinks" } == 5000
#guard (excise.getD 3 default).dutyOn { good := .cigarettes, amount := 23000 } {} == 10000
#guard (excise.getD 4 default).dutyOn { good := .tobaccoOther, amount := 23000 } {} == 10000
#guard (excise.getD 3 default).dutyOn { good := .cigarettes, amount := 23, quantity := 100000 } {} == 40

end SaGlobal

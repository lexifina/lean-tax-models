import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed
import LbGlobal.Sub

/-!
# Lebanon 2025 & 2026: value added tax (5111) & internal consumption / tobacco excises (5121)

## 1. Value Added Tax (5111)
Law No 379 of 14/12/2001 (الضريبة على القيمة المضافة), article texts with their version dates from the Lebanese
University legal informatics centre (legiliban.ul.edu.lb, law id 203155; pages saved in `law/legiliban_vat_art*.html`):
* **Art. 25** as amended by Law 64/2017 (from 20/10/2017, no later version): "إن معدل الضريبة هو أحد عشرة بالمئة (11%)".
* **Art. 3** as replaced by Budget Law No. 324 of 12/02/2024 art. 14 (`law/legiliban_budget324_2024_sections.html`):
  mandatory VAT registration threshold **LBP 5,000,000,000** over 1–4 consecutive quarters; businesses at or below
  LBP 5 bn are not mandatorily VAT-registered (consumer basket VAT unaffected).
* **Art. 16** as amended by Law 6/2020 (from 05/03/2020): exempt activities (medical, education, insurance, financial,
  shared passenger transport incl. taxis, sale of built property, residential lettings, farmers crops, nurseries).
* **Art. 17** as amended by Law 144/2019 (from 31/07/2019): exempt goods (unprocessed agricultural food, basic foods,
  books, newspapers, household butane gas, medicines, medical equipment, precious metals, diesel/mazout).
* **2026**: Ministry of Finance Citizen Budget 2026 (`cb2026.pdf`, Law No. 40/2026 arts. 30–32, 51) confirms the 11 %
  standard rate, art. 3 threshold and arts. 16–17 exemptions are unchanged in 2026.

## 2. Internal consumption duty on locally produced alcohol and energy drinks (5121)
* **From 13/03/2025 (and all of 2026)** — Decree 56/2025 (2025 budget, OG 11 of 13/03/2025, `law/legiliban_budget2025_decree56.txt`):
  - **Art. 44** (amending DL 133/1933 art. 2, alcohol produced in Lebanon, LBP/L): beer 45,000; arak 60,000; wine 60,000;
    locally produced champagne-style wine (`"lbLocalChampagneStyle"`) 90,000; cognac-type 390,000; whisky < 12 yrs 300,000;
    whisky >= 12 yrs 390,000; other spirits 300,000.
  - **Art. 48**: energy drinks (`nonAlcoholic`, `"energyDrinks"`) LBP 15,000/L.
* **Before 13/03/2025 (01/01/2025–12/03/2025)** — Budget Law 324/2024 **art. 43** (`law/legiliban_budget324_2024_sections.html`):
  beer 2,760; arak 11,500; wine 9,200; locally produced champagne-style 18,400; cognac-type 34,500; whisky < 12 yrs 18,400;
  whisky >= 12 yrs 34,500; other spirits 18,400 LBP/L.

## 3. Excise duty on imported tobacco products (5121)
Law No. 64 of 20/10/2017 **art. 6** ("يفرض لصالح الخزينة رسم على المنتجات المستوردة من التبغ والتنباك والسيجارة الالكترونية"):
* **From 13/03/2025 (and all of 2026)** — Decree 56/2025 **art. 49** (`law/legiliban_budget2025_decree56.txt`):
  - Imported cigarettes & e-cigarettes (`good := .cigarettes`, `imported := some true`): LBP 12,500 per 20 sticks (625 LBP/stick,
    proportional above 20 sticks).
  - Imported shisha / muassel tobacco (`good := .tobaccoOther`, `sub := "shisha"`, `"muassel"`, `"waterpipe"`): LBP 150,000 per kg (`massG`).
  - Imported cigars (`good := .tobaccoOther`, `sub := "cigars"`): 20 % of retail selling price.
* **Before 13/03/2025 (01/01/2025–12/03/2025)** — Budget Law 324/2024 **art. 80** (`law/legiliban_budget324_2024_sections.html`):
  cigarettes LBP 11,500 per 20 sticks (575 LBP/stick); shisha LBP 115,000 per kg; cigars 20 % of retail price.

## 4. Production excise on domestic cement (5121)
**Law No. 64 of 20/10/2017 art. 4** as replaced by **Budget Law No. 324 of 12/02/2024 art. 60**
(`law/legiliban_budget324_2024_sections.html`, sha256 `fd6e7a81...`):
"خلافاً لأي نص آخر يستوفى رسم انتاج على الاسمنت قدره 276.000 ل.ل (مايتان وست وسبعون ألف ليرة لبنانية) عن الطن الواحد":
**LBP 276,000 per tonne** (= **LBP 276 per kg**, `good := .other`, `sub := "cement"`, `imported := some false`, `massG`).
Unchanged in 2025 (Decree 56/2025) and 2026 (Law 40/2026).
**Grade A** (dated primary Arabic statute texts read; 2026 confirmed in primary Law No. 40/2026 `mof_budget2026_law40.pdf`).
-/

namespace LbGlobal
open TaxKernel TaxKernel.Global R5Common

def tva : Vat :=
  { name := "الضريبة على القيمة المضافة", standard := 1100, threshold := 5000000000,
    classOf := fun g => match g with
      | .food | .medicines | .health | .education | .insurance | .financial | .transport | .rent
      | .books | .newspapers | .gas | .diesel | .heatingOil => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

def perLitre (good : Good) (sub : LbSub) (lbp : Int) (st : String) : ExciseRule :=
  { good, sub := sub.text, name := "رسم الاستهلاك الداخلي", perUnitNum := lbp, imported := some false, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
    statute := "Decree 56/2025 (2025 budget) " ++ st }

def perLitrePre (good : Good) (sub : LbSub) (lbp : Int) (st : String) : ExciseRule :=
  { good, sub := sub.text, name := "رسم الاستهلاك الداخلي", perUnitNum := lbp, imported := some false, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
    statute := "Budget Law 324/2024 " ++ st }

/-- Excise rules ordered so Decree 56/2025 (from 2025-03-13, and all 2026) matches first; dated purchases before
2025-03-13 match Budget Law 324/2024 art. 43 (domestic alcohol) and art. 80 (imported tobacco). -/
def lbExcise : List ExciseRule :=
  -- Domestic alcohol & energy drinks: from 2025-03-13 (Decree 56/2025 arts. 44, 48)
  [perLitre .spirits .«arak» 60000 "art. 44 (arak LBP 60,000 a litre)",
   perLitre .spirits .«whisky12» 390000 "art. 44 (whisky 12 years and over LBP 390,000 a litre)",
   perLitre .spirits .«cognac» 390000 "art. 44 (cognac-type LBP 390,000 a litre)",
   perLitre .spirits .«industrialPure» 90000 "art. 44 (pure white industrial alcohol LBP 90,000 a litre)",
   perLitre .spirits .«industrialImpure» 75000 "art. 44 (impure industrial alcohol LBP 75,000 a litre)",
   perLitre .spirits .unstated 300000 "art. 44 (other spirits and whisky under 12 years LBP 300,000 a litre)",
   perLitre .beer .unstated 45000 "art. 44 (beer LBP 45,000 a litre)",
   perLitre .wine .«lbLocalChampagneStyle» 90000 "art. 44 (locally produced champagne-style wine LBP 90,000 a litre)",
   perLitre .wine .unstated 60000 "art. 44 (wine LBP 60,000 a litre)",
   perLitre .nonAlcoholic .«energyDrinks» 15000 "art. 48 (energy drinks LBP 15,000 a litre)",
   -- Domestic alcohol: 2025-01-01 to 2025-03-12 (Budget Law 324/2024 art. 43)
   perLitrePre .spirits .«arak» 11500 "art. 43 (arak LBP 11,500 a litre)",
   perLitrePre .spirits .«whisky12» 34500 "art. 43 (whisky 12 years and over LBP 34,500 a litre)",
   perLitrePre .spirits .«cognac» 34500 "art. 43 (cognac-type LBP 34,500 a litre)",
   perLitrePre .spirits .«industrialPure» 13800 "art. 43 (pure white industrial alcohol LBP 13,800 a litre)",
   perLitrePre .spirits .«industrialImpure» 6900 "art. 43 (impure industrial alcohol LBP 6,900 a litre)",
   perLitrePre .spirits .unstated 18400 "art. 43 (other spirits and whisky under 12 years LBP 18,400 a litre)",
   perLitrePre .beer .unstated 2760 "art. 43 (beer LBP 2,760 a litre)",
   perLitrePre .wine .«lbLocalChampagneStyle» 18400 "art. 43 (locally produced champagne-style wine LBP 18,400 a litre)",
   perLitrePre .wine .unstated 9200 "art. 43 (wine LBP 9,200 a litre)",
   -- Imported cigarettes & e-cigarettes (Law 64/2017 art. 6): from 2025-03-13 LBP 12,500/20 sticks; before LBP 11,500/20 sticks
   { good := .cigarettes, sub := "", name := "رسم التبغ المستورد (السجائر)",
     perUnitNum := 12500, perUnitDen := 20, imported := some true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Decree 56/2025 art. 49: imported cigarettes LBP 12,500 per 20 sticks)" },
   { good := .cigarettes, sub := "", name := "رسم التبغ المستورد (السجائر)",
     perUnitNum := 11500, perUnitDen := 20, imported := some true, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Budget Law 324/2024 art. 80: imported cigarettes LBP 11,500 per 20 sticks)" },
   -- Imported cigars (Law 64/2017 art. 6): 20 % retail (unchanged across 2024-2026)
   { good := .tobaccoOther, sub := LbSub.«cigars».text, name := "رسم التبغ المستورد (السيجار)",
     adValoremBp := 2000, valueBase := .retail, imported := some true,
     statute := "Law 64/2017 art. 6 (Budget Law 324/2024 art. 80 & Decree 56/2025 art. 49: imported cigars 20 % of retail price)" },
   -- Imported shisha / waterpipe tobacco: from 2025-03-13 LBP 150,000/kg; before LBP 115,000/kg
   { good := .tobaccoOther, sub := LbSub.«shisha».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 150000, perKgDen := 1, imported := some true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Decree 56/2025 art. 49: imported shisha/waterpipe tobacco LBP 150,000/kg)" },
   { good := .tobaccoOther, sub := LbSub.«muassel».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 150000, perKgDen := 1, imported := some true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Decree 56/2025 art. 49: imported shisha/waterpipe tobacco LBP 150,000/kg)" },
   { good := .tobaccoOther, sub := LbSub.«waterpipe».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 150000, perKgDen := 1, imported := some true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Decree 56/2025 art. 49: imported shisha/waterpipe tobacco LBP 150,000/kg)" },
   { good := .tobaccoOther, sub := LbSub.«shisha».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 115000, perKgDen := 1, imported := some true, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Budget Law 324/2024 art. 80: imported shisha/waterpipe tobacco LBP 115,000/kg)" },
   { good := .tobaccoOther, sub := LbSub.«muassel».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 115000, perKgDen := 1, imported := some true, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Budget Law 324/2024 art. 80: imported shisha/waterpipe tobacco LBP 115,000/kg)" },
   { good := .tobaccoOther, sub := LbSub.«waterpipe».text, name := "رسم التبغ المستورد (المعسل)",
     perKgNum := 115000, perKgDen := 1, imported := some true, validTo := some (TaxKernel.Global.CalDay.ymd 2025 3 13),
     statute := "Law 64/2017 art. 6 (Budget Law 324/2024 art. 80: imported shisha/waterpipe tobacco LBP 115,000/kg)" },
   -- Domestic cement production excise (Law 64/2017 art. 4, Budget Law 324/2024 art. 60: LBP 276,000/tonne = 276 LBP/kg)
   { good := .other, sub := LbSub.«cement».text, name := "رسم إنتاج الإسمنت",
     perKgNum := 276, perKgDen := 1, imported := some false,
     statute := "Law 64/2017 art. 4 (Budget Law 324/2024 art. 60: LBP 276,000 per tonne = LBP 276/kg; unchanged 2025-2026)" }]

def consumption : Family :=
  { name := "5111 الضريبة على القيمة المضافة, 5121 رسم الاستهلاك الداخلي", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [tva.basketCharge g.consumption "Law 379/2001 art. 25 (11 %, Law 64/2017), 16 (Law 6/2020), 17 (Law 144/2019)"])
      ++ (let turn := if g.company.turnover > 0 then g.company.turnover else isum (g.company.sales.map (·.net))
          if g.entity == .company && !g.company.sales.isEmpty && turn > 5000000000 then
            [tva.businessCharge { g.company with turnover := turn } "Law 379/2001 art. 3 (Budget Law 324/2024 art. 14: threshold > LBP 5 bn) & art. 25 (11 %); deduction of input tax"]
          else [])
      ++ exciseRuleCharges lbExcise g (firstOnly := true) }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then
    ["VAT: food taken as exempt (art. 17(a)-(b) basic foods); processed foods outside that list are taxable at 11 %"] else [])
  ++ (if g.consumption.any (·.good == .transport) then
    ["VAT: transport taken as shared passenger transport (art. 16(6)); other transport services are taxable"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) then
    ["consumption duty: domestic alcohol uses Budget Law 324/2024 art. 43 before 13/03/2025 and Decree 56/2025 art. 44 from 13/03/2025; imported alcohol (customs tariff tables) not computed; lines need quantity in litres"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then
    ["tobacco excise (Law 64/2017 art. 6, Decree 56/2025 art. 49): applies to imported tobacco only (cigarettes by sticks, shisha by massG, cigars 20 % retail); Regie domestic tobacco tariff not modelled"] else [])
  ++ (if g.entity == .company then ["VAT registration threshold (Law 379/2001 art. 3, Budget Law 324/2024 art. 14: LBP 5 bn over 1-4 consecutive quarters): applied on annual turnover (or sales sum if turnover omitted); voluntary registration not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.embedded { good := .clothing, amount := 11100 } == 1100
#guard tva.embedded { good := .electricity, amount := 1110 } == 110
#guard tva.embedded { good := .food, amount := 5000 } == 0
#guard tva.embedded { good := .diesel, amount := 5000 } == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (perLitre .beer .unstated 45000 "").dutyOn { good := .beer, amount := 1000, quantity := 2000 } {} == 90000
#guard (perLitrePre .beer .unstated 2760 "").dutyOn { good := .beer, amount := 1000, quantity := 2000 } {} == 5520
#guard (perLitre .nonAlcoholic .«energyDrinks» 15000 "").dutyOn { good := .nonAlcoholic, amount := 1000, quantity := 500 } {} == 7500
-- Imported tobacco guards: 20 cigarettes (quantity=20000) -> 12,500 LBP (post 13/03/2025) / 11,500 LBP (pre)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ({ good := .cigarettes, perUnitNum := 12500, perUnitDen := 20, imported := some true } : ExciseRule).dutyOn { good := .cigarettes, amount := 200000, quantity := 20000 } { imported := true } == 12500
#guard ({ good := .cigarettes, perUnitNum := 11500, perUnitDen := 20, imported := some true } : ExciseRule).dutyOn { good := .cigarettes, amount := 200000, quantity := 20000 } { imported := true } == 11500
-- Imported shisha 1 kg (massG=1000) -> 150,000 LBP; imported cigars 1,000,000 -> 200,000 LBP
#guard ({ good := .tobaccoOther, sub := "shisha", perKgNum := 150000, perKgDen := 1, imported := some true } : ExciseRule).dutyOn { good := .tobaccoOther, amount := 500000 } { sub := "shisha", massG := 1000, imported := true } == 150000
#guard ({ good := .tobaccoOther, sub := "cigars", adValoremBp := 2000, valueBase := .retail, imported := some true } : ExciseRule).dutyOn { good := .tobaccoOther, amount := 1000000 } { sub := "cigars", imported := true } == 200000

-- Domestic cement production excise guard: 1 tonne (massG = 1,000,000 g) -> LBP 276,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ({ good := .other, sub := "cement", perKgNum := 276, perKgDen := 1, imported := some false } : ExciseRule).dutyOn { good := .other, amount := 10000000 } { sub := "cement", imported := false, massG := 1000000 } == 276000
-- Industrial alcohol guards (Decree 56/2025 art. 44 & Law 324/2024 art. 43)
#guard (perLitre .spirits .«industrialPure» 90000 "").dutyOn { good := .spirits, amount := 1000000, quantity := 1000 } { sub := "industrialPure" } == 90000
#guard (perLitrePre .spirits .«industrialImpure» 6900 "").dutyOn { good := .spirits, amount := 1000000, quantity := 1000 } { sub := "industrialImpure" } == 6900
-- Company VAT threshold guard (threshold = 5 bn): <= 5 bn -> 0; > 5 bn -> 11 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.net { turnover := 5000000000, sales := [{ good := .clothing, net := 5000000000 }] } == 0
#guard tva.net { turnover := 6000000000, sales := [{ good := .clothing, net := 6000000000 }] } == 660000000

end LbGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/legiliban_vat_art25_1082488.html: "25 عودة الى النتائج الضريبة على القيمة المضافة طباعة المادة 25 (عدلت بموجب 64 /2017) تاريخ بدء العمل : 20/10/2017 إن معدل الضريبة هو أحد عشرة بالمئة (11%): يطبق هذا المعدل اعتباراً من بداية", quoted): standard rate 11 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 110,000, and a tax-inclusive price of 1,110,000 holds 110,000
#guard LbGlobal.tva.outputTax [{ good := .other, net := 1000000 }] == 110000
#guard LbGlobal.tva.embedded { good := .other, amount := 1110000 } == 110000
-- B3 statute tests: end

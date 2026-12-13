import RuGlobal.Sub
import RuGlobal.PrintedMatterVat
import RuGlobal.CigarCount
import RuGlobal.PetrolMass
import RuGlobal.DieselMass
import RuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import RuGlobal.FamilyIds

/-!
# RU 2025: Налог на добавленную стоимость (5111); excises not modelled in this pass

Source: PwC Worldwide Tax Summaries, Russian Federation, Corporate - Other taxes, accessed 2022-01-17 (an archived copy; `ru/law/pwc_other_wb2025.html`; PwC no longer publishes the page), checked against Федеральный закон от 12.07.2024 № 176-ФЗ (kremlin.ru, the 1.x model's `fz176_2024_clean.txt`): its amendments to ст. 164 add п. 8 and change п. 4 only; sha256 in `law/SHA256SUMS`.
* VAT 20 % (18 % before 2019); 10 %: some basic foods, children's clothes, medicines, medical goods, printed matter (PwC page reviewed 12 February 2021)
* 176-ФЗ ст. 2 п. 5: "в статье 164: а) в пункте 4 слова \"пунктом 2 или 3\" заменить словами \"пунктом 2, 3 или 8\"; б) дополнить пунктом 8 ..." (5 % / 7 % for simplified-regime taxpayers): п. 2-3 unchanged for 2025
-/

namespace RuGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Налог на добавленную стоимость", standard := 2000, reduced := 1000, threshold := 0,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .medicines | .books | .newspapers => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Налоговый кодекс РФ ст. 164 п. 2 (10 %), п. 3 (20 %); п. 8 (5 % / 7 %, УСН, from 1.1.2025, 176-ФЗ)"

/-- TaxCode145,164(8)-(9),170(2)(8), FZ176of12July2024art2 andart8,
2025 coefficient1. Official held Kremlin text: http://kremlin.ru/acts/bank/50837
Established continuing simplified-regime status/election for the represented period.
Prior/current statutory income already aggregates all relevant regimes and exclusions;
it is distinct from taxable supplies. Ordinary domestic supplies only; no imports,
reverse charge, specialzero transactions, property, transition-month calculation or
input-credit restoration. Effective election and12taxperiodconditions are caller facts. -/
def vatMode (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def vatIncome (g : CanonGlobal) (k : String) : Int := intField (g.raw.getObjValD TaxKernel.K.«company».name) k (-1)
def specialReady (g : CanonGlobal) : Bool :=
  let prior := vatIncome g "vatPriorYearIncome"
  let current := vatIncome g "vatCurrentYearIncome"
  g.year == 2025 && prior >= 0 && current >= 0
  && (g.company.sales ++ g.company.inputs).all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
  && (if vatMode g == "exemptSimplified" then prior <= 60000000 && current <= 60000000 else
      prior > 60000000 &&
      (if vatMode g == "simplified5" then prior <= 250000000 && current <= 250000000 else
       vatMode g == "simplified7" && prior <= 450000000 && current <= 450000000))
def businessCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if vatMode g == "" then [vat.businessCharge g.company vatStatute] else
  if !specialReady g then [] else
  let bp := if vatMode g == "exemptSimplified" then 0 else if vatMode g == "simplified5" then 500 else 700
  let due := isum (g.company.sales.map fun s => divR .down (s.net * bp) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer)
    (statute := "TaxCode145,164(8)-(9),170(2)(8); FZ1762024art2/8:2025 valid exemption/5%/7%, separate statutory income, no input deduction; http://kremlin.ru/acts/bank/50837")]

/-- 2025 fix (builder 5, research reviewer I c2025/ru.json entry 2): акцизы on alcohol and cigarettes. НК РФ ст. 193 п. 1
(ред. от 28.12.2024, legalacts.ru an archived copy 8.8.2025: secondary copy of the official text, B), the 2025 column:
пп. 11 spirits above 18 % 740 руб. per litre of anhydrous ethyl alcohol; пп. 13 wine 113 руб. a litre; пп. 18 beer
0,5-8,6 % 30 руб., пп. 19 above 8,6 % 56 руб. a litre; пп. 23 cigarettes 2 945 руб. per 1 000 + 18 % of the maximum
retail price, at least 4 000 руб. per 1 000 (the purchase price stands for the maximum retail price). Fuels (per
tonne; no statutory density), spirits up to 18 % and other products are not charged. -/
def exciseRules : List ExciseRule :=
  [{ good := .spirits, name := "Акциз (алкогольная продукция свыше 18 %)", perUnitNum := 740, onPureAlcohol := true, minAbvBp := 1800, statute := "НК РФ ст. 193 п. 1 пп. 11: 740 руб. за 1 литр безводного этилового спирта (2025)" },
   { good := .wine, name := "Акциз (вина)", perUnitNum := 113, statute := "НК РФ ст. 193 п. 1 пп. 13: 113 руб. за 1 литр (2025)" },
   { good := .beer, name := "Акциз (пиво)", perUnitNum := 30, minAbvBp := 50, maxAbvBp := 860, statute := "НК РФ ст. 193 п. 1 пп. 18: 30 руб. за 1 литр (0,5-8,6 %, 2025)" },
   { good := .beer, name := "Акциз (пиво)", perUnitNum := 56, minAbvBp := 860, statute := "НК РФ ст. 193 п. 1 пп. 19: 56 руб. за 1 литр (above 8,6 %, 2025)" },
   { good := .cigarettes, name := "Акциз (сигареты)", perUnitNum := 2945, perUnitDen := 1000, adValoremBp := 1800, minNum := 4000, minDen := 1000, statute := "НК РФ ст. 193 п. 1 пп. 23: 2 945 руб. за 1 000 штук + 18 % расчетной стоимости (МРЦ), не менее 4 000 руб. за 1 000 штук (2025)" }]

/-- Code193(1)(16): «игристые вина, включая российское шампанское»;
«с 1 января по 31 декабря 2025 года включительно - 125 рублей за 1 литр».
Official sources, versions, hashes and conditions: owners/RU/SPARKLING_WINE_SOURCE.md.
The subcategory supplies the legal product class, not merely carbonation. -/
def sparklingRule : ExciseRule :=
  { (exciseRules[1]!) with
    name := "Акциз (игристые вина)", sub := RuGlobal.RuSub.«sparkling».text,
    perUnitNum := 125,
    statute := "НК РФ ст.193(1)(16): 125 RUB/litre (2025); 176-ФЗ2(14)(а),8(2); gross consumer component with existing per-record presentation" }

/-- Code193(1)(14.1): «крепленое (ликерное) вино, крепленое вино наливом»;
«с 1 января по 31 декабря 2025 года включительно - 148 рублей за 1 литр».
Sources, versions, hashes and conditions: owners/RU/FORTIFIED_WINE_SOURCE.md.
Explicit fortified-wine product class; beverage volume, not pure-alcohol volume. -/
def fortifiedRule : ExciseRule :=
  { (exciseRules[1]!) with
    name := "Акциз (крепленые вина)", sub := RuGlobal.RuSub.«fortified».text,
    perUnitNum := 148,
    statute := "НК РФ ст.193(1)(14.1): 148 RUB/litre (2025); 176-ФЗ2(14)(а),8(2); gross consumer component with existing per-record presentation" }

def exciseF : Family :=
  { name := "5121 Акцизы (алкоголь, сигареты)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges (fortifiedRule :: sparklingRule :: exciseRules) g (firstOnly := true) ++ RuGlobal.DieselMass.charges g ++ RuGlobal.PetrolMass.charges g ++ RuGlobal.CigarCount.charges g }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Налог на добавленную стоимость", id := some RuGlobal.FamilyIds.fam5111, covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [RuGlobal.PrintedMatterVat.basketCharge vat g vatStatute])
       ++ businessCharges g },
   exciseF]

def absent : List Absent :=
  []

def notes : List String := ["RU 5111: PwC 2021 review (rates of п. 2-3 unchanged in 2025 per 176-ФЗ)", "RU 5111 Налог на добавленную стоимость: back to A (pass 17, 2025 text read)"]

def sparklingNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).any (fun sx => sx.1.good == .wine && RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«sparkling») then
    ["5121 sparkling wine: sub=sparkling states the statutory product class and quantity is millilitres of beverage. A separate specific rate replaces the ordinary wine component. Existing per-record whole-RUB truncation remains; this is not producer/importer monthly settlement, relief, deduction or monitoring-adjustment computation."] else []

def fortifiedNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).any (fun sx => sx.1.good == .wine && RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«fortified») then
    ["5121 fortified wine: sub=fortified supplies the legal fortified (liqueur) wine class; quantity is beverage millilitres. Its specific rate replaces the generic wine component. Existing per-record whole-RUB truncation is retained; producer/importer events, monthly settlement, relief, deductions and monitoring adjustments are not computed."] else []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && vatMode g != "" && !g.company.sales.isEmpty && !specialReady g then
    ["5111 grade C: valid2025 vatRegime and separate statutory prior/current income required; ordinary domestic supplies only; threshold-crossing months or inconsistent eligibility unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (some basic foods only: the 10 % list of п. 2 not read item by item)"] else [])
  ++ (if g.entity == .company && vatMode g == "" then ["exemption of ст. 145 (revenue thresholds) and the 5 % / 7 % simplified-regime rates of п. 8 not modelled: every company line taxed at 20 %"] else [])
  ++ (if !g.consumption.isEmpty && RuGlobal.PrintedMatterVat.delta vat g == 0 then ["ст. 164 itself not read (consultant.ru is script-built); rates from PwC"] else [])
  ++ (if g.consumption.any (fun s => (s.good == .petrol && decide (RuGlobal.PetrolMass.mass g <= 0)) || (s.good == .diesel && decide (RuGlobal.DieselMass.mass g <= 0)) || (s.good == .tobaccoOther && decide (RuGlobal.CigarCount.count g <= 0))) then [if RuGlobal.CigarCount.count g > 0 then "5121 motor fuels lacking priced physical facts and unclassified tobacco remain unpriced" else if RuGlobal.PetrolMass.mass g > 0 then "5121 unclassified or unmeasured motor fuel and tobacco other than cigarettes remain unpriced" else if RuGlobal.DieselMass.mass g > 0 then "5121 petrol and tobacco other than cigarettes not charged; diesel records without measured mass remain unpriced" else "5121 акцизы on fuels (per tonne, НК ст. 193 пп. 36-37; no statutory density) and tobacco other than cigarettes not charged"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then [(if (consumptionX g).any (fun sx => sx.1.good == .wine && RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«fortified») then "5121 alcohol: explicit fortified/sparkling wine classes are separated; spirits up to18percent and cider remain outside the represented categories; cigarette purchase price still stands for maximum retail price" else if (consumptionX g).any (fun sx => sx.1.good == .wine && RuGlobal.RuSub.ofText sx.2.sub == RuGlobal.RuSub.«sparkling») then "5121 акцизы from НК ст. 193 as a secondary copy (B): spirits up to 18 %, fortified wine and cider not separated; explicit sparkling class uses193(1)(16); the purchase price stands for the cigarettes' maximum retail price" else "5121 акцизы from НК ст. 193 as a secondary copy (B): spirits up to 18 %, sparkling and fortified wine, cider not separated; the purchase price stands for the cigarettes' maximum retail price")] else [])
  ++ RuGlobal.DieselMass.notes g
  ++ RuGlobal.PetrolMass.notes g
  ++ RuGlobal.CigarCount.notes g
  ++ RuGlobal.Consumption.sparklingNotes g
  ++ RuGlobal.Consumption.fortifiedNotes g
  ++ RuGlobal.PrintedMatterVat.notes vat g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 11000 } == 1000

-- 2025 fix guards (builder 5): quantities in ml / milli-sticks; 100 l of vodka at 40 % = 40 l anhydrous x 740
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRules[0]!).dutyOn { good := .spirits, amount := 100000, quantity := 100000, abvBp := 4000 } {} == 29600
#guard (exciseRules[1]!).dutyOn { good := .wine, amount := 100000, quantity := 100000, abvBp := 1200 } {} == 11300
#guard (exciseRules[2]!).dutyOn { good := .beer, amount := 100000, quantity := 100000, abvBp := 500 } {} == 3000
#guard (exciseRules[3]!).dutyOn { good := .beer, amount := 100000, quantity := 100000, abvBp := 900 } {} == 5600
-- 1 000 cigarettes for 200 000: 2 945 + 36 000; for 5 000: 2 945 + 900 < 4 000 minimum
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRules[4]!).dutyOn { good := .cigarettes, amount := 200000, quantity := 1000000 } {} == 38945
#guard (exciseRules[4]!).dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 4000

end RuGlobal.Consumption

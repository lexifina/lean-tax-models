import RuGlobal.Consumption
import TaxKernel.Global2
import TaxKernel.WellFormed
import RuGlobal.FamilyIds
import RuGlobal.Sub

/-!
# RU 2026: НДС (5111) (builder 2, y2026 S3)

Research `y2026/research/ru.json` entry 1 (A): НК РФ ст. 164 п. 3 as amended by Федеральный закон от 28.11.2025
№ 425-ФЗ: general rate 20 % -> 22 % from 1. 1. 2026 (FNS page: "Ставка НДС 22% применяется во всех остальных случаях
( п.3 ст. 164 НК РФ )"); 10 % (п. 2) unchanged per the same page (not quoted). The ст. 145 exemption threshold for УСН
payers falls from 60 to 20 млн руб. (not modelled, as in 2025).
-/

namespace RuGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global RuGlobal.Consumption

def vat26 : Vat := { vat with standard := 2200 }

-- provenance: property (well-formedness of the parameter record)
theorem vat26_valid : TaxKernel.Global.Vat.wf vat26 = true := by decide

def vatStatute26 : String :=
  "Налоговый кодекс РФ ст. 164 п. 2 (10 %), п. 3 (22 % from 1.1.2026, 425-ФЗ от 28.11.2025); п. 8 (5 % / 7 %, УСН)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Налог на добавленную стоимость", id := some RuGlobal.FamilyIds.fam5111, covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [RuGlobal.PrintedMatterVat.basketCharge vat26 g vatStatute26])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat26.businessCharge g.company vatStatute26] else []) }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (some basic foods only: the 10 % list of п. 2 not read item by item)"] else [])
  ++ (if g.entity == .company then ["exemption of ст. 145 (2026: revenue up to 20 млн руб. for УСН payers) and the 5 % / 7 % rates of п. 8 not modelled: every company line taxed at 22 %"] else [])
  ++ (if g.consumption.any (fun s => (s.good == .petrol && decide (RuGlobal.PetrolMass.mass g <= 0)) || (s.good == .diesel && decide (RuGlobal.DieselMass.mass g <= 0))) then [if RuGlobal.PetrolMass.mass g > 0 then "5121 unclassified or unmeasured motor fuel and tobacco other than cigarettes remain unpriced" else if RuGlobal.DieselMass.mass g > 0 then "5121 petrol unpriced; diesel records without measured mass remain unpriced (2026)" else "excise on motor fuel (Налоговый кодекс РФ гл. 22): 2026 not modelled (grade C)"] else [])
  ++ RuGlobal.DieselMass.notes g
  ++ RuGlobal.PetrolMass.notes g
  ++ RuGlobal.CigarCount.notes g
  ++ RuGlobal.Consumption.sparklingNotes g
  ++ RuGlobal.Consumption.fortifiedNotes g
  ++ RuGlobal.PrintedMatterVat.notes vat26 g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat26.embedded { good := .clothing, amount := 12200 } == 2200
#guard vat.embedded { good := .clothing, amount := 12200 } == 2033
#guard vat26.embedded { good := .food, amount := 11000 } == 1000

/-! Builder 5 (errata reviewer H4 ru 2): НК РФ ст. 193 п. 1 as amended by 425-ФЗ ст. 2 п. 21, 2026 rates from 1.1.2026:
alcohol over 18 % 824 руб. per litre of pure alcohol (2025: 740), wines 148 руб./л (113), beer 0,5-8,6 % 33 руб./л (30),
over 8,6 % 62 руб./л (56), cigarettes 3 278 руб. per 1 000 + 18 % of the calculated value, at least 4 452 руб. (2 945,
4 000). They replace the 2026 column of the 2024 text (770 / 118 / 31 / 58). -/
def exciseRules26 : List ExciseRule :=
  [{ (exciseRules[0]!) with perUnitNum := 824, statute := "НК РФ ст. 193 п. 1 пп. 11: 824 руб. за 1 литр безводного этилового спирта (2026), 425-ФЗ ст. 2 п. 21 (from 1.1.2026; errata reviewer H4 ru 2, A)" },
   { (exciseRules[1]!) with perUnitNum := 148, statute := "НК РФ ст. 193 п. 1 пп. 13: 148 руб. за 1 литр (2026), 425-ФЗ ст. 2 п. 21 (from 1.1.2026; errata reviewer H4 ru 2, A)" },
   { (exciseRules[2]!) with perUnitNum := 33, statute := "НК РФ ст. 193 п. 1 пп. 18: 33 руб. за 1 литр (0,5-8,6 %, 2026), 425-ФЗ ст. 2 п. 21 (from 1.1.2026; errata reviewer H4 ru 2, A)" },
   { (exciseRules[3]!) with perUnitNum := 62, statute := "НК РФ ст. 193 п. 1 пп. 19: 62 руб. за 1 литр (above 8,6 %, 2026), 425-ФЗ ст. 2 п. 21 (from 1.1.2026; errata reviewer H4 ru 2, A)" },
   { (exciseRules[4]!) with perUnitNum := 3278, minNum := 4452, statute := "НК РФ ст. 193 п. 1 пп. 23: 3 278 руб. за 1 000 штук + 18 %, не менее 4 452 руб. (2026), 425-ФЗ ст. 2 п. 21 (from 1.1.2026; errata reviewer H4 ru 2, A)" }]

/-- Code193(1)(16): «игристые вина, включая российское шампанское»;
«с 1 января по 31 декабря 2026 года включительно - 160 рублей за 1 литр».
Official sources, versions, hashes and conditions: owners/RU/SPARKLING_WINE_SOURCE.md.
The subcategory supplies the legal product class, not merely carbonation. -/
def sparklingRule26 : ExciseRule :=
  { (exciseRules26[1]!) with
    name := "Акциз (игристые вина)", sub := RuGlobal.RuSub.«sparkling».text,
    perUnitNum := 160,
    statute := "НК РФ ст.193(1)(16): 160 RUB/litre (2026); 425-ФЗ2(21)(а),25(3); gross consumer component with existing per-record presentation" }

/-- Code193(1)(14.1): «крепленое (ликерное) вино, крепленое вино наливом»;
«с 1 января по 31 декабря 2026 года включительно - 165 рублей за 1 литр».
Sources, versions, hashes and conditions: owners/RU/FORTIFIED_WINE_SOURCE.md.
Explicit fortified-wine product class; beverage volume, not pure-alcohol volume. -/
def fortifiedRule26 : ExciseRule :=
  { (exciseRules26[1]!) with
    name := "Акциз (крепленые вина)", sub := RuGlobal.RuSub.«fortified».text,
    perUnitNum := 165,
    statute := "НК РФ ст.193(1)(14.1): 165 RUB/litre (2026); 425-ФЗ2(21)(а),25(3); gross consumer component with existing per-record presentation" }

def exciseF26 : Family := { exciseF with run := fun _ g _ => exciseRuleCharges (fortifiedRule26 :: sparklingRule26 :: exciseRules26) g (firstOnly := true) ++ RuGlobal.DieselMass.charges g ++ RuGlobal.PetrolMass.charges g ++ RuGlobal.CigarCount.charges g }

-- 100 l of spirits at 40 %: 40 l a.a. x 824 = 32 960 (2025: 29 600); wine 100 l: 14 800 (11 300); beer 100 l 5 %:
-- 3 300 (3 000), 9 %: 6 200 (5 600); 1 000 cigarettes at 200 000: 3 278 + 36 000 = 39 278 (38 945); at 5 000: min 4 452
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRules26[0]!).dutyOn { good := .spirits, amount := 100000, quantity := 100000, abvBp := 4000 } {} == 32960
#guard (exciseRules[0]!).dutyOn { good := .spirits, amount := 100000, quantity := 100000, abvBp := 4000 } {} == 29600
#guard (exciseRules26[1]!).dutyOn { good := .wine, amount := 100000, quantity := 100000, abvBp := 1200 } {} == 14800
#guard (exciseRules26[2]!).dutyOn { good := .beer, amount := 100000, quantity := 100000, abvBp := 500 } {} == 3300
#guard (exciseRules26[3]!).dutyOn { good := .beer, amount := 100000, quantity := 100000, abvBp := 900 } {} == 6200
#guard (exciseRules26[4]!).dutyOn { good := .cigarettes, amount := 200000, quantity := 1000000 } {} == 39278
#guard (exciseRules26[4]!).dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 4452
#guard (exciseRules[4]!).dutyOn { good := .cigarettes, amount := 5000, quantity := 1000000 } {} == 4000

end RuGlobal.Y2026.Consumption

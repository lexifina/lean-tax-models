import UzGlobal.Pit
import TaxKernel.WellFormed

/-!
# Uzbekistan 2025: profit tax and tax on non-residents' income (1200)

Source: Tax Code, lex.uz text in force 2025-01-01 (ЗРУ-1014 of 24.12.2024 in force 1 January 2025; `lex_tc_ru_on20250101.txt`).
* **art. 337 (1)**: 1 banks 20 %; 2 mobile communication (and polyethylene granules) 20 %; 8 e-commerce 10 %;
  11 "Доходы, в виде дивидендов — 5"; 12 "Остальные налогоплательщики … — 15" (company flags `bank`, `mobile`, `ecommerce`).
* **art. 343 (1)-(2)**, **art. 345 (2)**: dividends received by a resident legal entity are deducted from the general
  profit-tax base (`participationBp = 10000`) and taxed separately at 5 % under art. 337 (1) item 11 (at source for
  domestic dividends, self-assessed for foreign dividends).
* **art. 333**: losses may reduce the profit of the current period "на всю сумму полученного им убытка или на часть" (no cap).
* **art. 353** (non-resident companies): 1 "Дивиденды и проценты — 10"; 6 "Иные доходы … — 20" (royalties and services).
* **art. 382** (non-resident individuals): 1 "Дивиденды и проценты — 10"; 3 "Доходы, полученные по трудовым договорам
  (контрактам) и договорам гражданско-правового характера, другие доходы, не указанные в пунктах 1 и 2 — 12".
-/

namespace UzGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- The 2025 rate by the company's flags (sector), else the general rate (art. 337 as amended by ЗРУ-1014). -/
def rateOf (co : Company) : Int :=
  if co.flags.contains "bank" then 2000
  else if co.flags.contains "mobile" then 2000
  else if co.flags.contains "ecommerce" then 1000
  else 1500

def cit (co : Company) : CorpRegime :=
  { name := "Налог на прибыль",
    sched := Schedule.flat (rateOf co),
    participationBp := 10000,
    participationMinBp := 0 }

def citStatute : String := "Налоговый кодекс ст. 337 (ЗРУ-1014: банки 20 %, мобильная связь 20 %, электронная торговля 10 %, остальные 15 %); ст. 333; ст. 343 (вычет дивидендов из общей базы)"

def divStatute : String := "Налоговый кодекс ст. 337 ч. 1 п. 11 (доходы в виде дивидендов 5 %), ст. 343 ч. 1-2, ст. 345 ч. 2"

def divCharges (co : Company) (st : String) : List Charge :=
  if co.dividendsReceived ≤ 0 then [] else
    [charge .cit "Налог на прибыль с дивидендов (5 %)" (pos co.dividendsReceived) id
      (fun b => divR .down (500 * b) BP) (event := "dividends received") (statute := st)]

def wht : Wht :=
  { name := "Налог на доходы нерезидентов", rules := [
      { kind := .dividend, toCompany := some false, rateBp := 1000, statute := "ст. 382 п. 1 (дивиденды и проценты физлиц-нерезидентов 10 %)" },
      { kind := .interest, toCompany := some false, rateBp := 1000, statute := "ст. 382 п. 1 (дивиденды и проценты физлиц-нерезидентов 10 %)" },
      { kind := .royalty, toCompany := some false, rateBp := 1200, statute := "ст. 382 п. 3 (иные доходы физлиц-нерезидентов 12 %)" },
      { kind := .services, toCompany := some false, rateBp := 1200, statute := "ст. 382 п. 3 (доходы физлиц-нерезидентов по договорам ГПХ и трудовым договорам 12 %)" },
      { kind := .dividend, rateBp := 1000, statute := "ст. 353 п. 1 (дивиденды и проценты 10 %)" },
      { kind := .interest, rateBp := 1000, statute := "ст. 353 п. 1 (10 %)" },
      { kind := .royalty, rateBp := 2000, statute := "ст. 353 п. 6 (иные доходы 20 %)" },
      { kind := .services, rateBp := 2000, statute := "ст. 353 п. 6 (иные доходы 20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(cit g.company).citCharge g.company citStatute]
       ++ divCharges g.company divStatute
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 150000
#guard (cit { profit := 1000000, flags := ["bank"] }).citTax { profit := 1000000 } == 200000
#guard (cit { profit := 1000000, flags := ["ecommerce"] }).citTax { profit := 1000000 } == 100000
#guard (cit { profit := 1200000, dividendsReceived := 200000 }).citTax { profit := 1200000, dividendsReceived := 200000 } == 150000
#guard (divCharges { profit := 1200000, dividendsReceived := 200000 } divStatute).map (·.due) == [10000]
#guard wht.amount { kind := .royalty, amount := 1000 } == 200
#guard wht.amount { kind := .royalty, amount := 1000, toCompany := false } == 120

end UzGlobal.Corporate

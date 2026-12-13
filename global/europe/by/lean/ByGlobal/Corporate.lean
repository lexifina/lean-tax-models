import ByGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# BY 2025 & 2026: Налог на прибыль (1200) and withholding on payments abroad

Sources:
* 2025: Налоговый кодекс Республики Беларусь, Особенная часть, pravo.by via Internet Archive 2025-06-14 (`europe/by/law/pravo_tc_sp_wb20250614.txt`, SHA256 `422106e8c25bb21884c65bd4d2c53c17381f745ba519398a878393ba5e801ed7`).
* 2026: Налоговый кодекс Республики Беларусь, Особенная часть, pravo.by saved 2026-11-20 (`world/B05-former-ussr/by/law/pravo_tc_sp_20261120.txt`, SHA256 `ec31dbe3f0f35eb1df4e56ec03951982ff1470afef672dc9b8924de6d212799f`).
* ст. 184 п. 1 ч. 1: "Ставка налога на прибыль устанавливается в размере двадцать (20) процентов, если иное не определено настоящей статьей и (или) Президентом Республики Беларусь."
* ст. 184 п. 1 ч. 2: "Ставка налога на прибыль устанавливается в размере двадцать пять (25) процентов для белорусской организации без учета филиалов, для каждого филиала белорусской организации, для каждого постоянного представительства иностранной организации, у которых по итогам отчетного периода нарастающим итогом с начала налогового периода налоговая база налога на прибыль превышает 25 000 000 белорусских рублей."
* ст. 186 п. 1: сумма налога на прибыль исчисляется как произведение налоговой базы (за вычетом освобождаемой прибыли и переносимых убытков по ст. 183) и налоговой ставки.
* ст. 192 п. 1: "1.3. десять (10) процентов – по доходам, указанным в подпункте 1.2 пункта 1 статьи 189" (долговые обязательства); "1.4. двадцать пять (25) процентов – по доходам, указанным в подпункте 1.4" (дивиденды); "1.5. пятнадцать (15) процентов – по другим доходам" (роялти, ст. 189 п. 1.3; услуги, ст. 189 п. 1.12).
* ст. 197 п. 1 пп. 1.6, ст. 214 п. 1, ст. 216 п. 1: услуги физических лиц – нерезидентов (2025: 13 %; 2026 в `ByGlobal.Y2026.Corporate`).
-/

namespace ByGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Налог на прибыль", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citHigh : CorpRegime :=
  { name := "Налог на прибыль", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem citHigh_valid : TaxKernel.Global.CorpRegime.wf citHigh = true := by decide

def citHighThreshold : Int := 25000000

def citChargeOf (co : Company) : Charge :=
  if cit.taxableProfit co > citHighThreshold then
    citHigh.citCharge co "Налоговый кодекс ст. 184 п. 1 ч. 2, ст. 186 п. 1 (25 % при налоговой базе свыше 25 000 000 BYN)"
  else
    cit.citCharge co "Налоговый кодекс ст. 184 п. 1 (20 %)"

def wht : Wht :=
  { name := "Налог на доходы иностранных организаций", rules := [
    { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "НК ст. 192 п. 1.3 (ст. 189 п. 1.2): 10 %" },
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 2500, statute := "НК ст. 192 п. 1.4 (ст. 189 п. 1.4): 25 %" },
    { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "НК ст. 192 п. 1.5 (ст. 189 п. 1.3): 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def p9wht2 : Wht :=
  { name := "Налог на доходы иностранных организаций (услуги)", rules := [
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 1500, statute := "НК ст. 189 п. 1 пп. 1.12, ст. 192 п. 1 пп. 1.5: 15 % on consulting, accounting, audit, marketing, legal, engineering, management and other listed services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p9wht2_valid : TaxKernel.Global.Wht.wf p9wht2 = true := by decide

def p10whti : Wht :=
  { name := "Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам)", rules := [
    { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 1300, statute := "НК ст. 197 п. 1 пп. 1.6, ст. 214 п. 1, ст. 216 п. 1: remuneration for services received from a Belarusian organisation is Belarusian-source income; the organisation withholds 13 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p10whti_valid : TaxKernel.Global.Wht.wf p10whti = true := by decide

/-- Tax Code (Special Part) art. 172 (2026 text, pravo.by copy 11.12.2026, `by/law/nk_osob_pravo_20261211.txt`):
debt to a founder or participant holding "не менее чем 20 процентами" (at least 20 %) is controlled (п. 2.1); the limit
applies when controlled debt is "в три и более раза (... подакцизные товары, – более, чем в один раз)" equity (п. 1);
K = (Кз / Ск) / 3, or Кз / Ск for producers of excisable goods (п. 2.4); interest is deducted only up to interest / K
(п. 3); with equity at or below zero nothing is deducted (п. 1). The lender's share decides only whether the debt is
controlled; it is not a factor of K. Not modelled: the п. 4 exclusion (banks, insurers, lessors with rent above 50 %),
the service-cost part of п. 2.3, the bank-lender exclusion of п. 2.1. company.profit is after company.interestExpense;
the excess is added back. Inputs on company: byLenderOwnershipPct (>= 20), debt (controlled debt), equity,
byExcisableProducer. 2026. -/
def byControlledDebtAddBack (g : CanonGlobal) : Int :=
  if g.year != 2026 then 0 else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let ie := pos (TaxKernel.K.«interestExpense».int co)
  let share := TaxKernel.K.«byLenderOwnershipPct».int co
  let debt := pos (TaxKernel.K.«debt».int co)
  if ie == 0 || share < 20 || debt == 0 then 0 else
  let eq := TaxKernel.K.«equity».int co
  if eq <= 0 then ie else
  let mult : Int := if TaxKernel.K.«byExcisableProducer».bool co then 1 else 3
  let cap := eq * 100 * mult  -- K = debt * 100 / cap = (Кз / Ск) / mult
  if debt * 100 <= cap then 0 else
  pos (ie - divR .down (ie * cap) (debt * 100))

/-- Exact-value tests of art. 172 (2026). Case A: lender holds exactly 20 % ("не менее чем 20 процентами" makes it
controlled), equity 987 654, controlled debt 4 444 443 (4.5 x equity), interest 123 456, ordinary producer:
K = (4 444 443 / 987 654) / 3 = 1.5; limit = 123 456 / 1.5 = 82 304; add-back 123 456 - 82 304 = 41 152.
Case B: same with lender at 19 %: not controlled, add-back 0. Case C: excisable producer, debt 1 481 481 (1.5 x
equity), interest 123 456: K = 1.5, add-back 41 152. Case D: ordinary producer, debt exactly 3 x equity (2 962 962):
K = 1, limit = interest, add-back 0. -/
def ctlG (share debt : Int) (exc : Bool) : CanonGlobal :=
  { id := "t", year := 2026, entity := .company, household := { id := "t" },
    raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("interestExpense", (123456 : Int)), ("byLenderOwnershipPct", share),
      ("debt", debt), ("equity", (987654 : Int)), ("byExcisableProducer", exc)])] }
-- provenance: statute (НК особенная часть ст. 172 п. 1, пп. 2.1, 2.4, п. 3; 2026 text; arithmetic above)
#guard byControlledDebtAddBack (ctlG 20 4444443 false) == 41152
-- provenance: statute (НК ст. 172 пп. 2.1: below 20 % the debt is not controlled)
#guard byControlledDebtAddBack (ctlG 19 4444443 false) == 0
-- provenance: statute (НК ст. 172 пп. 2.4: K = Кз / Ск for producers of excisable goods)
#guard byControlledDebtAddBack (ctlG 55 1481481 true) == 41152
-- provenance: statute (НК ст. 172 п. 1, п. 3: at 3 x equity K = 1, the limit equals the interest)
#guard byControlledDebtAddBack (ctlG 100 2962962 false) == 0

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Налог на прибыль", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [citChargeOf { g.company with profit := g.company.profit + byControlledDebtAddBack g }] else [])
       ++ (if g.entity == .company then wht.charges g.company else []) },
   { name := "1200 Налог на доходы иностранных организаций (услуги) (pass 9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p9wht2.charges g.company else []) },
   { name := "1200 Подоходный налог с физических лиц (налоговый агент: услуги нерезидентам) (pass 10)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p10whti.charges g.company else []) }]

def absent : List Absent := []

def notes : List String := ["BY 1200: pravo.by via Internet Archive 2025-06-14 & 2026-11-20 consolidation (20 %; 25 % above 25 000 000 BYN)", "BY 1200 withholding pass 9 (services; companies): pravo.by (`by/law/pravo_tc_sp_wb20250614.txt`) (grade A)", "BY 1200 withholding pass 10 (services; individuals): pravo.by (`by/law/pravo_tc_sp_wb20250614.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation / thin capitalisation (НК ст. 171-1 controlled debt) not modelled"] else [])
  ++ (if g.entity == .company then ["special sector CIT rates (ст. 184 п. 2–5, 9–12: tech parks 10 %, banks/insurers 25 %, microfinance/mobile telecoms 30 %, HTP tokens 9 %), branch-by-branch threshold splitting, CFC and transfer pricing not modelled"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && p.toCompany) then ["1200 withholding: services are taken as one of the kinds listed in ст. 189 п. 1 пп. 1.12 (other services to unrelated parties bear none)"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && !p.toCompany) then ["1200 withholding: a non-resident individual is taken as acting outside an individual-entrepreneur registration in Belarus (13 %, not the 20 % / 30 % of ст. 214 п. 3)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citChargeOf { profit := 100000, turnover := 10000000 }).due == 20000
#guard (citChargeOf { profit := 25000000, turnover := 50000000 }).due == 5000000
#guard (citChargeOf { profit := 25000004, turnover := 50000000 }).due == 6250001
#guard (citChargeOf { profit := 30000000, turnover := 50000000 }).due == 7500000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p9wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p10whti.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 13000

end ByGlobal.Corporate

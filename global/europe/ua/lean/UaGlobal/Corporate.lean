import UaGlobal.Pit

/-!
# UA 2025: Податок на прибуток підприємств (1200) and withholding on payments abroad

Source: Податковий кодекс України, zakon.rada.gov.ua via copy of 2025-06-20.
* п. 136.1: "Базова (основна) ставка податку становить 18 відсотків"
* п.п. 141.4.2: income of a non-resident is taxed at source "15 відсотків (крім доходів, зазначених у підпунктах 141.4.4-141.4.5 ...)"


## 1200 Податок на доходи нерезидентів (послуги): services
Official Tax Code editions 15.06.2025 and 17.09.2026, arts. 141.4.1(г),(к), 141.4.2:
ordinary service consideration is excluded; engineering remains at "15 відсотків".
Held sources, hashes and quotations
The payment flag uaEngineering declares engineering within art. 14.1.85.
-/

namespace UaGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Податок на прибуток підприємств",   sched := Schedule.flat 1800 }

def wht : Wht :=
  { name := "Податок з доходів нерезидентів", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ПКУ п.п. 141.4.2: 15 відсотків" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ПКУ п.п. 141.4.2: 15 відсотків" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ПКУ п.п. 141.4.2: 15 відсотків" }] }

def citStatute : String := "Податковий кодекс п. 136.1 (18 %)"

/-- Податковий кодекс України п. 141.4.1-141.4.2 -/
def p8wht2 : Wht :=
  { name := "Податок на доходи нерезидентів (послуги)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Податковий кодекс п. 141.4.2: 15 % on Ukrainian-source income of non-residents including engineering services" }] }

/-- ПКУ 141.4.1(к): "крім доходів у вигляді виручки ... наданих послуг".
Ordinary service consideration is outside the enumerated nonresident income. -/
def ordinaryServiceWht : Wht :=
  { name := "Податок на доходи нерезидентів (послуги)", rules := [
    WhtRule.zero .services "ПКУ 141.4.1(к): ordinary service consideration excluded" ] }

/-- ПКУ 141.4.1(г), 14.1.85 and 141.4.2: engineering is a separate listed category.
The shared family applies these unchanged provisions in 2025 and 2026. -/
def serviceCharges (g : CanonGlobal) : List Charge :=
  let raw := arrField (g.raw.getObjValD "company") "paymentsAbroad"
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind != .services then none else
    let engineering := boolField (raw.toList.getD i Lean.Json.null) "uaEngineering"
    some ((if engineering then p8wht2 else ordinaryServiceWht).chargeOf p i)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Податок на прибуток підприємств", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else [])
       ++ (if g.entity == .company then wht.charges g.company else []) },
   { name := "1200 Податок на доходи нерезидентів (послуги) (8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then serviceCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["UA 1200: zakon.rada.gov.ua via copy of 2025-06-20", "UA 1200 withholding (services): 2025-06-24"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 service payments: ordinary consideration excluded under 141.4.1(к); uaEngineering declares art.14.1.85 engineering; other listed service categories and recipient PE attribution not modelled"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 18000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 180000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard ordinaryServiceWht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 15000

end UaGlobal.Corporate

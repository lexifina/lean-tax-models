import UaGlobal.Pit

/-!
# UA 2025: Податок на прибуток підприємств (1200) and withholding on payments abroad

Source: Податковий кодекс України, zakon.rada.gov.ua via copy of 2025-06-20.
* п. 136.1: "Базова (основна) ставка податку становить 18 відсотків"
* п.п. 141.4.2: income of a non-resident is taxed at source "15 відсотків (крім доходів, зазначених у підпунктах 141.4.4-141.4.5 ...)"


## 1200 Податок на доходи нерезидентів (послуги): services
Official Tax Code editions 2025-06-15 and 2026-09-17:
https://zakon.rada.gov.ua/laws/show/2755-17 (2025) and /print (2026).
Held sources.
SHA256: 9950e86de81a49934f44b7579d0bf6b3dc81c9ad19ba3bc5700e53071afc13ee (2025);
8fc1b348c24f3d4bae70b11c588a4b1a5ef3f73dcf62ff008c03e73fcc77696b (2026).
* 141.4.1(к): "крім доходів у вигляді виручки або інших видів компенсації вартості
  товарів, виконаних робіт, наданих послуг" excludes ordinary service revenue.
* 141.4.1(г): "фрахт та доходи від інжинірингу" lists engineering income;
  141.4.2: "15 відсотків" on listed income, subject to the treaty and PE provisions.
* 14.1.85 defines engineering, including "розроблення технічної документації".
For corporate recipients, generic services mean ordinary service consideration;
uaEngineering on the payment declares the statutory engineering classification.
Other listed service categories and income received through a Ukrainian PE require
separate classification; treaty relief is applied by the composer.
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

/-- ПКУ 141.4.1(к), both editions: ordinary corporate service revenue is excluded. -/
def ordinaryServices : Wht :=
  { name := "Податок на доходи нерезидентів (послуги)", rules :=
      [WhtRule.zero .services "ПКУ 141.4.1(к): крім доходів у вигляді виручки або інших видів компенсації вартості товарів, виконаних робіт, наданих послуг" (some true)] }

/-- ПКУ 14.1.85 / 141.4.1(г): engineering is a stated payment classification. -/
def serviceCharges (g : CanonGlobal) : List Charge :=
  let cj := match g.raw.getObjVal? "company" with | .ok c => c | .error _ => Lean.Json.null
  let rawPayments := (arrField cj "paymentsAbroad").toList
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let pj := rawPayments.getD i Lean.Json.null
    let engineering := match pj.getObjVal? "uaEngineering" with
      | .ok (.bool b) => b
      | _ => false
    let rule := if p.toCompany && p.kind == .services && !engineering then ordinaryServices else p8wht2
    rule.chargeOf p i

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
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: corporate services mean ordinary consideration under 141.4.1(к); uaEngineering declares engineering under 14.1.85. Other listed service categories, PE income and individual recipients require separate classification"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 18000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 180000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 15000

end UaGlobal.Corporate

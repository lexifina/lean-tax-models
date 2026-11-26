import MeGlobal.Pit

/-!
# ME 2025: Porez na dobit pravnih lica (1200) and withholding on payments abroad

Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Taxes on corporate income, accessed 2025-05-27 (archived copy); Corporate - Withholding taxes, accessed 2025-07-14 (archived copy).
* CIT: profit ≤ EUR 100 000: 9 %; 100 000-1 500 000: EUR 9 000 + 12 % of the excess; above: EUR 177 000 + 15 % of the excess (PwC page reviewed 25 March 2025)
* WHT 15 %: dividends, interest, royalties and other listed income; 30 % to entities in listed tax havens


## 1200 Porez po odbitku (usluge): services
Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Withholding taxes, accessed 2025-07-14 (archived copy).
* withholding at 15 % covers dividends, interest, royalties and, among services, consulting, market research and audit fees paid to non-residents


## 1200 services of non-resident individuals
Source: PwC Worldwide Tax Summaries, Montenegro, its page on taxes on personal income (individuals), copy of 2025-03-22, facts only.
* Zakon o porezu na dohodak fizičkih lica (PwC 2025: non-residents are taxed on income of a fixed base or permanent establishment in Montenegro and on royalties, interest and rent of property there): a fee for services paid to a non-resident individual who has no fixed base there is not taxed (cited 0 rule)


## 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 28-29), A (incomplete)
Source: Službeni list Crne Gore, Zakon o porezu na dobit pravnih lica čl. 28 (progressive rates, from 1.1.2022) and čl. 29 (as amended by 125/2023, from 1.1.2024), acts as published read from lexifina/montenegro-law (commits 4a9ce0906, 8c5a5042a).
* čl. 28: 9 % on profit up to 100 000 EUR, 12 % from 100 000 to 1 500 000, 15 % above
* čl. 29 (125/2023): 15 % withheld from non-residents on dividends, interest, royalties, rents and fees for consulting, audit or market studies; 30 % for listed low-tax territories


National company services withholding, 2025 and 2026: ordinary gross remuneration at payment under čl. 29(1)(2), (4); the actual service is classified under čl. 29b(4)–(6). An unclassified service has no computed charge. National law before treaty relief.

National company rent withholding, 2025 and 2026, before treaty relief: čl. 29(1)(2) ‘naknada za zakup pokretne i nepokretne imovine ... nerezidentnom pravnom licu’; čl. 29(4) ‘u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda’. Distinct from a resident individual's rental expense deduction and from a nonresident branch's profit.
-/

namespace MeGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Porez na dobit pravnih lica",   sched := Schedule.ofList [(0, 900), (100000, 1200), (1500000, 1500)] }

def wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica: 15 % (statute read)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (statute read)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (statute read)" }] }

def citStatute : String := "Zakon o porezu na dobit pravnih lica (progressive 9 % / 12 % / 15 %)"

/-- Zakon o porezu na dobit pravnih lica (porez po odbitku) -/
def p9wht2 : Wht :=
  { name := "Porez po odbitku (usluge)", rules := [
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica čl. 29(1)(2), 29(4), 29b(4)–(6): consulting, market financial audit; po stopi od 15% na osnovicu koju čini iznos bruto prihoda" },   -- p18 services to individuals: cited 0 (no fixed base)
    { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 0, statute := "Zakon o porezu na dohodak fizičkih lica: services of a non-resident individual without a fixed base or permanent place of business are not taxed (cited 0)" }] }

def excludedService : Wht :=
  { name := p9wht2.name, rules := [WhtRule.zero .services
      "Zakon o porezu na dobit pravnih lica čl. 29(1)(2), 29b(4): solely teaching or engineering or architectural written plans for action; no separate licence or other listed remuneration" (some true)] }

def serviceCharges (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let records := arrField company "paymentsAbroad"
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    if payment.kind != .services then none else
    if !payment.toCompany then some (p9wht2.chargeOf payment index) else
    let record := records[index]?.getD Lean.Json.null
    if boolField record "lowTax" || boolField record "nonCooperative" || boolField record "meRecipientPEIncome" then none else
    match strField record "serviceCategory" with
    | "consulting" | "marketResearch" | "financialAudit" => some (p9wht2.chargeOf payment index)
    | "teachingOnly" | "engineeringPlansOnly" | "architecturePlansOnly" => some (excludedService.chargeOf payment index)
    | _ => none

def rentWithholding : Wht :=
  { name := wht.name, rules := [
    { kind := .rent, toCompany := some true, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica čl. 4(6), 29(1)(2), (4): zakup pokretne i nepokretne imovine; u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda" }] }

def corporatePaymentCharges (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? "company").toOption.getD Lean.Json.null
  let records := arrField company "paymentsAbroad"
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let other := wht.chargeOf payment index
    if payment.kind != .rent || !payment.toCompany || payment.amount ≤ 0 then other else
    let record := records[index]?.getD Lean.Json.null
    let field := fun name => (record.getObjVal? name).toOption
    let clear := fun name => (field name).isNone || field name == some (.bool false)
    let source := field "sourceCountry"
    let state := field "recipientState"
    let stateCode := strField record "recipientState"
    if (field "toCompany").isSome && field "toCompany" != some (.bool true) then other else
    if source.isSome && strField record "sourceCountry" != "ME" then other else
    if !clear "meRecipientPEIncome" || !clear "lowTax" || !clear "nonCooperative" then other else
    if state.isSome && (stateCode.length != 2 || !stateCode.toList.all (fun ch => decide ('A' ≤ ch ∧ ch ≤ 'Z')) ||
        stateCode == "ME" || stateCode == "XX" || field "lowTax" != some (.bool false) || field "nonCooperative" != some (.bool false)) then other else
    rentWithholding.chargeOf payment index

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Porez na dobit pravnih lica", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else [])
       ++ (if g.entity == .company then corporatePaymentCharges g else []) },
   { name := "1200 Porez po odbitku (usluge) (9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then serviceCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["ME 1200: PwC, last reviewed 25 March 2025", "ME 1200 withholding (services; companies): 2025-07-14", "ME 1200 services of non-resident individuals not taxed without a fixed base (PwC 2025-03-22)", "ME: 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 28-29), A"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services && !p.toCompany) then ["1200 withholding: services of a non-resident individual booked at a cited 0 (no fixed base or permanent place of business taken)"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 9000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 117000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p9wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p9wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard (p9wht2.ruleFor { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 }).isSome

end MeGlobal.Corporate

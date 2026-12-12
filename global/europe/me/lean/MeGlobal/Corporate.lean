import MeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ME 2025: Porez na dobit pravnih lica (1200) and withholding on payments abroad

Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Taxes on corporate income, accessed 2025-05-27 (an archived copy; `me/law/pwc_cit_wb2025.html`); Corporate - Withholding taxes, accessed 2025-07-14 (an archived copy; `me/law/pwc_wht_wb2025.html`); sha256 in `law/SHA256SUMS`.
* CIT: profit ≤ EUR 100 000: 9 %; 100 000-1 500 000: EUR 9 000 + 12 % of the excess; above: EUR 177 000 + 15 % of the excess (PwC page reviewed 25 March 2025)
* WHT 15 %: dividends, interest, royalties and other listed income; 30 % to entities in listed tax havens


## 1200 Porez po odbitku (usluge): services (pass 9, grade B)
Source: PwC Worldwide Tax Summaries, Montenegro, Corporate - Withholding taxes, accessed 2025-07-14 (an archived copy; `law/pwc_wht_wb2025.txt`).
* withholding at 15 % covers dividends, interest, royalties and, among services, consulting, market research and audit fees paid to non-residents


## 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 28-29), A (gap pass, grade C)
Source: Službeni list Crne Gore, Zakon o porezu na dobit pravnih lica čl. 28 (progressive rates, from 1.1.2022) and čl. 29 (as amended by 125/2023, from 1.1.2024), acts as published read from lexifina/montenegro-law (commits 4a9ce0906, 8c5a5042a).
* čl. 28: 9 % on profit up to 100 000 EUR, 12 % from 100 000 to 1 500 000, 15 % above
* čl. 29 (125/2023): 15 % withheld from non-residents on dividends, interest, royalties, rents and fees for consulting, audit or market studies; 30 % for listed low-tax territories


National company services withholding, 2025 and 2026: ordinary gross remuneration at payment under čl. 29(1)(2), (4); the actual service is classified under čl. 29b(4)–(6). An unclassified service has no computed charge. National law before treaty relief.

National company rent withholding, 2025 and 2026, before treaty relief: čl. 29(1)(2) ‘naknada za zakup pokretne i nepokretne imovine ... nerezidentnom pravnom licu’; čl. 29(4) ‘u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda’. Distinct from a resident individual's rental expense deduction and from a nonresident branch's profit.
National corporate service withholding, 2025 and 2026: čl. 29b(4) “usluge posredovanja i zastupanja, kao i usluge korišćenja raznih baza podataka”. Pure service fees only; see owners/ME/SERVICE_EXCLUSIONS.md.
National commercial programme fees, 2025 and 2026: čl. 29(3) “izvođenja estradnog, zabavnog, umjetničkog, sportskog ili sličnog programa u Crnoj Gori”; (4) “po stopi od 15% na osnovicu koju čini iznos bruto prihoda”. Physical venue, not payer residence. See owners/ME/PROGRAMMES.md for scope.
Personal non-wage sport fee, both years, ZPDFL čl. 37j: “standardni rashodi u visini 30% ... osim sportisti amateru ... 90%”; čl. 50b(1) “pri svakoj isplati prihoda ... primjenom stope od 15% na oporezivi prihod”; see owners/ME/PERSONAL_SPORT.md.
Personal occasional independent work, national payer collection: ZPDFL čl. 4(2), 16, 20(2), 48a(1); Sl. list CG 88/24 (2025) and 160/25 (2026). Unclassified services have no assessed personal withholding. See owners/ME/OCCASIONAL_WORK.md.
-/

namespace MeGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Porez na dobit pravnih lica",   sched := Schedule.ofList [(0, 900), (100000, 1200), (1500000, 1500)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica: 15 % (statute read, gap pass)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (statute read, gap pass)" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "15 % (statute read, gap pass)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citStatute : String := "Zakon o porezu na dobit pravnih lica (progressive 9 % / 12 % / 15 %)"

/-- Zakon o porezu na dobit pravnih lica (porez po odbitku) -/
def p9wht2 : Wht :=
  { name := "Porez po odbitku (usluge)", rules := [
    { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica čl. 29(1)(2), 29(4), 29b(4)–(6): consulting, market research or financial audit; po stopi od 15% na osnovicu koju čini iznos bruto prihoda" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p9wht2_valid : TaxKernel.Global.Wht.wf p9wht2 = true := by decide

def excludedService : Wht :=
  { name := p9wht2.name, rules := [WhtRule.zero .services
      "Zakon o porezu na dobit pravnih lica čl. 29(1)(2), 29b(4): solely teaching or engineering or architectural written plans for action; no separate licence or other listed remuneration" (some true)] }

-- provenance: property (well-formedness of the parameter record)
theorem excludedService_valid : TaxKernel.Global.Wht.wf excludedService = true := by decide

def excludedAgencyService : Wht :=
  { name := p9wht2.name, rules := [WhtRule.zero .services
      "Zakon o porezu na dobit pravnih lica čl. 29(1)(2), 29b(4): usluge posredovanja i zastupanja, kao i usluge korišćenja raznih baza podataka; no separately chargeable service or right" (some true)] }

-- provenance: property (well-formedness of the parameter record)
theorem excludedAgencyService_valid : TaxKernel.Global.Wht.wf excludedAgencyService = true := by decide

def programmeWithholding (domestic : Bool) : Wht :=
  { name := p9wht2.name, rules := [if domestic then
      { kind := .services, toCompany := some true, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica čl. 29(3), (4): izvođenja estradnog, zabavnog, umjetničkog, sportskog ili sličnog programa u Crnoj Gori; po stopi od 15% na osnovicu koju čini iznos bruto prihoda" }
    else WhtRule.zero .services "Zakon o porezu na dobit pravnih lica čl. 4(6), 29(3): izvođenja ... programa u Crnoj Gori; payment solely for a programme performed entirely outside Montenegro" (some true)] }

def programmeVenueInME (record : Lean.Json) (corporate : Bool := true) : Option Bool :=
  let field := fun name => (record.getObjVal? name).toOption
  let code := fun (name : String) => strField record name
  let valid := fun (state : String) => state.length == 2 && state.toList.all (fun ch => decide ('A' ≤ ch ∧ ch ≤ 'Z')) && state != "XX" && state != "ZZ"
  if field "toCompany" != some (.bool corporate) then none else
  if (field "recipientState").isSome && (!valid (code "recipientState") || code "recipientState" == "ME") then none else
  let source := code "sourceCountry"
  if (field "sourceCountry").isSome && !valid source then none else
  match code "programmeVenue" with
  | "entirelyInME" => if source == "" || source == "ME" then some true else none
  | "entirelyOutsideME" => if source == "ME" then none else some false
  | _ => none

def personalSportAdvance (record : Lean.Json) (payment : Payment) (index : Nat) : Option Charge := do
  if programmeVenueInME record false != some true || payment.amount ≤ 0 then none else
  let details ← (record.getObjVal? TaxKernel.K.«mePersonalSport».name).toOption
  let fields ← details.getObj?.toOption
  if fields.size != 2 then none else
  let participant := TaxKernel.K.«participant».str details
  if participant != "professionalAthlete" && participant != "amateurAthlete" then none else
  let expense ← (details.getObjVal? TaxKernel.K.«expenses».name).toOption
  let (netTenths, basisText) ← if expense == .str "undocumented" then
      if participant == "amateurAthlete" then some (payment.amount, "sportisti amateru ... 90% ostvarenih prihoda")
      else some (payment.amount * 7, "standardni rashodi u visini 30% ostvarenih prihoda")
    else do
      let documented ← expense.getInt?.toOption
      if documented < 0 || documented > payment.amount then none else
      some ((payment.amount - documented) * 10, "stvarni troškovi ... pod uslovom da su dokumentovani")
  let due := Rule.unitDown.ofTicks (150 * netTenths)
  let result := flatCharge .pit "Akontacija poreza na prihode od sportske djelatnosti" due
    (event := s!"payment {index + 1} (services)") (bearer := .withheld) (base := payment.amount)
    (statute := "ZPDFL čl. 4(2), 37i, 37j, 37k, 50b(1): koji nemaju karakter zarade; " ++ basisText ++ "; pri svakoj isplati prihoda ... primjenom stope od 15% na oporezivi prihod")
  some { result with relieved := netTenths / 10 }

def occasionalWithholding (record : Lean.Json) (payment : Payment) (index : Nat) : Option Charge := do
  if TaxKernel.K.«serviceCategory».str record != "occasionalIndependentWork" || payment.amount ≤ 0 then none else
  if (record.getObjVal? TaxKernel.K.«toCompany».name).toOption != some (.bool false) then none else
  let state := TaxKernel.K.«recipientState».str record
  if state.length != 2 || !state.toList.all (fun ch => decide ('A' ≤ ch ∧ ch ≤ 'Z')) || ["ME", "XX", "ZZ"].contains state then none else
  if (record.getObjVal? TaxKernel.K.«sourceCountry».name).isOk && TaxKernel.K.«sourceCountry».str record != "ME" then none else
  if !(["meRecipientPEIncome", "lowTax", "nonCooperative"].all fun key =>
    let value := (record.getObjVal? key).toOption
    value.isNone || value == some (.bool false)) then none else
  let details ← (record.getObjVal? TaxKernel.K.«meWorkDetails».name).toOption
  let fields ← details.getObj?.toOption
  if fields.size != 2 || TaxKernel.K.«placeOfWork».str details != "ME" || TaxKernel.K.«expenses».str details != "undocumented" then none else
  let netTenths := payment.amount * 7
  let result := flatCharge .pit "Porez po odbitku na povremenu samostalnu djelatnost" (Rule.unitDown.ofTicks (150 * netTenths))
    (event := s!"payment {index + 1} (services)") (bearer := .withheld) (base := payment.amount)
    (statute := "ZPDFL čl. 4(2), 16, 20(2), 48a(1): povremene samostalne djelatnosti; koji ne dokumentuje rashode ... 30% od ostvarenih prihoda; pri svakoj isplati ... po stopi od 15%")
  some { result with relieved := netTenths / 10 }

def serviceCharges (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let records := TaxKernel.K.«paymentsAbroad».arr company
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    if payment.kind != .services then none else
    let record := records[index]?.getD Lean.Json.null
    let programme := TaxKernel.K.«serviceCategory».str record == "liveProgrammeOnly"
    let details := (record.getObjVal? TaxKernel.K.«mePersonalSport».name).toOption.getD Lean.Json.null
    let sport := ["professionalAthlete", "amateurAthlete"].contains (TaxKernel.K.«participant».str details)
    if sport && (!programme || payment.toCompany) then none else
    if !payment.toCompany then
      if programme then personalSportAdvance record payment index else occasionalWithholding record payment index
    else
    let recipientType := (record.getObjVal? TaxKernel.K.«toCompany».name).toOption
    let state := TaxKernel.K.«recipientState».str record
    if recipientType.isSome && recipientType != some (.bool true) then none else
    if (record.getObjVal? TaxKernel.K.«recipientState».name).isOk &&
        (state.length != 2 || !state.toList.all (fun ch => decide ('A' ≤ ch ∧ ch ≤ 'Z')) || ["ME", "XX", "ZZ"].contains state) then none else
    let ordinary := ["lowTax", "nonCooperative", "meRecipientPEIncome"].all fun key =>
      let value := (record.getObjVal? key).toOption
      value.isNone || value == some (.bool false)
    if !ordinary then none else
    if programme then
      if payment.amount ≤ 0 then none else
      (programmeVenueInME record).map fun domestic => (programmeWithholding domestic).chargeOf payment index
    else match TaxKernel.K.«serviceCategory».str record with
    | "consulting" | "marketResearch" | "financialAudit" => some (p9wht2.chargeOf payment index)
    | "teachingOnly" | "engineeringPlansOnly" | "architecturePlansOnly" => some (excludedService.chargeOf payment index)
    | "intermediationOnly" | "representationOnly" | "databaseUseOnly" => some (excludedAgencyService.chargeOf payment index)
    | _ => none

def rentWithholding : Wht :=
  { name := wht.name, rules := [
    { kind := .rent, toCompany := some true, rateBp := 1500, statute := "Zakon o porezu na dobit pravnih lica čl. 4(6), 29(1)(2), (4): zakup pokretne i nepokretne imovine; u trenutku isplate prihoda, po stopi od 15% na osnovicu koju čini iznos bruto prihoda" }] }

-- provenance: property (well-formedness of the parameter record)
theorem rentWithholding_valid : TaxKernel.Global.Wht.wf rentWithholding = true := by decide

def corporatePaymentCharges (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  let records := TaxKernel.K.«paymentsAbroad».arr company
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let other := wht.chargeOf payment index
    if payment.kind != .rent || !payment.toCompany || payment.amount ≤ 0 then other else
    let record := records[index]?.getD Lean.Json.null
    let field := fun name => (record.getObjVal? name).toOption
    let clear := fun name => (field name).isNone || field name == some (.bool false)
    let source := field "sourceCountry"
    let state := field "recipientState"
    let stateCode := TaxKernel.K.«recipientState».str record
    if (field "toCompany").isSome && field "toCompany" != some (.bool true) then other else
    if source.isSome && TaxKernel.K.«sourceCountry».str record != "ME" then other else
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
   { name := "1200 Porez po odbitku (usluge) (pass 9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then serviceCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["ME 1200: PwC, last reviewed 25 March 2025", "ME 1200 withholding pass 9 (services; companies): 2025-07-14 (grade B)", "ME gap pass: 1200 porez na dobit and porez po odbitku: 2025 text read (čl. 28-29), A"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 9000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 117000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p9wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard (p9wht2.ruleFor { kind := .services, amount := 10000, toCompany := false, stakeBp := 0 }).isNone

end MeGlobal.Corporate

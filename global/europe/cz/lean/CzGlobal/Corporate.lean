import CzGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# CZ 2025: Daň z příjmů právnických osob (1200) and withholding on payments abroad

Source: zákon č. 586/1992 Sb., o daních z příjmů, wording in force 1 July 2025 (zakonyprolidi.cz, private publisher; `cz/law/zdp_zneni-20250701.html`); sha256 in `law/SHA256SUMS`.
* § 21 (1): "Sazba daně činí 21 %, pokud v odstavcích 2 a 3 není stanoveno jinak"
* § 36 (1)(a)1 and (b)1: ordinary nonresident royalties, profit shares and interest; (c): higher rate subject to the stated residence and agreement conditions.


## 1200 Srážková daň (služby): services (pass 8, grade A)
Source: Zákon o daních z příjmů 586/1992 Sb., zákony pro lidi, znění od 1.7.2025 (`cz/law/zdp_zneni-20250701.txt`).
* § 22 (1) c): Czech-source income of non-residents includes "příjmy ze služeb ... příjmy z obchodního, technického nebo jiného poradenství, řídicí a zprostředkovatelské činnosti a obdobných činností poskytovaných na území České republiky"
* § 36 (1) a) 1.: the special rate is 15 % on income under § 22 (1) c); c): 35 % for residents outside the EU/EEA without a treaty or exchange agreement


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: wht -> p10czSw)
Source: Zákon o daních z příjmů 586/1992 Sb., znění od 1. 7. 2025 (`cz/law/zdp_zneni-20250701.txt`).
* § 36 odst. 1 písm. c): "35 % z příjmů uvedených v písmenech a) a b), a to pro poplatníky, kteří nejsou daňovými rezidenty 1. jiného členského státu Evropské unie nebo dalšího státu tvořícího Evropský hospodářský prostor, nebo 2. třetího státu, se kterým má Česká republika uzavřenu mezinárodní smlouvu upravující zamezení dvojímu zdanění ... nebo ... výměnu informací"
* the rule needs both facts: euEea false and treaty false (the treaty flag is read as a treaty or tax-information agreement in force)
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: p8wht2 -> p10czSw2)
Source: ZDP (`cz/law/zdp_zneni-20250701.txt`).
* services withheld under § 36 odst. 1 písm. a) bear 35 % under písm. c) for the same recipients
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate
-/

namespace CzGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Daň z příjmů právnických osob",   sched := Schedule.flat 2100 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def wht : Wht :=
  { name := "Srážková daň (zvláštní sazba)", rules := [
    -- ZDP §36(1)(b)1: “z příjmů uvedených v § 22 odst. 1 písm. g) bodech 3 a 4”; (a)1 includes points 1 and 2.
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ZDP § 36 odst. 1 písm. b) bod 1, § 22 odst. 1 písm. g) bod 3: 15 % (podíly na zisku)" },
    { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ZDP § 36 odst. 1 písm. b) bod 1, § 22 odst. 1 písm. g) bod 4: 15 % (úroky z poskytnutých úvěrových finančních nástrojů)" },
    { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ZDP § 36 odst. 1 písm. a) bod 1, § 22 odst. 1 písm. g) body 1 a 2: 15 % (náhrady za poskytnutí práva na užití nebo za užití)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citStatute : String := "zákon 586/1992 Sb. § 21 (1) (21 %)"

/-- ZDP § 22 odst. 1 písm. c), § 36 odst. 1 písm. a) bod 1 -/
def p8wht2 : Wht :=
  { name := "Srážková daň (služby)", rules := [
    { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1500, statute := "ZDP § 22 odst. 1 písm. c), § 36 odst. 1 písm. a) bod 1: 15 % on services provided in the Czech Republic (commercial, technical and other advisory, management, intermediation)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

/-- wht with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10czSw : StateWht :=
  { name := wht.name, rules := [
     { rule := { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 3500, statute := "zákon 586/1992 Sb. § 36 odst. 1 písm. c): 35 % for recipients not resident in an EU/EEA state or a state with an implemented double-tax treaty or tax-information agreement" }, tests := [.euEea false, .treaty false], ifUnknown := .general },    { rule := { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 3500, statute := "zákon 586/1992 Sb. § 36 odst. 1 písm. c): 35 % for recipients not resident in an EU/EEA state or a state with an implemented double-tax treaty or tax-information agreement" }, tests := [.euEea false, .treaty false], ifUnknown := .general },    { rule := { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 3500, statute := "zákon 586/1992 Sb. § 36 odst. 1 písm. c): 35 % for recipients not resident in an EU/EEA state or a state with an implemented double-tax treaty or tax-information agreement" }, tests := [.euEea false, .treaty false], ifUnknown := .general }] ++ wht.rules.map StateRule.plain, round := wht.round }

/-- p8wht2 with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10czSw2 : StateWht :=
  { name := p8wht2.name, rules := [
     { rule := { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 3500, statute := "zákon 586/1992 Sb. § 36 odst. 1 písm. c): 35 % for recipients not resident in an EU/EEA state or a state with an implemented double-tax treaty or tax-information agreement" }, tests := [.euEea false, .treaty false], ifUnknown := .general }] ++ p8wht2.rules.map StateRule.plain, round := p8wht2.round }

set_option linter.unusedVariables false in
private def parentDividendStatute? (payment : Payment) (raw : Lean.Json) : Option String :=
  let facts := raw.getObjValD TaxKernel.K.«czParentDividendFacts».name
  let natural := fun (record : Lean.Json) (key : String) => ((record.getObjValD key).getNat?).toOption.getD 0
  let stake := natural raw "stakeBp"
  let minimum := natural facts "minimumDirectCapitalStakeBp"
  let state := TaxKernel.K.«recipientState».str raw
  let attested := fun key => optBoolField facts key == some true
  let qualifies := payment.kind == .dividend && TaxKernel.K.«toCompany».optBool raw == some true &&
    minimum >= 1000 && minimum <= stake && stake <= 10000 && natural facts "continuousHoldingMonths" >= 12 &&
    ["payerResidentCZ", "qualifyingCorporateForms", "recipientTreatyResidentInState",
     "bothSubjectToNonzeroTaxWithoutExemptionOption", "holdingInBusinessAssets", "beneficialOwner"].all attested &&
    TaxKernel.K.«involvesSubfund».optBool facts == some false
  if !qualifies then none
  else if ["CH", "NO", "IS", "LI"].contains state && TaxKernel.K.«payerInLiquidation».optBool facts == some false &&
      TaxKernel.K.«ordinaryProfitShare».optBool facts != some false then
    some "ZDP § 19 odst. 1 písm. ze) bod 1 a odst. 8: osvobozený podíl na zisku"
  -- ZDP § 19 odst. 2 písm. a), odst. 3 písm. a)–c): podíl na zisku, nikoli podíl na likvidačním zůstatku.
  else if ["AT", "BE", "BG", "HR", "CY", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE",
           "IT", "LV", "LT", "LU", "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE"].contains state &&
      TaxKernel.K.«euEea».optBool raw != some false &&
      ["ordinaryProfitShare", "recipientMeetsSection19EUResidence", "recipientDirectiveListedForm",
       "recipientSubjectToDirectiveListedTax"].all attested then
    some "ZDP § 19 odst. 1 písm. ze) bod 1, odst. 2 písm. a) a odst. 3: osvobozený podíl na zisku"
  else none

private def paymentRows (input : CanonGlobal) :=
  let records := TaxKernel.K.«paymentsAbroad».arr (input.raw.getObjValD TaxKernel.K.«company».name)
  input.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    (payment, index, (records[index]?).getD .null)

private def domesticRateState (raw : Lean.Json) : PaymentX :=
  let state := PaymentX.ofJson raw
  -- ZDP §36(1)(c)2: “výměnu informací … pro oblast daní z příjmů, která je prováděna” excludes the 35 % domestic rate.
  if TaxKernel.K.«czEffectiveTaxInformationExchange».optBool raw == some true then
    { state with treaty := some true }
  else state

private def sourceCharges (input : CanonGlobal) : List Charge :=
  (paymentRows input).map fun (payment, index, raw) =>
    if let some statute := parentDividendStatute? payment raw then
      charge .cit p10czSw.name payment.amount id (fun _ => 0)
        (event := s!"payment {index + 1} ({payment.kind.name})") (bearer := .withheld)
        (statute := statute)
    else p10czSw.chargeOf payment (domesticRateState raw) index

private def missingStateFacts (input : CanonGlobal) : Bool :=
  input.entity == .company && (paymentRows input).any fun (payment, _, raw) =>
    (parentDividendStatute? payment raw).isNone && !(whtPick payment (domesticRateState raw) p10czSw.rules).2.isEmpty

private def consultingCharge (payment : Payment) (index : Nat) (raw declared : Lean.Json) : Except String Charge := do
  unless TaxKernel.K.«toCompany».optBool raw == some true && TaxKernel.K.«serviceCategory».str raw == "consulting" &&
      TaxKernel.K.«serviceConnectedToSourcePE».optBool raw == some false do
    throw "requires a nonresident company's ordinary consulting fee not connected to a Czech permanent establishment"
  let .ok crowns := declared.getNat? | throw "expected whole nonnegative CZK supplied in Czechia"
  let source := Int.ofNat crowns
  unless source <= payment.amount do throw "the Czech-supplied portion exceeds the whole fee"
  let state := PaymentX.ofJson raw
  let exchange := TaxKernel.K.«czEffectiveTaxInformationExchange».optBool raw
  -- ZDP §22(1)(c): “poskytovaných na území České republiky”; §36(1)(a)1,(c) and (3): “na celé koruny dolů”.
  let (rate, statute) ← if source == 0 then pure (0, "ZDP §22(1)(c): no consulting income supplied in Czechia")
    else if state.euEea == some true || state.treaty == some true || exchange == some true then
      pure (15, "ZDP §22(1)(c), §36(1)(a)1,(3): 15 % z příjmů ze zdrojů na území České republiky")
    else if state.euEea == some false && state.treaty == some false && exchange == some false then
      pure (35, "ZDP §22(1)(c), §36(1)(c),(3): 35 % z příjmů uvedených v písmenech a) a b)")
    else throw "residence and applicable implemented treaty or tax-information exchange are not established"
  return charge .cit p10czSw2.name payment.amount (fun _ => source) (fun base => base * rate / 100)
    (event := s!"payment {index + 1} ({payment.kind.name})") (bearer := .withheld) (statute := statute)

private def serviceAssessment? (payment : Payment) (index : Nat) (raw : Lean.Json) : Option (Except String Charge) := do
  guard (payment.kind == .services)
  -- ZDP §36(1): “v § 2 odst. 3 a § 17 odst. 4, s výjimkou stálé provozovny”; §22(1)(a) still applies to PE income.
  if TaxKernel.K.«serviceConnectedToSourcePE».optBool raw == some true then
    let label := if TaxKernel.K.«serviceCategory».str raw == "consulting" then "consulting source" else "service source"
    return .error s!"{label}: §36(1) final withholding does not apply to this Czech permanent establishment; its ordinary tax and any payment security are not calculated here"
  let declared ← (raw.getObjVal? TaxKernel.K.«czConsultingAmountProvidedInCZ».name).toOption
  return (consultingCharge payment index raw declared).mapError fun why => s!"consulting source unsupported: {why}"

private def serviceCharges (input : CanonGlobal) : List Charge :=
  (paymentRows input).filterMap fun (payment, index, raw) =>
    match serviceAssessment? payment index raw with
    | some assessment => assessment.toOption
    | none => some (p10czSw2.chargeOf payment (domesticRateState raw) index)

private def serviceNotes (input : CanonGlobal) : List String := Id.run do
  if input.entity != .company then return []
  let mut notes := []
  let mut assumed := false
  let mut unknownRate := false
  for (payment, index, raw) in paymentRows input do
    if payment.kind != .services then continue
    match serviceAssessment? payment index raw with
    | some (.error why) => notes := notes ++ [s!"Withholding on payment {index + 1}: {why}"]
    | some (.ok _) => pure ()
    | none =>
      assumed := true
      unknownRate := unknownRate || !(whtPick payment (domesticRateState raw) p10czSw2.rules).2.isEmpty
  return (if assumed then ["1200 withholding: services are taken as provided in the Czech Republic (§ 22 (1) c))"] else []) ++ notes ++
    (if unknownRate then ["1200 withholding: the 35 % of ZDP § 36 odst. 1 písm. c) on services was not tested because euEea or treaty is not given: 15 % is booked"] else [])

def families : List Family :=
  [{ name := "1200 Daň z příjmů právnických osob", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 Srážková daň (podíly na zisku, úroky a licenční poplatky)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then sourceCharges g else []) },
   { name := "1200 Srážková daň (služby) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then serviceCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["CZ 1200: znění k 1. 7. 2025 (zakonyprolidi.cz)", "CZ 1200 withholding pass 8 (services): zákon 586/1992 Sb., znění k 1.7.2025 (`cz/law/zdp_zneni-20250701.txt`) (grade A)", "CZ 1200 withholding by recipient state pass 10 (wht -> p10czSw): zákony pro lidi, znění od 1. 7. 2025 (`cz/law/zdp_zneni-20250701.txt`)", "CZ 1200 withholding by recipient state pass 10 (p8wht2 -> p10czSw2): zákony pro lidi, znění od 1. 7. 2025 (`cz/law/zdp_zneni-20250701.txt`)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (serviceNotes g).filter (·.startsWith "1200 withholding: services are taken")
  ++ (if missingStateFacts g then ["1200 withholding: the 35 % of ZDP § 36 odst. 1 písm. c) (recipient outside the EU/EEA and without a treaty) was not tested because euEea or treaty is not given: 15 % is booked"] else [])
  ++ (serviceNotes g).filter (!·.startsWith "1200 withholding: services are taken")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 21000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 210000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 15000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 15000
#guard (p10czSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 6000 } { euEea := some false, treaty := some false } 0).due == 35000
#guard (p10czSw.chargeOf { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 6000 } { euEea := some false } 0).due == 15000
#guard (p10czSw.chargeOf { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 6000 } { euEea := some true, treaty := some false } 0).due == 15000
#guard (p10czSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 15000
#guard (p10czSw2.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 6000 } { euEea := some false, treaty := some false } 0).due == 35000
#guard (p10czSw2.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 15000

end CzGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/zdp_gl_20260101.txt: "atníka právnickou osobu, b) k němu patří, pokud jde o poplatníka, který není právnickou osobou. ### § 21 **Sazba a výpočet daně** (1) Sazba daně činí 21 %, pokud v odstavcích 2 a 3 není stan", quoted): 21 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 210,000 / 2,100,000
#guard CzGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 0 } == 210000
#guard CzGlobal.Corporate.cit.citTax { profit := 10000000, turnover := 0 } == 2100000
-- B3 statute tests: end

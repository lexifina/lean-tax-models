import AtGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# AT 2025: Körperschaftsteuer (1200) and withholding on payments abroad

Source: RIS Bundesrecht konsolidiert, Fassung vom 01.07.2025: KStG 1988 (10004569, `at/law/kstg_2025-07-01.html`), EStG 1988 (10004570, `at/law/estg_2025-07-01.html`); sha256 in `law/SHA256SUMS`.
* KStG § 22 (1): "beträgt für das Kalenderjahr 2023 24% und für die Kalenderjahre ab 2024 23%"
* § 8 (4) Z 2: "Der Verlustabzug steht nur im Ausmaß von 75% des Gesamtbetrages der Einkünfte zu"
* § 10 (1): "Von der Körperschaftsteuer sind Beteiligungserträge befreit" (domestic participations; international Schachtelbeteiligungen from 10 %, § 10 (2), not separated)
* § 24 (4) Z 1: a Mindeststeuer "in Höhe von 5% eines Viertels der gesetzlichen Mindesthöhe des Grund- oder Stammkapitals" per quarter (GmbH: the GmbHG minimum of 10 000 euro, not read here, gives 500 euro a year)
* EStG § 27a (1) Z 2: capital income "in allen anderen Fällen einem besonderen Steuersatz von 27,5%" (KESt withheld under § 93)


## 1200 Abzugsteuer / KESt on payments abroad: interest, royalty, services (pass 8, grade A)
Source: EStG 1988, RIS Bundesrecht konsolidiert, Fassung vom 01.07.2025 (`at/law/estg_2025-07-01.txt`).
* § 100 (1): "Die Abzugsteuer gemäß § 99 beträgt 20%" (27,5 % only for § 99 (1) Z 6 and 7)
* § 99 (1) Z 3 royalties listed in § 28 (1) Z 3; Z 5 "Einkünften aus im Inland ausgeübter kaufmännischer oder technischer Beratung"
* § 98 (1) Z 5 lit. b: interest is limited-liability income only where KESt was withheld; excluded: "(Stück)Zinsen, die nicht von natürlichen Personen erzielt werden" and residents of automatic-exchange states
-/

namespace AtGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Körperschaftsteuer",   sched := Schedule.flat 2300,   lossFull := 0,   lossExcessBp := 7500,   participationBp := 10000,   participationMinBp := 0,   minFixed := 500 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

private def ordinaryDividend : WhtRule :=
  { kind := .dividend, rateBp := 2750,
    statute := "EStG § 27a Abs. 1 Z 2: „in allen anderen Fällen einem besonderen Steuersatz von 27,5%“; §§ 93, 95 Abs. 1 und 98 Abs. 1 Z 5 lit. a" }

def wht : Wht :=
  { name := "withholding tax on payments abroad", rules := [
    { kind := .dividend, toCompany := some true, minStakeBp := 0, rateBp := 2300, statute := "EStG 1988 § 93 (1a), RIS FassungVom 2025-07-01 and 2026-10-17: “Der Abzugsverpflichtete (§ 95 Abs. 2) kann bei inländischen Einkünften aus Kapitalvermögen stets Kapitalertragsteuer in Höhe von 23% für ab dem Kalenderjahr 2024 zugeflossene Einkünfte einbehalten, wenn der Schuldner der Kapitalertragsteuer (§ 95 Abs. 1) eine Körperschaft im Sinne des § 1 Abs. 1 des Körperschaftsteuergesetzes 1988 ist”; model applies this option" }, ordinaryDividend] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

private def rawPayments (g : CanonGlobal) := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)

/-- EStG §§ 93 Abs. 1a, 95 Abs. 1: the option depends on the recipient,
not the payer. An omitted recipient type is not an election for a corporation. -/
private def dividendCharges (g : CanonGlobal) : List Charge :=
  let source := rawPayments g
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let recipient := (source[index]?.getD Lean.Json.null).getObjValD TaxKernel.K.«toCompany».name
    let rates := if recipient == Lean.Json.bool true then wht else { wht with rules := [ordinaryDividend] }
    rates.chargeOf payment index

def citStatute : String := "KStG 1988 § 22 (1) (23 % ab 2024), § 8 (4) Z 2 (75 %), § 10 (1), § 24 (4) Z 1 (Mindeststeuer)"

/-- EStG 1988 § 98 (1) Z 5 lit. b, § 99 (1) Z 3 and Z 5, § 100 (1) -/
def p8wht : Wht :=
  { name := "Abzugsteuer / KESt on payments abroad", rules := [
    { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "EStG 1988 § 98 (1) Z 5 lit. b: interest of non-residents is taxable only where KESt was withheld (bank and securities interest), never for non-individuals or residents of states with automatic exchange of information: none on a company's loan interest" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "EStG 1988 § 99 (1) Z 3, § 100 (1): Abzugsteuer 20 % on royalties (§ 28 (1) Z 3)" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 2000, statute := "EStG 1988 § 99 (1) Z 5, § 100 (1): Abzugsteuer 20 % on commercial or technical consulting carried out in Austria" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

private def consultingInAustria (raw : Lean.Json) : Option Bool :=
  let category := TaxKernel.K.«atServiceClass».str raw
  if category != "pureCommercialConsulting" && category != "pureTechnicalConsulting" then none
  else match TaxKernel.K.«atConsultingPerformance».str raw with
    | "whollyInAustria" => some true
    | "whollyOutsideAustria" => some false
    | _ => none

private def parentRoyaltyExempt? (raw : Lean.Json) : Option Int := do
  let evidence := raw.getObjValD TaxKernel.K.«atEuParentRoyalty».name
  let stake ← (raw.getObjValD TaxKernel.K.«stakeBp».name).getInt?.toOption
  let gross ← (raw.getObjValD TaxKernel.K.«amount».name).getInt?.toOption
  let ordinary ← (evidence.getObjValD TaxKernel.K.«armLengthAmount».name).getInt?.toOption
  let states := ["BE", "BG", "CZ", "DK", "DE", "EE", "IE", "GR", "ES", "FR", "HR", "IT", "CY",
    "LV", "LT", "LU", "HU", "MT", "NL", "PL", "PT", "RO", "SI", "SK", "FI", "SE"]
  guard (TaxKernel.K.«kind».str raw == "royalty" && TaxKernel.K.«toCompany».bool raw &&
    states.contains (TaxKernel.K.«recipientState».str raw) && ["euEea", "beneficialOwner"].all (fun key =>
      !(raw.getObjVal? key).isOk || boolField raw key) &&
    (raw.getObjValD TaxKernel.K.«treatyFacts».name).getObjValD TaxKernel.K.«beneficialOwner».name != Lean.Json.bool false)
  guard (2500 ≤ stake && stake ≤ 10000 && 0 < gross && 0 ≤ ordinary && ordinary ≤ gross)
  -- EStG § 99a Abs. 1, 3, 5–7, 9: company-to-parent route and certificates held at payment.
  guard (["unlimitedAustrianCorporatePayer", "qualifyingRoyalty", "qualifyingResidentCompany",
    "beneficialOwnerOfConnectedRight", "directQualifyingStakeForFullYear", "validAuthorityCertificate",
    "validRecipientDeclaration", "noParagraph9Exclusion"].all (boolField evidence ·))
  return ordinary

private def nonDividendCharges (g : CanonGlobal) : List Charge :=
  let source := rawPayments g
  let outside := WhtRule.zero .services "EStG §§ 98 Abs. 1 Z 3, 99 Abs. 1 Z 5: „im Inland ausgeübter kaufmännischer oder technischer Beratung“; pure consulting performed wholly outside Austria"
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let raw := source[index]?.getD Lean.Json.null
    -- EStG § 99 Abs. 1 Z 5: the place of performance applies to this payment alone.
    let rates := if payment.kind == .services && consultingInAustria raw == some false then
      { p8wht with rules := [outside] } else p8wht
    match parentRoyaltyExempt? raw with
    | some exempt =>
      charge .cit p8wht.name payment.amount (fun gross => gross - exempt)
        (fun taxable => p8wht.amount { payment with amount := taxable })
        (event := s!"payment {index + 1} ({payment.kind.name})") (bearer := .withheld)
        (statute := "EStG § 99a Abs. 1, 3, 5–7, 9: direct EU corporate parent; relief limited to the documented arm's-length royalty. §§ 99, 100 apply to the excess")
    | none =>
      -- EStG §§ 99, 100: ordinary royalty withholding does not require an equity stake.
      if payment.kind == .royalty then rates.chargeOf { payment with stakeBp := max 0 payment.stakeBp } index
      else rates.chargeOf payment index

/-- EStG 1988 § 11 Abs. 1 (RIS, Fassung 1 June 2026; KStG § 7 Abs. 2 applies the income rules to corporations): "kann
ein Investitionsfreibetrag als Betriebsausgabe geltend gemacht werden"; Z 2: "insgesamt höchstens von Anschaffungs-
oder Herstellungskosten in Höhe von 1 000 000 Euro im Wirtschaftsjahr". § 124b Z 480: for cost falling after
31 October 2025 and before 1 January 2027 the allowance is "20 % der begünstigten Anschaffungs- oder Herstellungskosten
und 22 % ... bei Wirtschaftsgütern, deren Anschaffung oder Herstellung dem Bereich Ökologisierung zuzuordnen ist".
Inputs for the 2026 calendar business year: `company.atInvestmentAllowanceCost` (qualifying cost of new depreciable
fixed assets under § 11 Abs. 2-3, other than ecological) and `company.atInvestmentAllowanceEcoCost` (ecological
assets); the stated profit is the profit before the allowance. The ceiling is used for the ecological cost first. -/
def investitionsfreibetrag (g : CanonGlobal) : Int :=
  if g.entity != .company || g.year != 2026 then 0 else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let eco := min 1000000 (pos (TaxKernel.K.«atInvestmentAllowanceEcoCost».int co))
  let other := min (1000000 - eco) (pos (TaxKernel.K.«atInvestmentAllowanceCost».int co))
  (22 * eco + 20 * other) / 100

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Körperschaftsteuer", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge { g.company with profit := g.company.profit - investitionsfreibetrag g }
           (citStatute ++ (if investitionsfreibetrag g > 0 then s!"; EStG § 11 Abs. 1 Z 1-2, § 124b Z 480: Investitionsfreibetrag {investitionsfreibetrag g} (20 % / 22 % of at most EUR 1,000,000 of cost)" else ""))] else [])
       ++ (if g.entity == .company then
             if g.year == 2025 || g.year == 2026 then dividendCharges g else []
           else []) },
   { name := "1200 Abzugsteuer / KESt on payments abroad (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity != .company then [] else if g.year == 2025 || g.year == 2026 then nonDividendCharges g else p8wht.charges g.company) }]

def absent : List Absent :=
  []

def notes : List String := ["AT dividend withholding: EStG §§ 27a, 93, 95; for 2025 and 2026 toCompany=true denotes a recipient corporation eligible for the section 93(1a) option, which the model exercises", "AT 1200 withholding pass 8 (interest, royalty, services): EStG RIS FassungVom 2025-07-01 (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && (g.year == 2025 || g.year == 2026) && (rawPayments g).any (fun payment =>
        TaxKernel.K.«kind».str payment == "dividend" && !(payment.getObjValD TaxKernel.K.«toCompany».name).getBool?.isOk) then
      ["Dividend recipient type not stated as a boolean: ordinary withholding used; the OECD heading follows the input parser, not a determination of recipient status"] else [])
  ++ (if g.entity == .company && (rawPayments g).any (fun raw =>
        IncomeKind.ofString (TaxKernel.K.«kind».str raw) == .services && (consultingInAustria raw).isNone) then
      ["Service type or place of performance unresolved: gross Austrian consulting withholding assumed (§§ 99, 100); identify pure consulting and split mixed locations into separately valued payments"] else [])
  ++ (if g.entity == .company && (rawPayments g).any (fun raw =>
        IncomeKind.ofString (TaxKernel.K.«kind».str raw) == .royalty && (parentRoyaltyExempt? raw).isNone) then
      ["EStG § 99a: no documented direct EU parent relief for this royalty; other associated-company and permanent-establishment routes and later refunds are not assessed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 23000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 230000
#guard cit.citTax { profit := 3000000, lossesForward := 5000000, turnover := 10000000 } == 172500
#guard cit.taxableProfit { profit := 1000000, dividendsReceived := 400000, participationBp := 0 } == 600000
#guard cit.citTax { profit := 0, turnover := 10000000 } == 500
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 23000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 2500 } == 27500
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 20000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 20000

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the charges on payments abroad carry the withholding's name, whichever rule applies
(`dividendCharges` and `nonDividendCharges` are private; the 2026 plan's vacuity theorems read these). -/
theorem dividendCharges_tax (g : CanonGlobal) : ∀ c ∈ dividendCharges g, c.tax = wht.name := by
  intro c hc
  simp only [dividendCharges, List.mem_map] at hc
  obtain ⟨⟨p, i⟩, _, rfl⟩ := hc
  split <;> (unfold Wht.chargeOf Charge.withIdOpt; repeat' split) <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem nonDividendCharges_tax (g : CanonGlobal) : ∀ c ∈ nonDividendCharges g, c.tax = p8wht.name := by
  intro c hc
  simp only [nonDividendCharges, List.mem_map] at hc
  obtain ⟨⟨p, i⟩, _, rfl⟩ := hc
  split
  · rfl
  · repeat' split
    all_goals (unfold Wht.chargeOf Charge.withIdOpt; repeat' split)
    all_goals rfl

end AtGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/kstg_2026-07-01.txt: "vom Gesamtbetrag der Einkünfte beschränkt Steuerpflichtiger im Sinne des § 21 beträgt für das Kalenderjahr 2023 24% und für die Kalenderjahre ab 2024 23%. Die Körperschaftsteuer vom Einkomme", quoted): 23 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 230,000 / 2,300,000
#guard AtGlobal.Corporate.cit.citTax { profit := 1000000, turnover := 0 } == 230000
#guard AtGlobal.Corporate.cit.citTax { profit := 10000000, turnover := 0 } == 2300000
-- B3 statute tests: end

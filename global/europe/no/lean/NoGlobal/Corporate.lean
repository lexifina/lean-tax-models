import NoGlobal.Pit
import NoGlobal.Property
import NoGlobal.Social
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# NO 2025: Inntektsskatt for selskaper (skatt til staten) (1200) and withholding on payments abroad

Source: Stortingsvedtak om skatt av inntekt og formue mv. for inntektsåret 2025 (lovdata `STV/forskrift/2024-12-13-3203`, `no/law/stv_skatt2025.html`); sha256 in `law/SHA256SUMS`.
* § 3-3: "Selskaper og innretninger som nevnt i skatteloven § 2-36 annet ledd , svarer skatt til staten med 22 pst. av inntekten."
* § 3-3 annet ledd: 25 pst. for companies paying finansskatt på lønn


## 1200 Kildeskatt: dividend, interest, royalty, services (pass 8, grade A)
Source: Stortingets vedtak om skatt av inntekt og formue mv. for inntektsåret 2025, Lovdata (`no/law/stv_skatt2025.txt`); skatteloven (TOC, `no/law/skatteloven.txt`).
* § 3-5: "Av aksjeutbytte som utdeles til aksjonær som er hjemmehørende i utlandet, svares skatt til staten med 25 pst."; income under skatteloven §§ 10-80 and 10-81 of taxpayers in § 2-3 (1) i and j: 15 pst.
* § 3-6: 15 pst. on fees to foreign artists


## 1200 withholding by the recipient's state (pass 10, kernel 2.4.0 StateWht: p8wht -> p10noSw)
Source: Skatteloven §§ 10-63, 10-80 to 10-82, Lovdata (`no/law/sktl_10-*.txt`); Stortingets vedtak om skatt av inntekt og formue mv. for inntektsåret 2025 § 3-5 (`no/law/stv_skatt2025.txt`).
* § 10-80 (1): a company or entity resident in a low-tax country (§ 10-63) pays tax on interest received from a related company; § 10-81 likewise on royalties; § 10-82: related = at least 50 % owned or controlled, directly or indirectly, either way
* § 10-63: a low-tax country taxes the company's total profit at less than two thirds of the Norwegian tax; § 10-80 (2) a: no tax where the recipient is genuinely established with real economic activity in an EEA state (not in the input: noted)
* Stortingets skattevedtak 2025 § 3-5: "Av inntekt etter bestemmelsene i skatteloven § 10-80 og § 10-81 ... svare skatt til staten med 15 pst."
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate
-/

namespace NoGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Inntektsskatt for selskaper (skatt til staten)",   sched := Schedule.flat 2200 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Stortingets skattevedtak for inntektsåret 2025 (FOR-2024-12-13-3203) § 3-3 første ledd (22 pst.)"

private def financialCitStatute (year : Nat) : String :=
  let decision := if year == 2026 then "FOR-2025-12-18-2747" else "FOR-2024-12-13-3203"
  s!"Stortingets skattevedtak {decision} § 3-3 annet ledd: «som svarer finansskatt på lønn, jf. folketrygdloven § 23-2 a, svarer skatt til staten med 25 pst. av inntekten»; annet ledd gjelder i stedet for ordinær sats i første ledd."

private def employerAssociationDuesAddback (g : CanonGlobal) : Int :=
  let dues := (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«noEmployerAssociationDues».name
  let expensed := (dues.getObjValAs? Int "verifiedOrdinaryDuesExpensed").toOption.getD 0
  let priorPayroll := (dues.getObjValAs? Int "priorYearQualifyingPayroll").toOption.getD (-1)
  let onlyClaim := (dues.getObjValAs? Bool "verifiedOnlyEmployerAssociationClaim").toOption.getD false
  let refusal := (dues.getObjValAs? Bool "refusedQualifyingCollectiveAgreement").toOption
  let combined := dues.getObjValD TaxKernel.K.«combinedOccupationalClaim».name
  let occupational := (combined.getObjValAs? Int "verifiedEligibleOccupationalDuesExpensed").toOption.getD 0
  if (g.year == 2025 || g.year == 2026) && 0 < expensed && 0 <= priorPayroll then
    if onlyClaim && occupational == 0 then
      match refusal with
      | some true => expensed
      | some false => pos (expensed - priorPayroll / 500)
      | none => 0
    else if !onlyClaim && refusal == some false && 0 < occupational &&
        TaxKernel.K.«proofSubmittedByFilingDeadline».bool combined false &&
        TaxKernel.K.«verifiedSamePayrollBaseAndNoOtherClaims».bool combined false then
      pos (expensed + occupational - priorPayroll / 500)
    else 0
  else 0

private def occupationalAssociationDuesAddback (g : CanonGlobal) : Int :=
  let fixedCap : Int := if g.year == 2025 then 8250 else if g.year == 2026 then 8700 else 0
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let dues := company.getObjValD TaxKernel.K.«noOccupationalAssociationDues».name
  let expensed := (dues.getObjValAs? Int "verifiedEligibleOccupationalDuesExpensed").toOption.getD 0
  let priorPayroll := (dues.getObjValAs? Int "priorYearQualifyingPayroll").toOption.getD (-1)
  let employer := company.getObjValD TaxKernel.K.«noEmployerAssociationDues».name
  let employerDues := (employer.getObjValAs? Int "verifiedOrdinaryDuesExpensed").toOption.getD 0
  if 0 < fixedCap && 0 < expensed && 0 <= priorPayroll && employerDues == 0 &&
      TaxKernel.K.«verifiedOnlyOccupationalAssociationClaim».bool dues false &&
      TaxKernel.K.«proofSubmittedByFilingDeadline».bool dues false then
    pos (expensed - max fixedCap (priorPayroll / 500))
  else 0

private def specialEmployerAssociationDuesAddback (g : CanonGlobal) : Int :=
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let employer := company.getObjValD TaxKernel.K.«noEmployerAssociationDues».name
  let occupational := company.getObjValD TaxKernel.K.«noOccupationalAssociationDues».name
  let special := employer.getObjValD TaxKernel.K.«specialDuesClaim».name
  let ordinaryPaid := (employer.getObjValAs? Int "verifiedOrdinaryDuesExpensed").toOption.getD 0
  let occupationalPaid :=
    (occupational.getObjValAs? Int "verifiedEligibleOccupationalDuesExpensed").toOption.getD 0
  let paid := (special.getObjValAs? Int "verifiedSpecialDuesExpensed").toOption.getD 0
  let approved := (special.getObjValAs? Int "verifiedAmountApprovedBeforeCap").toOption.getD (-1)
  let priorPayroll := (special.getObjValAs? Int "priorYearQualifyingPayroll").toOption.getD (-1)
  if (g.year == 2025 || g.year == 2026) && 0 < paid && 0 <= approved && approved <= paid &&
      0 <= priorPayroll && ordinaryPaid == 0 && occupationalPaid == 0 &&
      TaxKernel.K.«verifiedOnlySpecialClaimUnderOrdinaryCap».bool special false then
    match (special.getObjValAs? Bool "refusedQualifyingCollectiveAgreement").toOption with
    | some true => paid
    | some false => paid - min approved (priorPayroll / 500)
    | none => 0
  else 0

/-- Stortingets skattevedtak for 2025 §§ 3-5, 3-6; skatteloven § 2-3 (1) i, j, §§ 10-80, 10-81 -/
def p8wht : Wht :=
  { name := "Kildeskatt", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 2500, statute := "Stortingets skattevedtak 2025 § 3-5 (2): 25 pst. on dividends to shareholders resident abroad" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "skattevedtak 2025 § 3-5 (5), skatteloven § 2-3 (1) i: interest bears source tax only when paid to a related company in a low-tax state: none otherwise" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "skattevedtak 2025 § 3-5 (5), skatteloven § 2-3 (1) j: royalties bear source tax only when paid to a related company in a low-tax state: none otherwise" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 0, statute := "skattevedtak 2025 §§ 3-5, 3-6: the source taxes are on dividends, interest and royalties to related low-tax companies and foreign artists' fees: none on service fees" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht_valid : TaxKernel.Global.Wht.wf p8wht = true := by decide

/-- p8wht with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10noSw : StateWht :=
  { name := p8wht.name, rules := [
     { rule := { kind := .interest, toCompany := some true, minStakeBp := 5000, rateBp := 1500, statute := "skatteloven § 10-80, § 10-82, § 10-63; Stortingets skattevedtak 2025 § 3-5: 15 pst. on interest to a related (at least 50 %) company in a low-tax country" }, tests := [.lowTax true], ifUnknown := .general },    { rule := { kind := .royalty, toCompany := some true, minStakeBp := 5000, rateBp := 1500, statute := "skatteloven § 10-81, § 10-82, § 10-63; Stortingets skattevedtak 2025 § 3-5: 15 pst. on royalties to a related (at least 50 %) company in a low-tax country" }, tests := [.lowTax true], ifUnknown := .general }] ++ p8wht.rules.map StateRule.plain, round := p8wht.round }

private def outboundPayments (g : CanonGlobal) : List Lean.Json :=
  (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList

private def documentedEeaDividend (g : CanonGlobal) (payment : Payment) (index : Nat) : Bool :=
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  let evidence := raw.getObjValD TaxKernel.K.«noEeaDividendAtSource».name
  (g.year == 2025 || g.year == 2026) && payment.kind == .dividend && 0 < payment.amount &&
    TaxKernel.K.«toCompany».optBool raw == some true && recipient.euEea == some true &&
    recipient.recipientState != TaxKernel.Global.CountryIn.absent && recipient.recipientState != (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) &&
    (["directVpsRegistration", "qualifyingCorporateDividend", "establishmentAndEvidenceConfirmed",
      "priorRefundOrApproval", "currentResidenceAndUnchangedFacts", "finalRecipientConfirmed"].all
      fun field => optBoolField evidence field == some true)

private def eeaDividendWht : StateWht :=
  { p10noSw with rules := [StateRule.plain
    { kind := .dividend, toCompany := some true, minStakeBp := 0, rateBp := 0,
      statute := "skatteloven § 2-38 (1) i, (2) a og (5), jf. § 10-64 b; skattebetalingsforskriften § 5-10a-1 (2) c-d og (3): dokumentert fritak ved skattetrekk" }] }

private def documentedEeaSubstance (recipient : PaymentX) (evidence : Lean.Json) : Bool :=
  recipient.euEea == some true &&
    TaxKernel.K.«genuineEstablishmentAndActivity».optBool evidence == some true &&
    ["informationExchange", "establishmentAuthorityCertificate"].contains (TaxKernel.K.«verifiedEvidenceRoute».str evidence)

private def eeaWithholdingStatute (kind : IncomeKind) : String :=
  let provision := if kind == .interest then "10-80" else "10-81"
  s!"skatteloven § {provision} (2) a, jf. § 10-64 b; skattebetalingsloven § 5-4b: dokumentert etablering og økonomisk aktivitet i EØS"

private def documentedEeaInterestOrRoyalty (g : CanonGlobal) (payment : Payment) (index : Nat) (minStake : Int) : Bool :=
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  let evidence := raw.getObjValD TaxKernel.K.«noEeaInterestRoyaltySubstance».name
  (g.year == 2025 || g.year == 2026) && (payment.kind == .interest || payment.kind == .royalty) &&
    0 < payment.amount && TaxKernel.K.«toCompany».optBool raw == some true &&
    recipient.lowTax == some true && minStake <= payment.stakeBp &&
    recipient.recipientState != TaxKernel.Global.CountryIn.absent && recipient.recipientState != (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) &&
    documentedEeaSubstance recipient evidence

private def eeaInterestRoyaltyWht (kind : IncomeKind) (minStake : Int) : StateWht :=
  { p10noSw with rules := [StateRule.plain
    { kind := kind, toCompany := some true, minStakeBp := minStake, rateBp := 0,
      statute := eeaWithholdingStatute kind }] }

private def shippingFinanceLeaseInterest (g : CanonGlobal) (payment : Payment) (index : Nat) (minStake : Int) : Bool :=
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  let facts := raw.getObjValD TaxKernel.K.«noShippingFinanceLeaseInterest».name
  (g.year == 2025 || g.year == 2026) && payment.kind == .interest && 0 < payment.amount &&
    TaxKernel.K.«toCompany».optBool raw == some true && recipient.lowTax == some true && minStake <= payment.stakeBp &&
    recipient.recipientState != TaxKernel.Global.CountryIn.absent && recipient.recipientState != (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) &&
    (["physicalAssetFinanceLeaseInterest", "payerTaxedUnderShippingRegime", "assetWithinShippingRegime"].all
      fun field => optBoolField facts field == some true)

private def shippingFinanceLeaseWht (minStake : Int) : StateWht :=
  { p10noSw with rules := [StateRule.plain
    { kind := .interest, toCompany := some true, minStakeBp := minStake, rateBp := 0,
      statute := "skatteloven § 10-80 (2) d, jf. §§ 8-10 til 8-20: rentebetaling ved leasing av fysiske eiendeler" }] }

private def norwegianPaymentTaxBasis (raw : Lean.Json) (kind : IncomeKind) : Option String :=
  let facts := raw.getObjValD TaxKernel.K.«noPaymentTaxedInNorway».name
  if TaxKernel.K.«samePaymentFullyTaxed».optBool facts != some true then none else
  match TaxKernel.K.«recipientTaxProvision».str facts with
    | "sktl2-3-1-a" => if kind == .rent then some "skatteloven § 2-3 (1) a" else none
    | "sktl2-3-1-b" => some "skatteloven § 2-3 (1) b"
    | "sktl2-3-1-k" => some "skatteloven § 2-3 (1) k"
    | "sktl2-3-1-l" => some "skatteloven § 2-3 (1) l"
    | "sktl2-3-1-m" => some "skatteloven § 2-3 (1) m"
    | "sktl2-3-1-n" => some "skatteloven § 2-3 (1) n"
    | "petroleum1-2" => some "petroleumsskatteloven § 1, jf. § 2"
    | _ => none

private def recipientWithholdingExemption (raw : Lean.Json) (kind : IncomeKind) : Option String :=
  let provision := if kind == .interest then "10-80" else "10-81"
  match norwegianPaymentTaxBasis raw kind with
  | some basis => some (s!"skatteloven § {provision} (2) c: betalingen skattlegges etter {basis}")
  | none =>
    let facts := raw.getObjValD TaxKernel.K.«noRecipientParticipantTaxation».name
    let participants := (TaxKernel.K.«participants».arr facts).toList
    if TaxKernel.K.«participantListComplete».optBool facts == some true && !participants.isEmpty &&
        (participants.all fun participant =>
          TaxKernel.K.«qualifiesUnderSections10_60To10_68».optBool participant == some true) then
      some (s!"skatteloven § {provision} (2) b: alle deltakerne oppfyller vilkårene for skatt etter §§ 10-60 til 10-68")
    else none

private def verifiedRecipientWht (g : CanonGlobal) (payment : Payment) (index : Nat) (minStake : Int) : Option StateWht := do
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  if !(g.year == 2025 || g.year == 2026) || (payment.kind != .interest && payment.kind != .royalty) ||
      payment.amount <= 0 || TaxKernel.K.«toCompany».optBool raw != some true || recipient.lowTax != some true ||
      payment.stakeBp < minStake || recipient.recipientState == TaxKernel.Global.CountryIn.absent || recipient.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) then none else
  let statute ← recipientWithholdingExemption raw payment.kind
  pure { p10noSw with rules := [StateRule.plain
    { kind := payment.kind, toCompany := some true, minStakeBp := minStake, rateBp := 0,
      statute := statute }] }

private def interestRoyaltySchedule (g : CanonGlobal) (payment : Payment) (index : Nat)
    (minStake : Int) (ordinary : StateWht) : StateWht :=
  if documentedEeaInterestOrRoyalty g payment index minStake then eeaInterestRoyaltyWht payment.kind minStake
  else if shippingFinanceLeaseInterest g payment index minStake then shippingFinanceLeaseWht minStake
  else (verifiedRecipientWht g payment index minStake).getD ordinary

private def reviewedRelatedness (review : Lean.Json) : Option Bool :=
  let paths := ["payerOwnsOrControlsRecipient", "recipientOwnsOrControlsPayer", "commonOwnerOrController"]
  let results := paths.map (fun path => optBoolField review path)
  if TaxKernel.K.«statutoryPeriodChecked».optBool review != some true then none
  else if results.contains (some true) then some true
  else if results.all (· == some false) then some false
  else none

private def verifiedPeriodAmount (review : Lean.Json) (completeField amountField : String) (gross : Int) : Option Int := do
  if optBoolField review completeField != some true then none else
  let amount ← (review.getObjValAs? Int amountField).toOption
  if 0 <= amount && amount < gross then some amount else none

private def reviewedInterestRoyaltyWht (g : CanonGlobal) (payment : Payment) (index : Nat) :
    Option (StateWht × Option Int) := do
  if !(g.year == 2025 || g.year == 2026) || payment.amount <= 0 ||
      (payment.kind != .interest && payment.kind != .royalty) then none else
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  let review := raw.getObjValD TaxKernel.K.«noInterestRoyaltyRelatedPeriod».name
  if TaxKernel.K.«toCompany».optBool raw != some true || recipient.recipientState == TaxKernel.Global.CountryIn.absent ||
      recipient.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) || TaxKernel.K.«recipientAttributionConfirmed».optBool review != some true then none else
  let related ← reviewedRelatedness review
  let ordinaryConfirmed := TaxKernel.K.«ordinaryLiabilityConditionsConfirmed».optBool review == some true
  let provision := if payment.kind == .interest then "10-80" else "10-81"
  let minStake := min payment.stakeBp 0
  if !related && !ordinaryConfirmed then
    return ({ p10noSw with rules := [StateRule.plain
      { kind := payment.kind, toCompany := some true, minStakeBp := minStake, rateBp := 0,
        statute := s!"skatteloven § {provision} (1), jf. § 10-82: mottaker og betaler er ikke nærstående" }] },
      some payment.amount)
  if !related || !ordinaryConfirmed || recipient.lowTax != some true then none else
  let entire ← TaxKernel.K.«entirePaymentFromRelatedPeriodConfirmed».optBool review
  let periodAmount := if entire then some payment.amount else
    verifiedPeriodAmount review "periodAllocationComplete" "relatedPeriodAmountNok" payment.amount
  let decision := if g.year == 2025 then "FOR-2024-12-13-3203" else "FOR-2025-12-18-2747"
  let ordinary := { p10noSw with rules := [StateRule.plain
    { kind := payment.kind, toCompany := some true, minStakeBp := minStake, rateBp := 1500,
      statute := s!"{decision} § 3-5: 15 pst.; skatteloven §§ {provision} (1), 10-63, 10-82" }] }
  pure (interestRoyaltySchedule g payment index minStake ordinary, periodAmount)

private def physicalLeaseWht (g : CanonGlobal) (payment : Payment) (index : Nat) :
    Option (StateWht × Option Int) := do
  let raw := (outboundPayments g).getD index .null
  let recipient := PaymentX.ofJson raw
  let facts := raw.getObjValD TaxKernel.K.«noPhysicalLeaseWithholding».name
  let asset := TaxKernel.K.«assetClass».str facts
  let companyRecipient := TaxKernel.K.«toCompany».optBool raw
  let attributed := TaxKernel.K.«recipientAttributionConfirmed».optBool facts == some true
  if !(g.year == 2025 || g.year == 2026) || payment.kind != .rent || payment.amount <= 0 ||
      recipient.recipientState == TaxKernel.Global.CountryIn.absent || recipient.recipientState == (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.NO) ||
      !(["shipOrVessel", "rig", "aircraft"].contains asset) then none else
  if companyRecipient == some false && attributed &&
      TaxKernel.K.«recipientNaturalPersonConfirmed».optBool facts == some true then
    return ({ p10noSw with rules := [StateRule.plain
      { kind := .rent, toCompany := some false, rateBp := 0,
        statute := "skatteloven § 10-81 (1): mottakeren er en personlig skattyter" }] }, some payment.amount)
  if companyRecipient != some true then none else
  if recipient.lowTax == some false && attributed then
    return ({ p10noSw with rules := [StateRule.plain
      { kind := .rent, toCompany := some true, rateBp := 0,
        statute := "skatteloven § 10-81 (1), jf. § 10-63: mottakeren er ikke hjemmehørende i lavskatteland" }] },
      some payment.amount)
  let ordinaryConfirmed := TaxKernel.K.«ordinaryLiabilityConditionsConfirmed».optBool facts == some true
  let review := facts.getObjValD TaxKernel.K.«relatedPartyReview».name
  let relatedness := reviewedRelatedness review
  if attributed && !ordinaryConfirmed && relatedness == some false then
    return ({ p10noSw with rules := [StateRule.plain
      { kind := .rent, toCompany := some true, rateBp := 0,
        statute := "skatteloven § 10-81 (1), jf. § 10-82: mottaker og betaler er ikke nærstående" }] }, some payment.amount)
  let entirePeriod := TaxKernel.K.«entireRentFromRelatedPeriodConfirmed».optBool review
  let reviewed := attributed && relatedness == some true && entirePeriod.isSome
  let minStake := if reviewed then 0 else 5000
  let periodAmount := if reviewed && entirePeriod == some false then
    verifiedPeriodAmount review "periodRentAllocationComplete" "relatedPeriodRentNok" payment.amount
    else some payment.amount
  if recipient.lowTax != some true || payment.stakeBp < minStake ||
      !ordinaryConfirmed then none else
  let resolved : Option (Int × String) := match TaxKernel.K.«shippingRegimeTreatment».str facts with
    | "ordinary" =>
      match recipientWithholdingExemption raw .rent with
      | some statute => some (0, statute)
      | none =>
        if attributed && documentedEeaSubstance recipient (facts.getObjValD TaxKernel.K.«eeaSubstance».name) then
          some (0, eeaWithholdingStatute .rent)
        else
          let decision := if g.year == 2025 then "FOR-2024-12-13-3203" else "FOR-2025-12-18-2747"
          some (1500, s!"{decision} § 3-5: 15 pst.; skatteloven §§ 10-81 (1), 10-82")
    | "qualifyingVessel" =>
      if asset == "shipOrVessel" then
        some (0, "skatteloven § 10-81 (2) d, jf. §§ 8-10 til 8-20: vederlag for skip eller fartøy i rederiskatteordningen")
      else none
    | _ => none
  let (rate, statute) ← resolved
  pure ({ p10noSw with rules := [StateRule.plain
    { kind := .rent, toCompany := some true, minStakeBp := minStake, rateBp := rate, statute := statute }] }, periodAmount)

private def payerParticipantFacts (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«noPayerParticipantAllocation».name

private def participantAssessedPayer (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«verifiedNorwegianParticipantAssessment».optBool (payerParticipantFacts g) == some true

private def payerNetAllocation (g : CanonGlobal) : Option (Int × Int) := do
  let facts := payerParticipantFacts g
  let participants := (TaxKernel.K.«participants».arr facts).toList
  if TaxKernel.K.«netAllocationComplete».optBool facts != some true || participants.isEmpty then none else
  let weights ← participants.mapM fun participant => do
    let units ← (participant.getObjValAs? Int "netAllocationUnits").toOption
    let taxable ← TaxKernel.K.«taxableOnShareInNorway».optBool participant
    if units <= 0 then none else some (if taxable then units else 0, units)
  pure (weights.map Prod.fst |>.sum, weights.map Prod.snd |>.sum)

private def allocatedWithholding (g : CanonGlobal) (schedule : StateWht) (payment : Payment)
    (recipient : PaymentX) (index : Nat) (periodAmount : Option Int) : Charge :=
  let standard := schedule.chargeOf payment recipient index
  let assessParticipants := participantAssessedPayer g && payment.amount > 0 &&
    ([.interest, .royalty, .rent] : List IncomeKind).contains payment.kind
  if !assessParticipants && periodAmount == some payment.amount then standard else
  match (whtPick payment recipient schedule.rules).1 with
  | .rule rule false =>
    if rule.rateBp <= 0 then standard else
    let unread := ({ schedule with rules := [] } : StateWht).chargeOf payment recipient index
    match periodAmount with
    | none => unread
    | some periodBase =>
      let shares := if assessParticipants && periodBase > 0 then payerNetAllocation g else some (1, 1)
      match shares with
      | none => unread
      | some (taxableUnits, totalUnits) =>
        if periodBase == payment.amount && taxableUnits == totalUnits then standard else
        let provision := if payment.kind == .interest then "10-80" else "10-81"
        let decision := if g.year == 2025 then "FOR-2024-12-13-3203" else "FOR-2025-12-18-2747"
        let basis := if taxableUnits == totalUnits then standard.statute
          else if taxableUnits == 0 then s!"skatteloven § {provision} (1) b: ingen deltaker skattlegges i Norge"
          else s!"skatteloven § {provision} (1) b og (2) e, jf. § 10-41; {decision} § 3-5"
        let paymentLabel := if payment.kind == .interest then "renter" else if payment.kind == .royalty then "royalty" else "leie"
        let statute := if periodBase == payment.amount then basis
          else basis ++ s!"; skatteloven § 10-82 (2): {paymentLabel} tilordnet nærståendeperioden"
        let allocated := periodBase * taxableUnits
        let divisor := totalUnits * BP * schedule.round.step
        let amount := divR schedule.round.mode (allocated * rule.rateBp) divisor * schedule.round.step
        charge standard.oecd standard.tax payment.amount (fun _ => allocated / totalUnits) (fun _ => amount)
          (event := standard.event) (bearer := .withheld) (statute := statute)
  | _ => standard

private def outboundWht (g : CanonGlobal) (payment : Payment) (index : Nat) : StateWht × Option Int :=
  if documentedEeaDividend g payment index then (eeaDividendWht, some payment.amount) else
  if let some result := physicalLeaseWht g payment index then result else
  if let some result := reviewedInterestRoyaltyWht g payment index then result else
  (interestRoyaltySchedule g payment index 5000 p10noSw, some payment.amount)

private def withholdingCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let (schedule, periodAmount) := outboundWht g payment index
    allocatedWithholding g schedule payment (paymentXOf g index) index periodAmount

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Inntektsskatt for selskaper (skatt til staten)", covers := [.cit],
     run := fun args g prev =>
       if g.entity == .company && !participantAssessedPayer g then
         let addback := employerAssociationDuesAddback g + occupationalAssociationDuesAddback g +
           specialEmployerAssociationDuesAddback g
         let propertyTax := NoGlobal.Property.osloUnexpensedBusinessPropertyTax g
         let financial := NoGlobal.Social.hasVerifiedFinancialPayrollLiability g
         let regime := if financial then { cit with sched := Schedule.flat 2500 } else cit
         let rateStatute := if financial then financialCitStatute g.year else citStatute
         let statute := rateStatute ++ (if addback == 0 then "" else "; skatteloven § 6-19 (association dues)") ++
           (if propertyTax == 0 then "" else "; skatteloven §§ 6-1, 6-15 («fradrag for skatt og avgift på fast eiendom») and 14-2 (unconditional current-year obligation)")
         [regime.citCharge { g.company with addBacks := g.company.addBacks + addback - propertyTax } statute]
       else [] },
   { name := "1200 Kildeskatt (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then withholdingCharges g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["NO 1200: Stortingets skattevedtak, ikrafttredelse inntektsåret 2025", "NO 1200 withholding pass 8 (dividend, interest, royalty, services): Lovdata, FOR-2024-12-13-3203 (`no/law/stv_skatt2025.txt`) (grade A)", "NO 1200 withholding by recipient state pass 10 (p8wht -> p10noSw): Lovdata (`no/law/sktl_10-80.txt`, `sktl_10-82.txt`, `sktl_10-63.txt`); Stortingsvedtak 2024-12-13-3203 (`no/law/stv_skatt2025.txt`)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company && participantAssessedPayer g then
        ["partner income assessment under skatteloven §§ 2-2 (3) and 10-40 to 10-45 not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.zipIdx.any (fun (payment, index) =>
        payment.kind == .dividend && !documentedEeaDividend g payment index) then
        ["1200 withholding: the exemption for EEA companies (skatteloven § 2-38) not applied"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.zipIdx.any (fun (payment, index) =>
        let schedule := (outboundWht g payment index).1
        !(whtPick payment (paymentXOf g index) schedule.rules).2.isEmpty) then
        ["1200 withholding: the 15 % of skatteloven § 10-80 / 10-81 (related company in a low-tax country) was not tested because lowTax is not given: none is booked"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 22000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 220000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 25000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 0
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 0
#guard (p10noSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } { lowTax := some true } 0).due == 15000
#guard (p10noSw.chargeOf { kind := .interest, amount := 100000, toCompany := true, stakeBp := 6000 } {  } 0).due == 0
#guard (p10noSw.chargeOf { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 6000 } { lowTax := some true } 0).due == 0

end NoGlobal.Corporate

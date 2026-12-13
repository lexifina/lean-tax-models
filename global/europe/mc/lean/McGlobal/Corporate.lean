import McGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# MC 2025: Corporate family not reached (grade C)

* 1200 Corporate income tax (Impôt sur les bénéfices (Ordonnance souveraine n° 3.152 du 19 mars 1964), 25 %): tried legimonaco.mc not captured; would unlock: the ISB ordinance in force 2025
* 1200 Withholding on payments abroad (statutory withholding on dividends, interest, royalties): tried legimonaco.mc not captured; would unlock: the ISB ordinance in force 2025


## 1200 Impôt sur les bénéfices (pass 9, grade A)
Source: Ordonnance Souveraine n° 3.152 du 19 mars 1964 instituant un impôt sur les bénéfices, Legimonaco via the Internet Archive (`mc/law/legimonaco_isb_wb.txt`).
* art. 1: the tax falls on a) enterprises with an industrial or commercial activity in Monaco "lorsque leur chiffre d'affaires provient à concurrence de 25 % au moins, d'opérations faites ... en dehors du territoire monégasque", b) companies whose Monaco activity is collecting royalties from patents, trademarks, processes or literary and artistic property
* art. 21: "À compter du 1er janvier 2022, le taux normal est fixé à 25 %"
* a company below the 25 % test owes no profits tax: the model books none for it


## 1200 withholding still grade C (pass 9)
* OS n° 3.152 (profits tax) read: it contains no withholding on payments abroad; no Monegasque text stating the absence of withholding was found
* would unlock: a Monegasque official text listing the taxes levied (Département des Finances) to cite the absence

## Ordinary industrial or commercial activity in Monaco, 2025 and 2026
Ordonnance Souveraine n° 3.152, art. 1(1)(a): « leur chiffre d'affaires provient à concurrence de 25 % au moins, d'opérations faites - directement ou par personne interposée - en dehors du territoire monégasque ». Art. 3 covers goods destined for abroad and services or rights used abroad; on-site retail cash sales in Monaco are not foreign operations. Classify external receipts under those rules with the sales field `export`. Use total annual turnover when supplied; absent a separate total, the itemised sales represent the turnover. With partial sales, only decide the threshold when allocating the balance all domestically or all abroad gives the same answer. This test does not decide the separate rights-collection limb in art. 1(1)(b).

## Prior-year business losses, 2025 and 2026
OS 3.152 art. 7(1): « 1 000 000 euro(s) majoré de 50% du montant correspondant au bénéfice imposable dudit exercice excédant ce premier montant ». The ordinary ceiling applies automatically to the unused loss stock. For `company.forgivenDebt`, `amount` is the waiver received in this period; `proceedingOfWaiver` classifies the grant in a proceeding opened in this taxpayer's own name. The three statutory proceedings are « cessation de paiement, de règlement judiciaire et de liquidation de biens ouverte à son nom ». `none` denotes a grant outside those proceedings. A general bankruptcy indicator does not classify the grant. No loss carry-back credit or multi-period ledger is computed here.

## Intercompany distributions included in profit, 2025 and 2026
OS 3.152 art. 15(1), in force both years (Legimonaco, consolidations 21.06.2024, 08.05.2026 and 31.10.2026): « société monégasque par actions », « au moins 20 % du capital », « parts d'intérêts d'une société à responsabilité limitée ou d'actions nominatives ». The instrument is « souscrites ou attribuées à l'émission et détenues depuis lors sans interruption » or acquired and held in eligible form « depuis plus de deux années consécutives à la date de la distribution ». The portion remaining is « 20 %, lorsque […] n'atteint pas 35 % »; « 10 %, lorsque ce pourcentage est égal ou supérieur à 35 %, sans atteindre 50 % »; « 5 % […] égal ou supérieur à 50 % ». The combined portion « ne peut toutefois excéder, pour chaque période d'imposition, le montant total des frais et charges de toute nature exposés par la société participante au cours de ladite période ».
`dividendsReceived` is the period's net distributions already included in accounting profit. For a single domestic distribution, supply the stake at payment in `company.participationBp`, and `parentLegalForm`, `shares`, `uninterruptedSinceIssue` or `continuousEligibleHoldingFrom` (after-issue acquisition) with `distributionDate`, and `totalPeriodExpenses` under `company.participationFacts`. The original-issue field means subscribed/allotted at issue and continuously held in eligible form; the acquired-date field means continuous eligible title from a subsequent acquisition. `other` explicitly classifies an ineligible form or instrument. For multiple payments, `holdings` replaces the single-payment facts: itemise `netDividend`, `participationBp`, title and holding facts at each payment; their amounts must reconcile to the total. Canonical `exemptIncome` is unrelated to dividends and needs no additional input. Only a nonstandard combined total which already includes a dividend deduction uses `dividendsAlreadyDeducted` to identify that amount. The expenses are an annual cap, not a deduction on top of accounting profit. Dated inputs currently support calendar-year periods; a disputed leap-day anniversary, unknown material facts, or eligible holdings mixed with a reported foreign dividend are unpriced. Art. 15(2): « ne donnent pas lieu […] à l'imputation de l'impôt étranger prévue par l'article 22 »; the national rule does not grant an art. 22 foreign credit.

## Monaco business activity and signed results, national ISB, 2025 and 2026
OS 3.152 art. 1(1)(b): « Les sociétés, quelles qu'elles soient, dont l'activité à Monaco consiste à percevoir » the products « de la cession ou de la concession de brevets, marques de fabrique, procédés ou formules de fabrication » or « de droits de propriété littéraire ou artistique ». This is a separate basis from art. 1(1)(a), not a rate on gross royalties. Describe the operator, place and activities actually constituting its business there in `company.localActivity` (`country`, `operatorForm`, `activities` with `operation` and `right`); a single payment, registered office, generic sector or asset ownership does not establish this. Do not add the receipt again to accounting profit. Mixed or unclassified activity is not resolved by this limb. Ordinary art. 1(1)(a) still applies independently. Art. 21: « À compter du 1er janvier 2022, le taux normal est fixé à 25 % ».
Art. 1(2): « les bénéfices nets ou les déficits qui sont imputables » aux « cycles complets d'opérations […] réalisent habituellement hors du territoire monégasque » or non-distinct representatives abroad who habitually conclude contracts « au nom de ces entreprises ou sociétés » or « y disposent d'un stock de marchandises pour satisfaire habituellement aux commandes reçues par leur entremise ». `company.attributableOperations` lists disjoint operation IDs and their signed `netResultInTaxBase`: only the amount still present in taxable profit before losses, net of other deductions, never gross sales or a previously excluded result. `place` describes the operations, not the payer. Classify `businessCycle` by completion and habitual performance abroad; `representativeOperations` by lack of separate personality and the alternative habitual contract/stock facts abroad. Without the facts needed for a material stated adjustment, no national charge is computed. Do not enter foreign PE results here; the separate art. 1(2)(a) route belongs to the residence-relief engine. No subnational or indexed figure.

Loi n° 1.211 du 28 décembre 1998, art. 4 : « La fraction de franc ou d’euro égale à 0,50 est comptée pour un. Cette règle d’arrondissement est applicable également au résultat de la liquidation desdites impositions. » Assiette et liquidation de l’ISB à l’euro le plus proche (2025 et 2026).

OS 3.152 art. 11(3): « pour la moitié de leur montant si la cession ou cessation intervient moins de cinq ans après la création ou l’achat du fonds ; pour le cinquième de leur montant si la cession ou cessation intervient après ce délai ». Cession effective de matériel immobilisé lors de la cession totale ou partielle ou de la cessation de l’entreprise (2025 et 2026). See owners/MC/BUSINESS_DISPOSAL.md for the per-company event and overlap contract.

OS 3.152 art. 10(1), (3) : engagement de remploi annexé à la déclaration, matériel immobilisé en cours d’exploitation et reprise à l’expiration du délai. Exercices civils 2025 et 2026 ; voir owners/MC/REINVESTMENT.md.

OS 3.152 art. 10(2) : vente d'une obligation ordinaire du portefeuille et remploi en matériel, 2025 et 2026 ; voir owners/MC/PORTFOLIO_REINVESTMENT.md.

## Outbound corporate withholding tax: statutory 0 % (2025 and 2026)
Gouvernement Princier, Mon Service Public, « La fiscalité monégasque » (https://monservicepublic.gouv.mc/thematiques/fiscalite/informations-sur-la-fiscalite/informations-generales/la-fiscalite-monegasque, updated 2026-08-27, held `owners/MC/mc-pit-guide-20260827.html.gz`, SHA-256 `d96c277dcee39690a7de2bdc6171ab516f20ad77bfd5f8633daff340d583bb1d`): « Le seul impôt direct perçu en Principauté est l’impôt sur les bénéfices des activités industrielles et commerciales. » Same wording for 2025 in Mon Service Public, "Tax in Monaco" (captured 2025-05-18, last updated 2023-03-13, held `y2026/research/src/mc/r22/wb2025_msp_tax-in-monaco.html`, SHA-256 `e19c1a8cbbd63ef251a5683e44e11271d6f4d7bc1e3c367f14bb1937e0854cea`): « The only direct tax in the Principality is a tax on the profits of industrial and commercial activities. » Ordonnance Souveraine n° 3.152 du 19 mars 1964 (the sole direct tax; held 2024-06-21, 2026-05-08, and 2026-10-31 consolidations) levies no withholding tax on dividends, interest, royalties, or services paid abroad. Historical EU-MC savings withholding on individual interest was repealed effective 2017 (OS n° 6.207 du 16 décembre 2016, held `journal-os6207.html.gz`). Both 2025 and 2026.
-/

namespace McGlobal.Corporate
open TaxKernel TaxKernel.Global

def mcTurnoverScope (company : Company) : Option Bool :=
  let listed := company.sales.foldl (fun total sale => total + sale.net) 0
  let external := (company.sales.filter (·.exported)).foldl (fun total sale => total + sale.net) 0
  let turnover := if company.turnover == 0 then listed else company.turnover
  if turnover ≤ 0 || listed > turnover || company.sales.any (fun sale => sale.net < 0) then none
  else if 4 * external ≥ turnover then some true
  else if 4 * (external + turnover - listed) < turnover then some false
  else none

def mcIsbScope (company : Company) : Bool := mcTurnoverScope company == some true

def mcTurnoverNotes (entity : CanonGlobal) : List String :=
  if entity.entity == .company && (mcTurnoverScope entity.company).isNone then
    ["ISB art. 1(1)(a): external turnover is not sufficiently specified relative to total turnover; no charge determined on this basis"]
  else []

/-- Ordonnance Souveraine n° 3.152 du 19 mars 1964 art. 1 a), art. 21 (25 % from 1.1.2022) -/
def p9cit : CorpRegime :=
  { name := "Impôt sur les bénéfices", sched := Schedule.flat 2500, round := .unitHalfUp, lossFull := 1000000, lossExcessBp := 5000 }

-- provenance: property (well-formedness of the parameter record)
theorem p9cit_valid : TaxKernel.Global.CorpRegime.wf p9cit = true := by decide


open Lean

private def mcField (obj : Json) (name : String) : Option Json := (obj.getObjVal? name).toOption

private def mcInt (obj : Json) (name : String) : Option Int :=
  mcField obj name >>= fun value => value.getInt?.toOption

private def mcText (obj : Json) (name : String) : Option String :=
  mcField obj name >>= fun value => value.getStr?.toOption

private def mcDate (text : String) : Option (Nat × Nat × Nat) := do
  let [years, months, days] := text.splitOn "-" | none
  guard (years.length == 4 && months.length == 2 && days.length == 2)
  let year ← years.toNat?
  let month ← months.toNat?
  let day ← days.toNat?
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let last := if month == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains month then 30 else 31
  guard (year > 0 && month ≥ 1 && month ≤ 12 && day ≥ 1 && day ≤ last)
  return (year, month, day)

private def mcHeld (year : Nat) (holding : Json) : Option Bool := do
  let issue := mcField holding "uninterruptedSinceIssue"
  let original ← match issue with
    | none => some false
    | some value => value.getBool?.toOption
  if original && (mcField holding "distributionDate").isNone then return true
  let (paidYear, paidMonth, paidDay) ← mcText holding "distributionDate" >>= mcDate
  guard (paidYear == year)
  if original then return true
  let (fromYear, fromMonth, fromDay) ← mcText holding "continuousEligibleHoldingFrom" >>= mcDate
  let paid := paidYear * 10000 + paidMonth * 100 + paidDay
  let start := fromYear * 10000 + fromMonth * 100 + fromDay
  guard (paid ≥ start)
  guard (!(fromMonth == 2 && fromDay == 29 && paidYear == fromYear + 2 && paidMonth == 2 && paidDay == 28))
  return paid > start + 20000

private def mcHolding (year : Nat) (parent : Option String) (stake : Option Int) (holding : Json)
    (amount : Int) : Option (Int × Int) := do
  guard (amount ≥ 0)
  let shares := mcText holding "shares"
  if amount == 0 || parent == some "other" || shares == some "other" then return (0, 0)
  let bp ← stake
  guard (bp ≥ 0 && bp ≤ 10000)
  if bp < 2000 then return (0, 0)
  let held ← mcHeld year holding
  if !held then return (0, 0)
  guard (parent == some "societeMonegasqueParActions" && (shares == some "actionsNominatives" || shares == some "partsDeSARL"))
  return (amount, amount * (if bp < 3500 then 4 else if bp < 5000 then 2 else 1))

private def mcParticipation20 (entity : CanonGlobal) : Option Int := do
  let company := entity.company
  let raw := (mcField entity.raw "company").getD Json.null
  let facts := (mcField raw "participationFacts").getD Json.null
  let total ← match mcField raw "dividendsReceived" with
    | none => some (0 : Int)
    | some value => value.getInt?.toOption
  guard (total ≥ 0)
  let parent := mcText facts "parentLegalForm"
  let (eligible, retained20) ← match mcField facts "holdings" with
    | none => mcHolding entity.year parent (mcInt raw "participationBp") facts total
    | some inventory => do
      let holdings ← inventory.getArr?.toOption
      let mut listed : Int := 0
      let mut eligible : Int := 0
      let mut retained : Int := 0
      for holding in holdings do
        let amount ← mcInt holding "netDividend"
        let (included, share) ← mcHolding entity.year parent (mcInt holding "participationBp") holding amount
        listed := listed + amount
        eligible := eligible + included
        retained := retained + share
      guard (listed == total)
      pure (eligible, retained)
  if eligible == 0 then return 0
  guard ((mcField raw "foreignDividendsReceived").isNone || mcInt raw "foreignDividendsReceived" == some 0)
  let expenses ← mcInt facts "totalPeriodExpenses"
  guard (expenses ≥ 0)
  let deduction := eligible * 20 - min (20 * expenses) retained20
  let booked ← match mcField facts "dividendsAlreadyDeducted" with
    | none => some 0
    | some value => value.getInt?.toOption
  guard (booked ≥ 0 && booked ≤ company.exemptIncome && 20 * booked ≤ deduction)
  return deduction - 20 * booked

private def mcLossRemainder (company : Company) (income20 increase : Int) : Int :=
  let income := 2 * pos income20
  divR .halfUp (income - lossOffset (40 * (p9cit.lossFull + increase)) p9cit.lossExcessBp income (40 * pos company.lossesForward)) 40

private def mcLossBase (entity : CanonGlobal) (income20 : Int) : Option Int := do
  let company := entity.company
  let ordinary := mcLossRemainder company income20 0
  if ordinary == divR .halfUp (pos (income20 - 20 * pos company.lossesForward)) 20 then return ordinary
  let some raw := mcField entity.raw "company" | return ordinary
  let some waived := mcField raw "forgivenDebt" | return ordinary
  if waived == Json.null || waived == toJson (0 : Int) then return ordinary
  let proceeding := mcText waived "proceedingOfWaiver"
  if proceeding == some "none" then return ordinary
  let amount ← mcInt waived "amount"
  guard (amount ≥ 0)
  let raised := mcLossRemainder company income20 amount
  if raised == ordinary then return ordinary
  match proceeding with
  | some "cessationDePaiement" | some "reglementJudiciaire" | some "liquidationDeBiens" => some raised
  | _ => none

private def mcRawCompany (entity : CanonGlobal) : Json :=
  (mcField entity.raw "company").getD Json.null

private def mcActivityReceipt (receipt : Json) : Option Bool := do
  let operation ← mcText receipt "operation"
  if operation == "ordinaryTrade" then return false
  let right ← mcText receipt "right"
  if right == "other" then return false
  let industrial := ["patent", "manufacturingMark", "manufacturingProcess", "manufacturingFormula"].contains right
  let creative := ["literaryProperty", "artisticProperty"].contains right
  if operation == "assignment" || operation == "licence" then
    if industrial || creative then return true
  if operation == "rightsIncome" && creative then return true
  none

private def mcRightsScope (entity : CanonGlobal) : Option Bool := do
  let activity ← mcField (mcRawCompany entity) "localActivity"
  guard (mcText activity "country" == some "MC")
  let operator ← mcText activity "operatorForm"
  if operator == "soleProprietor" then return false
  guard (operator == "societe")
  let receipts ← mcField activity "activities" >>= fun value => value.getArr?.toOption
  guard (!receipts.isEmpty)
  let classes ← receipts.toList.mapM mcActivityReceipt
  if classes.all (· == true) then return true
  if classes.all (· == false) then return false
  none

private def mcBoolField (obj : Json) (name : String) : Option Bool :=
  mcField obj name >>= fun value => value.getBool?.toOption

private def mcAllFacts (facts : List (Option Bool)) : Option Bool :=
  if facts.contains (some false) then some false
  else if facts.all (· == some true) then some true else none

private def mcEitherFact (left right : Option Bool) : Option Bool :=
  if left == some true || right == some true then some true
  else if left == some false && right == some false then some false else none

private def mcOperatingScope (record : Json) : Option Bool := do
  let place ← mcText record "place"
  if place == "MC" then return false
  guard (place == "abroad")
  match mcText record "kind" with
  | some "businessCycle" => mcAllFacts [mcBoolField record "completeCycle", mcBoolField record "habitualAbroad"]
  | some "representativeOperations" =>
    mcAllFacts [mcBoolField record "withoutSeparatePersonality",
      mcEitherFact (mcBoolField record "habitualContractConclusionAbroadForEnterprise")
        (mcBoolField record "stockAbroadHabituallyFulfilsOrdersThroughRepresentative")]
  | _ => none

private def mcOperatingAdjustment (entity : CanonGlobal) : Option Int := do
  let some inventory := mcField (mcRawCompany entity) "attributableOperations" | return 0
  let records ← inventory.getArr?.toOption
  let mut ids : List String := []
  let mut total : Int := 0
  for record in records do
    let key ← mcText record "id"
    guard (!key.isEmpty && !ids.contains key)
    ids := key :: ids
    let amount := mcInt record "netResultInTaxBase"
    if amount != some 0 && mcOperatingScope record != some false then
      guard (mcOperatingScope record == some true)
      total := total + (← amount)
  return total

private def mcReinvestOrigin (record : Json) : Bool :=
  mcText record "eventKind" == some "ordinary" && (mcField record "undertaking").isSome

private def mcReinvestDate (record : Json) (key : String) : Option Nat := do
  let (year, month, day) ← mcText record key >>= mcDate
  return year * 10000 + month * 100 + day

private def mcReinvestAsset (record : Json) (sale : Nat) : Option Bool := do
  if mcText record "assetKind" == some "machinery" then
    guard (mcText record "assetClassification" == some "fixedAsset")
    if (mcField record "assetAcquired").isSome then
      guard ((← mcReinvestDate record "assetAcquired") ≤ sale)
    return true
  guard (mcText record "assetKind" == some "straightBond" && mcText record "assetClassification" == some "portfolioSecurity" &&
    mcText record "transactionKind" == some "cleanSale" && mcText record "issuerCountry" == some "MC")
  let entered ← mcReinvestDate record "assetAcquired"
  guard (entered ≤ sale)
  guard (!(entered % 10000 == 229 && sale / 10000 == entered / 10000 + 2 && sale % 10000 == 228))
  return sale ≥ entered + 20000

private def mcReinvestment20 (entity : CanonGlobal) : Option Int := do
  let raw := mcRawCompany entity
  let record := (mcField raw "businessDisposal").getD Json.null
  let review := mcField raw "reinvestmentReview"
  guard ((mcField record "undertaking").isNone || mcText record "eventKind" == some "ordinary")
  if !mcReinvestOrigin record && review.isNone then return 0
  guard ((mcInt raw "profit").isSome && ((mcField raw "attributableOperations").isNone ||
    mcField raw "attributableOperations" == some (Json.arr #[])))
  if let some history := review then
    let kind := mcText history "assetKind"
    guard (record == Json.null && (kind == some "machinery" ||
      (kind == some "straightBond" && mcText history "issuerCountry" == some "MC")) &&
      mcText history "operationCountry" == some "MC")
    let close ← mcReinvestDate history "originClose"
    guard (close % 10000 == 1231 && close / 10000 + 3 == entity.year)
    guard (mcBoolField history "reviewComplete" == some true)
    let gain ← mcInt history "gainPreviouslyDeferred"
    let cost ← mcInt history "originalCost"
    let spent ← mcInt history "qualifyingOutlayByDeadline"
    let included ← mcInt history "recaptureAlreadyInBase"
    guard (gain > 0 && cost ≥ 0 && spent ≥ 0 && included ≥ 0)
    if spent ≥ cost + gain then
      guard (included == 0)
      return 0
    guard (spent == 0 && included ≤ gain)
    return -20 * (gain - included)
  guard ((mcField record "otherRelief").isNone || mcText record "otherRelief" == some "reinvestment")
  guard (mcText record "operationCountry" == some "MC")
  let gain ← mcInt record "gainRealized"
  let sale ← mcReinvestDate record "eventDate"
  let eligible ← mcReinvestAsset record sale
  let pledge ← mcField record "undertaking"
  let close ← mcReinvestDate pledge "exerciseClose"
  guard (gain > 0 && sale / 10000 == entity.year && close == entity.year * 10000 + 1231)
  guard ((mcField raw "exemptIncome").isNone || (mcInt raw "exemptIncome").isSome)
  let booked ← match mcField record "disposalAlreadyExcluded" with
    | some value => value.getInt?.toOption
    | none => if entity.company.exemptIncome == 0 then some 0 else none
  let dividend := (mcField raw "participationFacts").getD Json.null
  let overlap := (mcInt dividend "dividendsAlreadyDeducted").getD 0
  guard (booked ≥ 0 && overlap ≥ 0 && booked + overlap ≤ entity.company.exemptIncome)
  if !eligible then
    guard (booked == 0)
    return 0
  let attached ← mcBoolField pledge "annexedToReturn"
  if !attached then
    guard (booked == 0)
    return 0
  let cost ← mcInt pledge "originalCost"
  let amount ← mcInt pledge "committedAmount"
  let due ← mcReinvestDate pledge "promisedBy"
  let same ← mcBoolField pledge "inSameEnterprise"
  guard (cost ≥ 0 && amount ≥ 0 && due ≥ sale && due != close + 30000)
  if !same || amount == 0 || due > close + 30000 then
    guard (booked == 0)
    return 0
  guard (amount ≥ cost + gain && mcText pledge "replacementClass" == some "fixedMachinery" && booked ≤ gain)
  return 20 * (gain - booked)

private def mcDisposal20 (entity : CanonGlobal) : Option Int := do
  let raw := mcRawCompany entity
  let some record := mcField raw "businessDisposal" | return 0
  if record == Json.null || mcReinvestOrigin record then return 0
  let event ← mcText record "eventKind"
  let booked ← match mcField record "disposalAlreadyExcluded" with
    | none => some 0
    | some value => value.getInt?.toOption
  guard (booked ≥ 0 && booked ≤ entity.company.exemptIncome)
  guard ((mcField record "otherRelief").isNone || mcText record "otherRelief" == some "none")
  if event == "ordinary" || mcText record "assetClassification" == some "inventory" then
    guard (booked == 0)
    return 0
  guard (["total", "partial", "cessation"].contains event)
  let gain ← mcInt record "gainRealized"
  if gain == 0 then
    guard (booked == 0)
    return 0
  guard (gain > 0 && mcText record "assetClassification" == some "fixedAsset" &&
    mcText record "assetKind" == some "machinery" && mcText record "operationCountry" == some "MC")
  guard ((mcInt raw "profit").isSome && ((mcField raw "exemptIncome").isNone || (mcInt raw "exemptIncome").isSome))
  guard ((mcField raw "attributableOperations").isNone || mcField raw "attributableOperations" == some (Json.arr #[]))
  guard (entity.company.exemptIncome == 0 || (mcField record "disposalAlreadyExcluded").isSome)
  let dividendFacts := (mcField raw "participationFacts").getD Json.null
  let dividendBooked := (mcInt dividendFacts "dividendsAlreadyDeducted").getD 0
  guard (dividendBooked ≥ 0 && booked + dividendBooked ≤ entity.company.exemptIncome)
  let origin ← mcText record "businessOrigin"
  guard (["creation", "purchase"].contains origin)
  let (year, month, day) ← mcText record "eventDate" >>= mcDate
  let (fromYear, fromMonth, fromDay) ← mcText record "businessOriginDate" >>= mcDate
  let eventDay := year * 10000 + month * 100 + day
  let startDay := fromYear * 10000 + fromMonth * 100 + fromDay
  guard (year == entity.year && eventDay ≥ startDay && eventDay != startDay + 50000)
  guard (!(year == fromYear + 5 && fromMonth == 2 && fromDay == 29 &&
    ((month == 2 && day == 28) || (month == 3 && day == 1))))
  if let some value := mcField record "assetAcquired" then
    let (assetYear, assetMonth, assetDay) ← value.getStr?.toOption >>= mcDate
    guard (assetYear * 10000 + assetMonth * 100 + assetDay ≤ eventDay)
  let exclusion := gain * (if eventDay < startDay + 50000 then 10 else 16)
  guard (20 * booked ≤ exclusion)
  return exclusion - 20 * booked

private def mcIsbResult (entity : CanonGlobal) : Except String (List Charge) := do
  let company := entity.company
  if entity.entity != .company then return []
  let ordinary := mcIsbScope company
  let rights := mcRightsScope entity
  if !ordinary && rights != some true then
    if rights.isNone && ((mcField (mcRawCompany entity) "localActivity").isSome ||
        (TaxKernel.K.«incomes».arr entity.raw).any (fun value => let item := parseIncome value; item.kind == .royalty && item.amount != 0)) then
      throw "ISB art. 1(1)(b): the local company's activity and the character of its rights receipts are not established; no charge determined on this basis"
    return []
  let some territorial := mcOperatingAdjustment entity | throw "ISB art. 1(2): the signed result attributable to the stated foreign operations is not determined; no profits tax computed"
  let some deduction := mcParticipation20 entity | throw "ISB art. 15: the net distributions, eligible holdings, period expenses or foreign-credit treatment are not determined; no profits tax computed"
  let some reinvestment := mcReinvestment20 entity | throw "ISB art. 10: the asset classification, holding period, undertaking, eligible outlay or prior tax-base adjustment is not established; no profits tax computed"
  let claim := (mcField (mcRawCompany entity) "businessDisposal").getD Json.null
  if mcText claim "eventKind" == some "ordinary" && mcText claim "otherRelief" == some "reinvestment" && (mcField claim "undertaking").isNone then
    throw "ISB art. 10: the reinvestment undertaking is not supplied; ISB art. 11(3) is not a substitute for an ordinary-course disposal; no profits tax computed"
  let some disposal := mcDisposal20 entity | throw "ISB art. 11(3): realized gain, domestic machinery, business dates, competing relief or amount already excluded is not established; no profits tax computed"
  let limb := if ordinary then "art. 1 a)" else "art. 1(1)(b)"
  let statute := "Ordonnance Souveraine n° 3.152 du 19 mars 1964 " ++ limb ++ ", art. 21 (25 % from 1.1.2022)"
  if territorial == 0 && deduction == 0 && disposal == 0 && reinvestment == 0 && company.lossesForward ≤ 0 then return [p9cit.citCharge company statute]
  let income20 := 20 * (p9cit.beforeLosses company - territorial) - deduction - disposal - reinvestment
  let some remaining := mcLossBase entity income20 | throw "ISB art. 7(1): the amount of debt waived in a qualifying proceeding opened in the company's name is not determined; no profits tax computed"
  let source := statute ++ (if reinvestment != 0 then "; art. 10 (remploi de matériel)" else "") ++ (if disposal != 0 then "; art. 11(3) (cession d’immobilisation)" else "") ++ (if territorial != 0 then "; art. 1(2)(b,c) (résultats attribuables)" else "") ++ (if deduction > 0 then "; art. 15 (revenus de participations)" else "") ++
    (if company.lossesForward > 0 then "; art. 7(1) (déficits reportables)" else "")
  return [charge .cit p9cit.name (divR .halfUp income20 20) (fun _ => remaining) (p9cit.sched.tax p9cit.round) (statute := source)]

def mcIsbNotes (entity : CanonGlobal) : List String :=
  (if mcRightsScope entity == some true then [] else mcTurnoverNotes entity) ++ (match mcIsbResult entity with | .error reason => [reason] | .ok _ => [])

def mcIsbCharges (entity : CanonGlobal) : List Charge :=
  (mcIsbResult entity).toOption.getD []


/-- Statutory 0 % withholding on outbound payments (2025 & 2026): Mon Service Public « La fiscalité monégasque » (sole direct tax is ISB) and OS n° 3.152 du 19 mars 1964 (no withholding on dividends, interest, royalties, or services). -/
def mcWht : Wht :=
  { name := "Retenue à la source (absente)",
    rules := Wht.zeroOn [.dividend, .interest, .royalty, .services]
      "Gouvernement Princier, Mon Service Public « La fiscalité monégasque » (2025/2026) : « Le seul impôt direct perçu en Principauté est l'impôt sur les bénéfices des activités industrielles et commerciales » ; OS n° 3.152 du 19 mars 1964 (aucune retenue à la source sur les paiements à l'étranger)" }

-- provenance: property (well-formedness of the parameter record)
theorem mcWht_valid : TaxKernel.Global.Wht.wf mcWht = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impôt sur les bénéfices (pass 9)", covers := [.cit],
     run := fun args g prev =>
       mcIsbCharges g ++ (if g.entity == .company then mcWht.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["MC 1200 Impôt sur les bénéfices pass 9: Legimonaco, Internet Archive capture 2026-05-08 (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && (mcField (mcRawCompany g) "localActivity").isNone then ["the 25 % test is read on the exported share of the company's sales; royalty-collecting companies (art. 1 b)) and the option of other companies are not tested"] else [])
  ++ mcIsbNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p9cit.citTax { profit := 100000, turnover := 10000000 } == 25000
#guard p9cit.citTax { profit := 0, turnover := 10000000 } == 0
#guard mcIsbScope { sales := [{ good := .other, net := 75, exported := false }, { good := .other, net := 25, exported := true }] } == true
#guard mcIsbScope { sales := [{ good := .other, net := 76, exported := false }, { good := .other, net := 24, exported := true }] } == false
#guard mcTurnoverScope { turnover := 100000, sales := [{ good := .other, net := 24999, exported := true }] } == none
#guard mcTurnoverScope { turnover := 100000, sales := [{ good := .other, net := 25000, exported := true }] } == some true
#guard mcWht.amount { kind := .dividend, amount := 361680, toCompany := true, stakeBp := 500 } == 0
#guard mcWht.amount { kind := .interest, amount := 361680, toCompany := true } == 0
#guard mcWht.amount { kind := .royalty, amount := 100000, toCompany := true } == 0
#guard mcWht.amount { kind := .services, amount := 100000, toCompany := true } == 0

end McGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/legimonaco_isb_wb.txt: "er du 1er janvier 2020 et à 26,5 % pour les exercices ouverts à compter du 1er janvier 2021. À compter du 1er janvier 2022, le taux normal est fixé à 25 %. Article 22 🔗 Copier le texte de ce", quoted): 25 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 250,000 / 2,500,000
#guard McGlobal.Corporate.p9cit.citTax { profit := 1000000, turnover := 0 } == 250000
#guard McGlobal.Corporate.p9cit.citTax { profit := 10000000, turnover := 0 } == 2500000
-- B3 statute tests: end

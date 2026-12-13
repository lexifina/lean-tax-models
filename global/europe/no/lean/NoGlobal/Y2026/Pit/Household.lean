import NoGlobal.Y2026.Pit.Years
import NoGlobal.InboundPosting
import NoGlobal.RepresentativeExpenses
import NoGlobal.LabourMarketAllowance
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `NOTax/Household.lean` by y2026/tools/pit_copy.py (namespace NOTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# NOTax26.Household: the canonical household (contract) mapped onto Norwegian returns

* Each adult is a separate taxpayer (sktl. § 2-11 (1)). The household's capital income (interest, dividends,
  gains, rent), debt interest, IPS contributions and gifts are split equally between two adults (contract), unless
  the input names a share for adult 1 in basis points (`capitalShare1`, `debtShare1`, `pensionShare1`,
  `giftShare1`, `childcareShare1`): spouses may own capital in any proportion, and the foreldrefradrag "gis med en
  halvpart hos hver ... dersom de ikke er enige om en annen fordeling" (§ 6-48 (3)).
* Optional fields: `shareBasis` (cost of the shares, for the skjermingsfradrag § 10-12 at 3.6 %), `debtInterest`,
  `childcareCosts` (foreldrefradrag § 6-48), `bsu1`/`bsu2` (BSU saving § 16-10), `netWealth1`/`netWealth2` (for
  § 17-1 (3)), `alderspensjon1`/`alderspensjon2` (default: pension > 0 and age ≥ 67).
* Benefits: barnetrygd for each child under 18, utvidet barnetrygd for a single adult with children (nav.no).
-/

namespace NOTax26
open TaxKernel Lean

/-- Split `x` by a share for adult 1 in basis points; adult 1 gets the odd unit at 5000 (= `half1`/`half2`). -/
def shareSplit (x bp : Int) : Int × Int := (x - x * (BP - bp) / BP, x * (BP - bp) / BP)

def shareOf (c : HouseholdLine) (k : String) : Int := (c.int? k).getD 5000

/-- Foreldrefradrag cap for `n` children under 12 (SV 2025 § 6-2). -/
def foreldreCap (n : Nat) : Int := if n = 0 then 0 else foreldreFirst + foreldreNext * ((n : Int) - 1)

private def wagesOutsideInsurance (year : Nat) (adult : Adult) (raw : Json) : Int :=
  let declared := (raw.getObjValAs? Int "noWagesOutsideNorwegianSocialInsurance").toOption.getD 0
  if (year == 2025 || year == 2026) && !NoGlobal.InboundPosting.applies year raw &&
      adult.pension == 0 && adult.selfEmployment == 0 && 0 < declared && declared <= adult.wages then
    declared else 0

private def qualifyingSeafarerBoundary (year : Nat) (raw : Json) : Bool :=
  let boundary := (raw.getObjVal? TaxKernel.K.«noSeafarerCollectiveBoundary».name).toOption.getD Json.null
  let event := (boundary.getObjValAs? String "event").toOption.getD ""
  let adjacentYear := (boundary.getObjValAs? Nat "adjacentYear").toOption.getD 0
  let fullAdjacentYear := (boundary.getObjValAs? Bool "fullYearOnBoardEmployment").toOption.getD false
  let adjacentDays := (boundary.getObjValAs? Nat "qualifyingDays").toOption.getD 0
  let calendarDays := if adjacentYear == 2024 then 366 else 365
  let matchingYear := (event == "start" && adjacentYear == year + 1) ||
    (event == "end" && adjacentYear + 1 == year)
  matchingYear && (fullAdjacentYear || (130 ≤ adjacentDays && adjacentDays ≤ calendarDays))

private def seafarerDeduction (year : Nat) (taxableWages : Int) (raw : Json) : Int :=
  let cap := if year == 2025 then 83000 else if year == 2026 then 86300 else 0
  let actualDays := (raw.getObjValAs? Nat "noQualifyingSeafarerDays").toOption
  let days := actualDays.getD 0
  let sicknessDays := (raw.getObjValAs? Nat "noQualifyingSeafarerSicknessDays").toOption.getD 0
  let daysAfterSickness := if days + sicknessDays ≤ 365 then days + sicknessDays else days
  let parentalDays := (raw.getObjValAs? Nat "noQualifyingSeafarerParentalLeaveDays").toOption.getD 0
  let daysAfterParental := if daysAfterSickness + parentalDays ≤ 365 then daysAfterSickness + parentalDays else daysAfterSickness
  let unforeseenDays := (raw.getObjValAs? Nat "noQualifyingSeafarerUnforeseenDays").toOption.getD 0
  let daysAfterUnforeseen := if daysAfterParental + unforeseenDays ≤ 365 then daysAfterParental + unforeseenDays else daysAfterParental
  let shoreWork := (raw.getObjVal? TaxKernel.K.«noSeafarerMedicalShoreWork».name).toOption.getD Json.null
  let medicallyCertified := (shoreWork.getObjValAs? Bool "medicallyCertifiedInLieuOfSickLeave").toOption.getD false
  let limitedPeriod := (shoreWork.getObjValAs? Bool "limitedPeriod").toOption.getD false
  let shoreDays := if medicallyCertified && limitedPeriod then
    (shoreWork.getObjValAs? Nat "qualifyingDays").toOption.getD 0 else 0
  let countableDays := if daysAfterUnforeseen + shoreDays ≤ 365 then daysAfterUnforeseen + shoreDays else daysAfterUnforeseen
  let wages := (raw.getObjValAs? Int "noQualifyingSeafarerWages").toOption.getD 0
  let fullYearAgreement := (raw.getObjValAs? Bool "noFullYearSeafarerCollectiveAgreement").toOption.getD false
  let agreementDays := (raw.getObjValAs? Nat "noSeafarerCollectiveAverageDays").toOption.getD 0
  let agreementApplies := fullYearAgreement || qualifyingSeafarerBoundary year raw
  let meetsDays := 130 ≤ countableDays || (0 < days && agreementApplies && 130 ≤ agreementDays && agreementDays ≤ 366)
  if actualDays.isSome && days ≤ 365 && meetsDays && 0 < wages && wages ≤ taxableWages then
    min cap (wages * 30 / 100) else 0

private def fishingAllowance (year : Nat) (netIncome : Int) : Int :=
  let cap := if year == 2025 then 154000 else if year == 2026 then 160000 else 0
  min cap (netIncome * 30 / 100)

private def standaloneFishingDeduction (year : Nat) (taxableWages : Int) (withPension : Bool) (raw : Json) : Int :=
  let fishing := (raw.getObjVal? TaxKernel.K.«noStandaloneFishing».name).toOption.getD Json.null
  let principal := (fishing.getObjValAs? Bool "principalOccupation").toOption.getD false
  let actualDays := (fishing.getObjValAs? Nat "actualQualifyingDays").toOption
  let days := actualDays.getD 0
  let sicknessDays := (fishing.getObjValAs? Nat "qualifyingSicknessBenefitDays").toOption.getD 0
  let daysAfterSickness := if days + sicknessDays ≤ 365 then days + sicknessDays else days
  let travelDays := (fishing.getObjValAs? Nat "qualifyingCrewChangeTravelDays").toOption.getD 0
  let daysAfterTravel := if daysAfterSickness + travelDays ≤ 365 then daysAfterSickness + travelDays else daysAfterSickness
  let shoreWork := (fishing.getObjVal? TaxKernel.K.«temporaryCrewWorkAshore».name).toOption.getD Json.null
  let operationalPeriod := (shoreWork.getObjValAs? Bool "verifiedShortOperationalPeriod").toOption.getD false
  let shoreDays := (shoreWork.getObjValAs? Nat "qualifyingDays").toOption.getD 0
  let totalShoreDays := (shoreWork.getObjValAs? Nat "totalCrewDaysAshore").toOption.getD 0
  let mayCountShoreWork := operationalPeriod && shoreDays ≤ totalShoreDays && totalShoreDays < days
  let daysAfterShoreWork := if mayCountShoreWork && daysAfterTravel + shoreDays ≤ 365 then
    daysAfterTravel + shoreDays else daysAfterTravel
  let interruptions := (fishing.getObjVal? TaxKernel.K.«operationalInterruptions».name).toOption.getD Json.null
  let weatherDays := (interruptions.getObjValAs? Nat "qualifyingWeatherPortDays").toOption.getD 0
  let repairDays := (interruptions.getObjValAs? Nat "qualifyingEmergencyRepairDays").toOption.getD 0
  let incidentalDays := (fishing.getObjValAs? Nat "shortIncidentalFreightOrTowingDays").toOption.getD 0
  let addFishingDays (count extra : Nat) := if count + extra ≤ 365 then count + extra else count
  let daysAfterInterruptions := addFishingDays (addFishingDays daysAfterShoreWork weatherDays) repairDays
  let participationDays := addFishingDays daysAfterInterruptions incidentalDays
  let agreement := (fishing.getObjVal? TaxKernel.K.«employmentAgreement».name).toOption.getD Json.null
  let agreementApplies := (agreement.getObjValAs? Bool "verified").toOption.getD false
  let averageDays := (agreement.getObjValAs? Nat "requiredAverageDays").toOption.getD 0
  let meetsDays := 130 ≤ participationDays || (0 < days && agreementApplies && 130 ≤ averageDays && averageDays ≤ 366)
  let noOtherOccupation := (fishing.getObjValAs? Bool "noOtherOccupation").toOption.getD false
  let qualifyingOccupation := if withPension then noOtherOccupation && 130 ≤ days else principal && meetsDays
  let netWages := (fishing.getObjValAs? Int "netQualifyingWages").toOption.getD 0
  if qualifyingOccupation && actualDays.isSome && days ≤ 365 && 0 < netWages && netWages ≤ taxableWages then
    fishingAllowance year netWages else 0

private def standaloneFishingBusinessDeduction (year : Nat) (businessIncome : Int) (withPension : Bool) (raw : Json) : Int :=
  let fishing := (raw.getObjVal? TaxKernel.K.«noStandaloneFishingBusiness».name).toOption.getD Json.null
  let principal := (fishing.getObjValAs? Bool "principalOccupation").toOption.getD false
  let days := (fishing.getObjValAs? Nat "actualQualifyingDays").toOption.getD 0
  let plan := (fishing.getObjVal? TaxKernel.K.«vesselOperatingPlan».name).toOption.getD Json.null
  let responsible := (plan.getObjValAs? Bool "responsibleOwnerOrOperator").toOption.getD false
  let verified := (plan.getObjValAs? Bool "verified").toOption.getD false
  let annualDays := (plan.getObjValAs? Nat "annualFishingDays").toOption.getD 0
  let coveredPlan := responsible && verified && 130 ≤ annualDays && annualDays ≤ 366
  let boundary := (fishing.getObjVal? TaxKernel.K.«soleFishingBoundary».name).toOption.getD Json.null
  let verifiedSoleFishing := (boundary.getObjValAs? Bool "verifiedSoleFishing").toOption.getD false
  let event := (boundary.getObjValAs? String "event").toOption.getD ""
  let later := (boundary.getObjValAs? Bool "reasonableExpectationOfLaterQualification").toOption.getD false
  let earlier := (boundary.getObjValAs? Bool "qualifiedInEarlierYears").toOption.getD false
  let coveredBoundary := verifiedSoleFishing && ((event == "start" && later) || (event == "end" && earlier))
  let transport := (fishing.getObjVal? TaxKernel.K.«crewEquipmentTransport».name).toOption.getD Json.null
  let verifiedOwnerOrSkipper := (transport.getObjValAs? Bool "verifiedBoatOwnerOrSkipper").toOption.getD false
  let transportDays := (transport.getObjValAs? Nat "qualifyingDays").toOption.getD 0
  let countableDays := if verifiedOwnerOrSkipper && 0 < days && days + transportDays ≤ 365 then
    days + transportDays else days
  let agreement := (fishing.getObjVal? TaxKernel.K.«assignmentAgreement».name).toOption.getD Json.null
  let verifiedAgreement := (agreement.getObjValAs? Bool "verified").toOption.getD false
  let averageDays := (agreement.getObjValAs? Nat "requiredAverageDays").toOption.getD 0
  let coveredAgreement := verifiedAgreement && 130 ≤ averageDays && averageDays ≤ 366
  let meetsDays := 130 ≤ countableDays || (0 < days && (coveredPlan || coveredBoundary || coveredAgreement))
  let noOtherOccupation := (fishing.getObjValAs? Bool "noOtherOccupation").toOption.getD false
  let qualifyingOccupation := if withPension then noOtherOccupation && 130 ≤ days else principal && meetsDays
  let netIncome := (fishing.getObjValAs? Int "netQualifyingBusinessIncome").toOption.getD 0
  if qualifyingOccupation && days ≤ 365 && 0 < netIncome && netIncome ≤ businessIncome then
    fishingAllowance year netIncome else 0

private def combinedFishingDeduction (year : Nat) (taxableWages businessIncome : Int) (raw : Json) : Int :=
  let fishing := (raw.getObjVal? TaxKernel.K.«noCombinedFishingIncome».name).toOption.getD Json.null
  let principal := (fishing.getObjValAs? Bool "principalOccupation").toOption.getD false
  let days := (fishing.getObjValAs? Nat "actualQualifyingDays").toOption.getD 0
  let netWages := (fishing.getObjValAs? Int "netQualifyingWages").toOption.getD 0
  let netBusiness := (fishing.getObjValAs? Int "netQualifyingBusinessIncome").toOption.getD 0
  if principal && 130 ≤ days && days ≤ 365 && 0 < netWages && netWages ≤ taxableWages &&
      0 < netBusiness && netBusiness ≤ businessIncome then
    fishingAllowance year (netWages + netBusiness) else 0

private def householdUnionDuesDeduction (year : Nat) (taxableWages businessIncome : Int) (raw : Json) : Int :=
  let cap := if year == 2025 then 8250 else if year == 2026 then 8700 else 0
  let dues := (raw.getObjVal? TaxKernel.K.«noTradeUnionDues».name).toOption.getD Json.null
  let paidForFullYear := (dues.getObjValAs? Bool "paidForFullYear").toOption.getD false
  let paid := (dues.getObjValAs? Int "documentedEligibleDuesPaid").toOption.getD 0
  let verifiedCrewShare := (dues.getObjValAs? Bool "verifiedActiveCrewShareFisher").toOption.getD false
  let paidPeriod := (dues.getObjVal? TaxKernel.K.«verifiedEligiblePaidYearFraction».name).toOption.getD Json.null
  let numerator := (paidPeriod.getObjValAs? Int "numerator").toOption.getD 0
  let denominator := (paidPeriod.getObjValAs? Int "denominator").toOption.getD 0
  let scaledCap := cap * numerator
  let applicableCap := if paidForFullYear then cap else
    if 0 < numerator && numerator < denominator then
      if pos paid * denominator <= scaledCap then pos paid
      else if scaledCap % denominator == 0 then scaledCap / denominator
      else 0
    else 0
  if 0 < taxableWages || (0 < businessIncome && verifiedCrewShare) then
    min applicableCap (pos paid) else 0

private def fishingBusinessDuesDeduction (year : Nat) (businessIncome : Int) (raw : Json) : Int :=
  let fixedCap := if year == 2025 then 8250 else if year == 2026 then 8700 else 0
  let dues := (raw.getObjVal? TaxKernel.K.«noFishingBusinessDues».name).toOption.getD Json.null
  let active := (dues.getObjValAs? Bool "verifiedActiveStandaloneBusinessFisher").toOption.getD false
  let proof := (dues.getObjValAs? Bool "proofSubmittedByFilingDeadline").toOption.getD false
  let soleClaim := (dues.getObjValAs? Bool "verifiedSoleAssociationDuesClaim").toOption.getD false
  let paid := (dues.getObjValAs? Int "eligibleUnbookedVesselAndTariffDues").toOption.getD 0
  let priorPayroll := (dues.getObjValAs? Int "priorYearQualifyingPayroll").toOption.getD (-1)
  let allowed := min paid (max fixedCap (priorPayroll / 500))
  if 0 < fixedCap && active && proof && soleClaim && 0 <= priorPayroll &&
      0 < allowed && allowed <= businessIncome then allowed else 0

-- provenance: statute (expected values = numbers printed in the in-force text: skatteloven §§ 6-60, 6-61 (law/sktl_6-61_20261211.txt), §§ 6-19 (2), 6-20 (3) (law/sktl_6-19_20261211.txt), lovdata.no as amended by lov 22. des 2025 nr. 119 from inntektsåret 2026)
/-- skatteloven § 6-61 (1)-(2) (2026): "Sjøfolk gis fradrag med inntil 30 prosent av inntekten om bord, begrenset til 86 300
kroner"; work on board "til sammen minst 130 dager i samme inntektsår". Private definitions: anchored here, not in Anchors.lean. -/
theorem anchor_NOTax26_seafarerDeduction :
    seafarerDeduction 2026 1000000 (Json.mkObj [("noQualifyingSeafarerDays", toJson (130 : Nat)), ("noQualifyingSeafarerWages", toJson (1000000 : Int))]) = 86300 ∧
    seafarerDeduction 2026 200000 (Json.mkObj [("noQualifyingSeafarerDays", toJson (200 : Nat)), ("noQualifyingSeafarerWages", toJson (200000 : Int))]) = 200000 * 30 / 100 ∧
    seafarerDeduction 2026 1000000 (Json.mkObj [("noQualifyingSeafarerDays", toJson (129 : Nat)), ("noQualifyingSeafarerWages", toJson (1000000 : Int))]) = 0 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-61 (2): the 130 days of a year next to the boundary year of a collective agreement (minst 130 dager). -/
theorem anchor_NOTax26_qualifyingSeafarerBoundary :
    qualifyingSeafarerBoundary 2026 (Json.mkObj [(TaxKernel.K.«noSeafarerCollectiveBoundary».name, Json.mkObj [("event", toJson "start"), ("adjacentYear", toJson (2027 : Nat)), ("qualifyingDays", toJson (130 : Nat))])]) = true ∧
    qualifyingSeafarerBoundary 2026 (Json.mkObj [(TaxKernel.K.«noSeafarerCollectiveBoundary».name, Json.mkObj [("event", toJson "start"), ("adjacentYear", toJson (2027 : Nat)), ("qualifyingDays", toJson (129 : Nat))])]) = false := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-60 (1) (2026): fishers "i minst 130 dager" get "fradrag med inntil 30 prosent av netto arbeidsinntekt av
fisket eller fangsten, begrenset til 160 000 kroner". -/
theorem anchor_NOTax26_fishingAllowance :
    fishingAllowance 2026 1000000 = 160000 ∧ fishingAllowance 2026 100000 = 100000 * 30 / 100 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-60 (1): employed fishers, 30 % capped at 160 000 kroner, at least 130 days. -/
theorem anchor_NOTax26_standaloneFishingDeduction :
    standaloneFishingDeduction 2026 1000000 false (Json.mkObj [(TaxKernel.K.«noStandaloneFishing».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (130 : Nat)), ("netQualifyingWages", toJson (1000000 : Int))])]) = 160000 ∧
    standaloneFishingDeduction 2026 1000000 false (Json.mkObj [(TaxKernel.K.«noStandaloneFishing».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (129 : Nat)), ("netQualifyingWages", toJson (1000000 : Int))])]) = 0 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-60 (1): self-employed fishers, 30 % capped at 160 000 kroner, at least 130 days. -/
theorem anchor_NOTax26_standaloneFishingBusinessDeduction :
    standaloneFishingBusinessDeduction 2026 1000000 false (Json.mkObj [(TaxKernel.K.«noStandaloneFishingBusiness».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (130 : Nat)), ("netQualifyingBusinessIncome", toJson (1000000 : Int))])]) = 160000 ∧
    standaloneFishingBusinessDeduction 2026 1000000 false (Json.mkObj [(TaxKernel.K.«noStandaloneFishingBusiness».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (129 : Nat)), ("netQualifyingBusinessIncome", toJson (1000000 : Int))])]) = 0 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-60 (1): wages and business income from fishing together, one cap of 160 000 kroner, at least 130 days. -/
theorem anchor_NOTax26_combinedFishingDeduction :
    combinedFishingDeduction 2026 400000 400000 (Json.mkObj [(TaxKernel.K.«noCombinedFishingIncome».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (130 : Nat)), ("netQualifyingWages", toJson (400000 : Int)), ("netQualifyingBusinessIncome", toJson (400000 : Int))])]) = 160000 ∧
    combinedFishingDeduction 2026 200000 200000 (Json.mkObj [(TaxKernel.K.«noCombinedFishingIncome».name, Json.mkObj [("principalOccupation", toJson true), ("actualQualifyingDays", toJson (129 : Nat)), ("netQualifyingWages", toJson (200000 : Int)), ("netQualifyingBusinessIncome", toJson (200000 : Int))])]) = 0 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-20 (3) (2026): "Fradrag kan samlet gis med inntil 8 700 kroner eller med en forholdsmessig del av dette
beløpet når fradragsberettiget kontingent er betalt bare for en del av året". -/
theorem anchor_NOTax26_householdUnionDuesDeduction :
    householdUnionDuesDeduction 2026 500000 0 (Json.mkObj [(TaxKernel.K.«noTradeUnionDues».name, Json.mkObj [("paidForFullYear", toJson true), ("documentedEligibleDuesPaid", toJson (10000 : Int))])]) = 8700 ∧
    householdUnionDuesDeduction 2026 500000 0 (Json.mkObj [(TaxKernel.K.«noTradeUnionDues».name, Json.mkObj [("paidForFullYear", toJson false), ("documentedEligibleDuesPaid", toJson (10000 : Int)), (TaxKernel.K.«verifiedEligiblePaidYearFraction».name, Json.mkObj [("numerator", toJson (1 : Int)), ("denominator", toJson (2 : Int))])])]) = 8700 / 2 := by
  decide

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- skatteloven § 6-19 (2) (2026), dues to a fishers' trade organisation: "Fradrag kan enten gis med inntil 8 700 kroner eller
med inntil to promille av samlet utbetalt lønn". -/
theorem anchor_NOTax26_fishingBusinessDuesDeduction :
    fishingBusinessDuesDeduction 2026 100000 (Json.mkObj [(TaxKernel.K.«noFishingBusinessDues».name, Json.mkObj [("verifiedActiveStandaloneBusinessFisher", toJson true), ("proofSubmittedByFilingDeadline", toJson true), ("verifiedSoleAssociationDuesClaim", toJson true), ("eligibleUnbookedVesselAndTariffDues", toJson (30000 : Int)), ("priorYearQualifyingPayroll", toJson (0 : Int))])]) = 8700 ∧
    fishingBusinessDuesDeduction 2026 100000 (Json.mkObj [(TaxKernel.K.«noFishingBusinessDues».name, Json.mkObj [("verifiedActiveStandaloneBusinessFisher", toJson true), ("proofSubmittedByFilingDeadline", toJson true), ("verifiedSoleAssociationDuesClaim", toJson true), ("eligibleUnbookedVesselAndTariffDues", toJson (30000 : Int)), ("priorYearQualifyingPayroll", toJson (10000000 : Int))])]) = 10000000 * 2 / 1000 := by
  decide

def persons (c : HouseholdLine) : List PersonIn :=
  let two := c.isCouple
  let sp (x : Int) (k : String) : Int × Int := if two then shareSplit x (shareOf c k) else (x, 0)
  let (i1, i2) := sp c.interest "capitalShare1"
  let (d1, d2) := sp c.dividends "capitalShare1"
  let (g1, g2) := sp c.capitalGains "capitalShare1"
  let (r1, r2) := sp c.rentalIncome "capitalShare1"
  let basis := (c.int? "shareBasis").getD 0
  let (b1, b2) := sp basis "capitalShare1"
  let (di1, di2) := sp ((c.int? "debtInterest").getD 0) "debtShare1"
  let (p1, p2) := sp c.pensionContributions "pensionShare1"
  let (gf1, gf2) := sp c.charitable "giftShare1"
  let fcap := foreldreCap (c.childrenUnder foreldreAge)
  let fAllowed := min (pos ((c.int? "childcareCosts").getD 0)) fcap
  let (f1, f2) := sp fAllowed "childcareShare1"
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  let mk (a : Adult) (idx : Nat) (i d b g r di ip gf f : Int) (bsuK nwK apK : String) : PersonIn :=
    let raw := rawAdults[idx]?.getD Json.null
    let (nonTaxable, wageRate) := NoGlobal.InboundPosting.wageAssessment c.year a raw
    let verifiedWages := NoGlobal.RepresentativeExpenses.netOfVerifiedRefund c.year a.wages raw
    let taxableWages := verifiedWages - nonTaxable
    let declaredProductLevyIncome := if c.year == 2025 || c.year == 2026 then
      (raw.getObjValAs? Int "noProductLevyFishingPersonIncome").toOption.getD 0 else 0
    let unionDues := householdUnionDuesDeduction c.year taxableWages a.selfEmployment raw
    let businessDues := if a.wages == 0 && unionDues == 0 &&
        (declaredProductLevyIncome == 0 || declaredProductLevyIncome == a.selfEmployment) then
      fishingBusinessDuesDeduction c.year a.selfEmployment raw else 0
    let business := a.selfEmployment - businessDues
    let productLevyFishingPersonIncome := if businessDues > 0 && declaredProductLevyIncome > 0 then
      business else declaredProductLevyIncome
    let wageOnly := a.pension == 0 && a.selfEmployment == 0
    let seafarer := if wageOnly then seafarerDeduction c.year taxableWages raw else 0
    { age := a.age, wages := taxableWages, pension := a.pension, business := business,
      productLevyFishingPersonIncome := productLevyFishingPersonIncome,
      taWageRateOverride := wageRate,
      nonTaxablePostingWages := nonTaxable,
      wagesOutsideNorwegianInsurance := wagesOutsideInsurance c.year a raw,
      seafarerDeduction := seafarer,
      fishingDeduction := if 0 < a.selfEmployment && a.wages == 0 && 0 ≤ a.pension then
        standaloneFishingBusinessDeduction c.year business (0 < a.pension) raw
        else if 0 ≤ a.pension && a.selfEmployment == 0 && seafarer == 0 then
          standaloneFishingDeduction c.year taxableWages (0 < a.pension) raw
        else if 0 < a.selfEmployment && 0 < taxableWages && a.pension == 0 && seafarer == 0 then
          combinedFishingDeduction c.year taxableWages a.selfEmployment raw else 0,
      unionDuesDeduction := unionDues,
      interest := i, dividends := d, skjerming := skjermingsrente * pos b / BP, gains := g, rental := r,
      debtInterest := di, ips := ip, gifts := gf, foreldre := f,
      bsu := (c.int? bsuK).getD 0, netWealth := (c.int? nwK).getD 0,
      alderspensjon := (c.bool? apK).getD (decide (0 < a.pension) && decide (67 ≤ a.age)),
      chapter17ABenefit := c.year < 2025 || (raw.getObjValAs? Bool "noQualifyingChapter17ABenefit").toOption.getD false,
      spouse := two && c.married }
  let a1 := mk c.adult1 0 i1 d1 b1 g1 r1 di1 p1 gf1 f1 "bsu1" "netWealth1" "alderspensjon1"
  match c.adult2? with
  | some a => [a1, mk a 1 i2 d2 b2 g2 r2 di2 p2 gf2 f2 "bsu2" "netWealth2" "alderspensjon2"]
  | none => [a1]

def barnetrygd (c : HouseholdLine) : Int := barnetrygdYear * (c.childrenUnder 18 : Int)
def utvidet (c : HouseholdLine) : Int := if c.adults.length = 1 && c.childrenUnder 18 > 0 then utvidetYear else 0

/-- Barnetrygd by year (Stortingets vedtak "Satser for barnetrygd" under barnetrygdloven § 10, in Innst. 14 S, round 5):
* 2022 (Innst. 14 S (2021–2022) III): "barn i alderen 0 år til og med måneden før fylte 6 år med 20 112 kroner per
  år", "6 år til og med måneden før fylte 18 år med 12 648 kroner per år", "Utvidet stønad ... med 12 648 kroner per år".
* 2023 (Innst. 14 S (2022–2023) III): under 6 "1 676 kroner i måneden fra 1. januar til og med 28. februar", "1 723
  kroner" from 1 March; 6-17 "1 054 kroner i måneden fra 1. januar til og med 28. februar", "1 083 kroner" from
  1 March; utvidet "1 054 kroner per måned" January-February, "2 489 kroner per måned" from 1 March; then from
  1 July 2023 (revised budget, Innst. 490 S (2022–2023) vedtak XXXVI): "0 år til og med måneden før fylte 6 år med
  1 766 kroner per måned", "6 år til og med måneden før fylte 18 år med 1 310 kroner per måned", "utvidet barnetrygd
  ... med 2 516 kroner per måned".
* 2024 (Innst. 14 S (2023–2024) III): under 6 "21 192 kroner per år", 6-17 "18 120 kroner per år", "utvidet
  barnetrygd med 30 192 kroner per år".
Småbarnstillegg (requires full overgangsstønad) is not modelled. -/
def btChildY (y : Nat) (age : Nat) : Int :=
  if y = 2022 then (if age < 6 then 20112 else 12648)
  else if y = 2023 then (if age < 6 then 2 * 1676 + 4 * 1723 + 6 * 1766 else 2 * 1054 + 4 * 1083 + 6 * 1310)
  else if y = 2024 then (if age < 6 then 21192 else 18120)
  else 0
def barnetrygdY (c : HouseholdLine) : Int :=
  (c.children.filter (·.age < 18)).foldl (fun a k => a + btChildY c.year k.age) 0
def utvidetY (c : HouseholdLine) : Int :=
  if c.adults.length = 1 && c.childrenUnder 18 > 0 then
    (if c.year = 2022 then 12648 else if c.year = 2023 then 2 * 1054 + 4 * 2489 + 6 * 2516
     else if c.year = 2024 then 30192 else 0)
  else 0

def personDetail (k : String) (p : PersonIn) (deduction : Int) (taxYear : Option YP) : List (String × Json) :=
  let pc := match taxYear with
    | some q => pensionCreditY q p
    | none => pensionCredit p
  let limit := if sbApplies p then
    (match taxYear with
      | some q => sbTaxY q p
      | none => sbTax p)
    else -1
  let bsu := match taxYear with
    | some q => bsuCreditY q p
    | none => bsuCredit p
  let total := match taxYear with
    | some q => totalTaxY q p
    | none => totalTax p
  let yearIncomeDetail := match taxYear with
    | some q => alminneligBeforeOppY q p + oppTillegg p
    | none => alminnelig p
  let yearBaseDetail := match taxYear with
    | some q => grunnlagY q p
    | none => grunnlag p
  let (yearMunicipalDetail, yearCountyDetail, yearCommonDetail, yearTrinnDetail, yearSocialDetail) :=
    match taxYear with
    | some q =>
      let g := ordinaryBaseY q p
      ( (Schedule.flat q.kommune).tax Rule.unitDown g,
        (Schedule.flat q.fylke).tax Rule.unitDown g,
        Rule.unitDown.ofTicks (fellesskattTicksY q p),
        q.trinn.tax Rule.unitDown (personinntekt p),
        Rule.unitDown.ofTicks (taTicksY q p) )
    | none => (kommuneskatt p, fylkesskatt p, fellesskatt p, trinnskattOf p, trygdeavgift p)
  [Out.d (k ++ "personinntekt") (personinntekt p), Out.d (k ++ "minstefradrag") deduction,
   Out.d (k ++ "alminneligInntekt") yearIncomeDetail, Out.d (k ++ "grunnlag") yearBaseDetail,
   Out.d (k ++ "kommuneskatt") yearMunicipalDetail, Out.d (k ++ "fylkesskatt") yearCountyDetail,
   Out.d (k ++ "fellesskatt") yearCommonDetail, Out.d (k ++ "trinnskatt") yearTrinnDetail,
   Out.d (k ++ "trygdeavgift") yearSocialDetail, Out.d (k ++ "pensionCredit") pc,
   Out.d (k ++ "skattebegrensning") limit,
   Out.d (k ++ "bsuCredit") bsu, Out.d (k ++ "totalTax") total]

def out (oecd : Bool) (c : HouseholdLine) : Out :=
  let ps := persons c
  let hasPartYearDues := ((TaxKernel.K.«adults».arr c.raw).toList.zip ps).any fun (raw, person) =>
    let dues := (raw.getObjVal? TaxKernel.K.«noTradeUnionDues».name).toOption.getD Json.null
    let fullYear := (dues.getObjValAs? Bool "paidForFullYear").toOption.getD false
    0 < PersonIn.unionDuesDeduction person && !fullYear
  let yq := ypFor c.year
  let deductionOf (p : PersonIn) : Int :=
    match yq with
    | some q => minstY q p.wages p.pension
    | none => minstefradrag p.wages p.pension
  let single : Bool := c.adults.length == 1 && decide (c.childrenUnder 18 > 0)
  let ls := match yq with
    | some q => ps.map (fun (p : PersonIn) => linesY oecd q
        (if single then ({ p with foreldre := p.foreldre + saerfradragEnslig c.year } : PersonIn) else p))
    | none => ps.map (if oecd then linesOecd else lines)
  let central := sumInts (ls.map (·.central))
  let local_ := sumInts (ls.map (·.local_))
  let social := sumInts (ls.map (·.social))
  -- Y2026 (builder 2): patched Params.lean carries the current 2026 NAV amounts.
  let bt := if yq.isSome && c.year != 2026 then barnetrygdY c else barnetrygd c
  let ut := if yq.isSome && c.year != 2026 then utvidetY c else utvidet c
  let detailYear := if c.year = 2026 then yq else none
  let det := (ps.zip (List.range ps.length)).foldl (fun acc (p, i) => acc ++ personDetail s!"p{i+1}_" p (deductionOf p) detailYear) []
  let standardDeduction := sumInts (ps.map deductionOf)
  let taxableIncome := sumInts (ps.map (match yq with
      | some q => fun p => grunnlagY q
          (if single then { p with foreldre := p.foreldre + saerfradragEnslig c.year } else p)
      | none => grunnlag))
  let centralPrecredit := sumInts (ps.map (match yq with
    | some q => fun p => centralTaxBeforeCreditsY oecd q
        (if single then { p with foreldre := p.foreldre + saerfradragEnslig c.year } else p)
    | none => fun p => centralTaxBeforeCredits oecd p))
  let allowance := NoGlobal.LabourMarketAllowance.amount c
  Out.make c "NO" "NOK" central (localIncomeTax := local_) (employeeSocial := social) (benefits := bt + ut + allowance)
    (detail := [Out.d "cgtc" taxableIncome, Out.d "taxableIncome" taxableIncome,
      Out.d "taxBeforeCredits" centralPrecredit, Out.d "standardDeduction" standardDeduction,
      Out.d "taxYear" (c.year : Int), Out.d "barnetrygd" bt, Out.d "utvidetBarnetrygd" ut,
      Out.dStr "region" (if c.year = 2026 then "Oslo (municipal/county § 3-8 maximum rates)" else "Oslo (municipal 12.75 % + county 2.65 % at the maxima)"),
      Out.dStr "convention" (if oecd then "OECD Taxing Wages (--oecd): lines unrounded, rounded once half up"
        else "statute")] ++ det
      ++ (if 0 < allowance then [Out.d "labourMarketAllowance" allowance] else []))
    -- Y2026 (builder 2)
    (unsupported := (if c.year = 2026 then ["2026: pension-credit parameters use income-year 2026 figures; § 16-1 credit eligibility assumes a full-year qualifying alderspensjon represented by one pension input (pension degree, receipt months, residence months, AFP work reduction, foreign-pension adjustments and limited-EEA tests not modelled); § 17-1 requires noQualifyingChapter17ABenefit on the adult and uses supplied net wealth without computing the primary-home exclusion or part-year/EEA tests; joint § 17-2 assessment not modelled; § 16-10 BSU inputs cover age and deposit only, not account, institution, use of funds, home ownership or recapture. NAV child-benefit amounts use 2026 rates, but residence/legal-stay, full-year entitlement, shared-custody awards, EEA coordination and § 9 extended-benefit status and small-child supplement eligibility are not derived from inputs; 2026 Oslo municipal and county components use the § 3-8 maximum-rate default; lower council-set rates are not a model input"] else [])
      ++ (if yq.isSome && c.year != 2026 then ["2022-2024: småbarnstillegg not modelled; "
        ++ "pension-credit taper rates, skjermingsrente, IPS cap and non-minstefradrag per-person details use 2025 values"] else [])
      ++ ["formuesskatt (wealth tax) not modelled",
      "deductions not in the household: reisefradrag, særfradrag; fagforeningsfradrag beyond documented full-year employee dues"
        ++ (if ps.any (fun p => p.wages == 0 && 0 < p.unionDuesDeduction) then " and qualifying crew-share fisher dues" else "")
        ++ (if hasPartYearDues then " and documented eligible part-year dues" else ""),
      "business income: no business capital, so no skjermingsfradrag (§ 12-12)",
      "kontantstøtte and other means-tested benefits not modelled",
      "§ 17-2 joint skattebegrensning for couples not modelled (each spouse alone)"])

def country (oecd : Bool := false) : Country :=
  { code := "NO", name := "Norway (Oslo)", currency := "NOK", year := "2025", compute := out oecd }

end NOTax26

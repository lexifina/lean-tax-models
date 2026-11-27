import TwGlobal.Transfers
import TaxKernel.Global2

/-!
Taiwan resident-national cash estates with an explicit adult-family ledger.
Generated; original Chinese words,
annual publication URLs/hashes and complete conditions: ESTATE_FAMILY_REVIEW.md.
Article17: 「被繼承人遺有配偶者」; 「繼承人為直系血親卑親屬者」;
「被繼承人遺有父母者」; qualifying severe disability/serious illness adds a deduction.
Minor descendants with established completed age at death are supported by the pinned
extension. Art17 and each114/115 notice:
「每年加扣56萬元」. MOF FAQ3503:「不滿1年的以1年計算」; Civil Code12
「滿18歲為成年」, effective2023-01-01. Sources/conditions: ESTATE_MINOR_REVIEW.md.
Art17(1)(5) dependent siblings/grandparents are extended through
Both114/115 notices:
「每人56萬元」; minor siblings「每年加扣56萬元」. MOF FAQ3505:
「未成年或已成年因在校就學或身心障礙或無謀生能力過去受被繼承人扶養」;
「滿18歲為成年」; FAQ3506「年滿60歲以上或未滿60歲因沒有謀生能力」.
Art17(1)(4)「前三款所定之人」does not include these dependent classes.
Sources, dates, hashes and complete conditions: ESTATE_DEPENDENTS_REVIEW.md.
Renunciation and other adjustments remain outside scope.
-/
namespace TwGlobal.EstateFamily
open TaxKernel TaxKernel.Global Lean

structure Amounts where
  exemption : Int
  funeral : Int
  spouse : Int
  descendant : Int
  parent : Int
  disability : Int
  dependent : Int

-- Separate read publications for each year; no later-year amount is carried backwards.
def amounts (year : Nat) : Amounts :=
  if year == 2026 then
    { exemption := 13330000, funeral := 1380000, spouse := 5530000,
      descendant := 560000, parent := 1380000, disability := 6930000, dependent := 560000 }
  else
    { exemption := 13330000, funeral := 1380000, spouse := 5530000,
      descendant := 560000, parent := 1380000, disability := 6930000, dependent := 560000 }

def declaration (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? "twResidentCashEstate").toOption.getD .null

def present (g : CanonGlobal) : Bool :=
  declaration g != .null && declaration g != Json.mkObj []

def trueFact (j : Json) (key : String) : Bool :=
  (j.getObjValAs? Bool key).toOption == some true

def amount (j : Json) (key : String) : Int :=
  (j.getObjValAs? Int key).toOption.getD (-1)

def members (g : CanonGlobal) : Array Json := arrField (declaration g) "familyMembers"
def role (j : Json) : String := strField j "role"
def memberId (j : Json) : String := strField j "memberId"

def memberComplete (j : Json) : Bool :=
  ["spouse", "descendantHeir", "parent"].contains (role j) && memberId j != "" &&
  trueFact j "article17Eligible" && trueFact j "legallyAdult" &&
  (j.getObjValAs? Bool "severeDisabilityOrSeriousIllness").toOption.isSome

def dependentRole (j : Json) : Bool :=
  ["dependentSibling", "dependentGrandparent"].contains (role j)

def dependentMembers (g : CanonGlobal) : Array Json := (members g).filter dependentRole
def primaryMembers (g : CanonGlobal) : Array Json := (members g).filter (fun j => !dependentRole j)

/-- Established minor age/status; no birthday or heir entitlement is inferred. -/
def minorMemberComplete (j : Json) : Bool :=
  role j == "descendantHeir" && memberId j != "" && trueFact j "article17Eligible" &&
  (j.getObjValAs? Bool "legallyAdult").toOption == some false &&
  (j.getObjValAs? Bool "severeDisabilityOrSeriousIllness").toOption.isSome &&
  amount j "ageInCompletedYearsAtDeath" >= 0 && amount j "ageInCompletedYearsAtDeath" < 18

def minorScope (g : CanonGlobal) : Bool :=
  let d := declaration g
  (d.getObjValAs? Bool "noMinorDescendantHeirs").toOption == some false &&
  trueFact d "minorDescendantAgesAtDeathConfirmed" &&
  (primaryMembers g).any minorMemberComplete &&
  (primaryMembers g).all (fun j => minorMemberComplete j ||
    (memberComplete j &&
      ((j.getObjVal? "ageInCompletedYearsAtDeath").toOption.isNone ||
       amount j "ageInCompletedYearsAtDeath" >= 18)))

/-- Art17(2): 「繼承人中拋棄繼承權者，不適用前項第一款至第五款規定之扣除」.
MOF FAQ3502:「但配偶拋棄繼承權就不可以扣除」. Supported here only when the
spouse alone validly renounces and established adult descendant heirs remain.
No descendant substitution, minor/dependent ledger or spousal remainder claim.
Sources/version/conditions
Generated -/
def renouncedSpouseComplete (j : Json) : Bool :=
  role j == "spouse" && memberId j != "" && trueFact j "legallyAdult" &&
  (j.getObjValAs? Bool "article17Eligible").toOption == some false &&
  ["article17EligibleBeforeRenunciation", "inheritanceRenounced", "renunciationValidAndDocumented"].all (trueFact j) &&
  (j.getObjValAs? Bool "severeDisabilityOrSeriousIllness").toOption.isSome &&
  ((j.getObjVal? "ageInCompletedYearsAtDeath").toOption.isNone ||
    amount j "ageInCompletedYearsAtDeath" >= 18)

def nonRenouncingAdultComplete (j : Json) : Bool :=
  memberComplete j &&
  (j.getObjValAs? Bool "inheritanceRenounced").toOption == some false &&
  ((j.getObjVal? "ageInCompletedYearsAtDeath").toOption.isNone ||
    amount j "ageInCompletedYearsAtDeath" >= 18)

def spouseRenunciationAssessed (g : CanonGlobal) : Bool :=
  let d := declaration g
  let ms := members g
  (d.getObjValAs? Bool "noInheritanceRenunciation").toOption == some false &&
  ["spouseRenunciationFactsConfirmed", "onlySpouseRenouncedInheritance", "noMinorDescendantHeirs", "noDependentSiblingsOrGrandparents"].all (trueFact d) &&
  ms.any renouncedSpouseComplete &&
  ms.any (fun j => role j == "descendantHeir" && nonRenouncingAdultComplete j) &&
  ms.all (fun j => renouncedSpouseComplete j || nonRenouncingAdultComplete j)

def renunciationScope (g : CanonGlobal) : Bool :=
  trueFact (declaration g) "noInheritanceRenunciation" || spouseRenunciationAssessed g

def renunciationDataNeutral (g : CanonGlobal) : Bool :=
  (members g).all fun j =>
    match j.getObjVal? "inheritanceRenounced" with
    | .error _ => true
    | .ok .null => true
    | .ok (.bool false) => true
    | .ok _ => false

def spouseRenunciationClaimPresent (g : CanonGlobal) : Bool :=
  (trueFact (declaration g) "spouseRenunciationFactsConfirmed" &&
    !trueFact (declaration g) "noInheritanceRenunciation") || !renunciationDataNeutral g

def familyScope (g : CanonGlobal) : Bool :=
  (trueFact (declaration g) "noMinorDescendantHeirs" && (primaryMembers g).all memberComplete) ||
  minorScope g || spouseRenunciationAssessed g

/-- Art17(1)(5) support and dependency grounds are established input facts. -/
def dependentMemberComplete (j : Json) : Bool :=
  let age := amount j "ageInCompletedYearsAtDeath"
  let basis := strField j "dependencyBasis"
  dependentRole j && memberId j != "" && trueFact j "article17Eligible" &&
  trueFact j "supportedByDeceased" &&
  (j.getObjValAs? Bool "severeDisabilityOrSeriousIllness").toOption.isSome && age >= 0 &&
  (if age < 18 then (j.getObjValAs? Bool "legallyAdult").toOption == some false
   else trueFact j "legallyAdult") &&
  (if role j == "dependentSibling" then
    if age < 18 then basis == "minor"
    else ["education", "disability", "noEarningCapacity"].contains basis
   else age >= 18 && ((age >= 60 && basis == "age60OrAbove") || basis == "noEarningCapacity"))

def dependentFamilyScope (g : CanonGlobal) : Bool :=
  let d := declaration g
  let ds := dependentMembers g
  if trueFact d "noDependentSiblingsOrGrandparents" then ds.isEmpty else
  (d.getObjValAs? Bool "noDependentSiblingsOrGrandparents").toOption == some false &&
    trueFact d "dependentFamilyFactsAtDeathConfirmed" && !ds.isEmpty &&
    ds.all dependentMemberComplete &&
    (primaryMembers g).all (fun j => !trueFact j "legallyAdult" ||
      (j.getObjVal? "ageInCompletedYearsAtDeath").toOption.isNone ||
      amount j "ageInCompletedYearsAtDeath" >= 18)

/-- Art17(1)(8)/(9): 「應自遺產總額中扣除」, not a credit against the tax.
「死亡前，依法應納之各項稅捐、罰鍰及罰金」;「未償之債務，具有確實之證明者」.
MOF FAQ3510/3511 supply allocation/documentation conditions. Incapacity borrowing,
non-bank debts, guarantees and tax apportionment remain outside this scope.
Generated; original source/version
hashes and complete conditions-/
def liabilities (g : CanonGlobal) : Array Json := arrField (declaration g) "liabilitiesAtDeath"

def liabilityDataNeutral (g : CanonGlobal) : Bool :=
  match (declaration g).getObjVal? "liabilitiesAtDeath" with
  | .error _ => true
  | .ok .null => true
  | .ok (.arr xs) => xs.isEmpty
  | .ok _ => false

def liabilityId (j : Json) : String := strField j "liabilityId"

def liabilityComplete (j : Json) : Bool :=
  let kind := strField j "kind"
  ["unpaidBankLoan", "unpaidTax", "unpaidAdministrativeFine", "unpaidCriminalFine"].contains kind && liabilityId j != "" &&
  amount j "amountOutstandingAtDeath" > 0 &&
  ["incurredBeforeDeath", "outstandingAtDeath", "deceasedSoleLegalObligation", "lawfulObligationAtDeath", "definiteDocumentaryProof", "domesticNtdObligation", "noContingencyOrGuarantee", "notAlreadyDeductedFromGrossEstate"].all (trueFact j) &&
  (if kind == "unpaidBankLoan" then ["bankCertificateDocumentsTermDisbursementAndBalance", "creditorIdentityAndAddressDocumented", "notBorrowedDuringIncapacitatingIllness"].all (trueFact j)
   else ["legallyPayableBeforeDeath"].all (trueFact j)) &&
  (if kind == "unpaidTax" then ["noProrationOrJointReturnAllocationRequired", "notTaxOnThisInheritance"].all (trueFact j) else true)

def liabilityScope (g : CanonGlobal) : Bool :=
  let d := declaration g
  let xs := liabilities g
  if trueFact d "noDebtsUnpaidTaxesPriorGiftsOrEstateCredits" then true else
  (d.getObjValAs? Bool "noDebtsUnpaidTaxesPriorGiftsOrEstateCredits").toOption == some false &&
    trueFact d "completeLiabilitiesAtDeathConfirmed" && trueFact d "noPriorGiftsOrEstateCredits" &&
    !xs.isEmpty && xs.all liabilityComplete &&
    ((xs.toList.map liabilityId).eraseDups.length == xs.size)

def liabilitiesAssessed (g : CanonGlobal) : Bool :=
  !trueFact (declaration g) "noDebtsUnpaidTaxesPriorGiftsOrEstateCredits" && liabilityScope g

def liabilityClaimPresent (g : CanonGlobal) : Bool :=
  !liabilityDataNeutral g || trueFact (declaration g) "completeLiabilitiesAtDeathConfirmed"

/-- Act18(1):「其為軍警公教人員因執行職務死亡者，加倍計算」.
MOF FAQ3501:「申報時要檢附死亡時服務機關出具的執行任務死亡證明」.
Only the separately published2025/2026 exemption is doubled; other deductions
remain unchanged. Eligibility/certificate facts are supplied, not inferred.
Sources/version/conditions
Generated -/
def dutyDeathFacts (g : CanonGlobal) : Json :=
  (declaration g).getObjValD "article18DutyDeath"

def dutyDeathDataNeutral (g : CanonGlobal) : Bool :=
  let j := dutyDeathFacts g
  j == Json.null || j == Json.mkObj []

def dutyDeathAssessed (g : CanonGlobal) : Bool :=
  let d := declaration g
  let j := dutyDeathFacts g
  (d.getObjValAs? Bool "noExemptPropertyDutyDeathOrOtherDeduction").toOption == some false &&
    trueFact d "noExemptPropertyOrOtherDeduction" &&
    ["military", "police", "civilService", "publicEducation"].contains (strField j "personnelCategory") &&
    ["article18PersonnelStatusAtDeathConfirmed",
     "deathCausedByPerformanceOfDutiesConfirmed",
     "serviceAgencyAtDeathDeathOnDutyCertificateConfirmed"].all (trueFact j)

def dutyDeathScope (g : CanonGlobal) : Bool :=
  trueFact (declaration g) "noExemptPropertyDutyDeathOrOtherDeduction" || dutyDeathAssessed g

def complete (g : CanonGlobal) : Bool :=
  let d := declaration g
  let ms := members g
  let inheritances := g.transfers.filter (·.kind == .inheritance)
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
    (d.getObjValAs? Nat "year").toOption == some g.year &&
    ["oneDecedentCompleteDomesticCashEstate", "deceasedROCNational",
     "deceasedHabituallyResidentInTaiwan", "deathAndValuationInDeclaredYear",
     "completeArticle17Family",
     "noSpousalRemainderClaim"].all (trueFact d) &&
    (d.getObjVal? "familyMembers").toOption.any (fun v => v.getArr?.isOk) &&
    familyScope g && dependentFamilyScope g && liabilityScope g && renunciationScope g && dutyDeathScope g &&
    ((ms.toList.map memberId).eraseDups.length == ms.size) &&
    (ms.filter (fun j => role j == "spouse")).size <= 1 &&
    (ms.filter (fun j => role j == "parent")).size <= 2 &&
    amount d "grossEstateValue" >= 0 && inheritances.length == 1 &&
    inheritances.all (fun t => t.value == amount d "grossEstateValue" &&
      t.statutoryValue == t.value && t.prior.isEmpty && t.relation != .charity &&
      t.homeValue == 0 && t.businessValue == 0)

def memberDeduction (a : Amounts) (j : Json) : Int :=
  (if role j == "spouse" then a.spouse
   else if role j == "parent" then a.parent else if dependentRole j then a.dependent else a.descendant) +
  (if minorMemberComplete j then
    (18 - amount j "ageInCompletedYearsAtDeath") * a.descendant else 0) +
  (if role j == "dependentSibling" && dependentMemberComplete j &&
      amount j "ageInCompletedYearsAtDeath" < 18 then
    (18 - amount j "ageInCompletedYearsAtDeath") * a.dependent else 0) +
  (if !dependentRole j && trueFact j "severeDisabilityOrSeriousIllness" then a.disability else 0)

def nilBand (g : CanonGlobal) : Int :=
  let a := amounts g.year
  a.exemption * (if dutyDeathAssessed g then 2 else 1) + a.funeral + (members g).foldl (fun total j => total +
    (if spouseRenunciationAssessed g && renouncedSpouseComplete j then 0
     else memberDeduction a j)) 0 +
    (if liabilitiesAssessed g then
      (liabilities g).foldl (fun total j => total + amount j "amountOutstandingAtDeath") 0
     else 0)

def estate (g : CanonGlobal) : Charge :=
  -- Both annual notices: 「5,621萬元以下…10％」;「至1億1,242萬元…15％」; above「20％」.
  estateCharge "遺產稅" (Schedule.ofList [(0, 1000), (56210000, 1500), (112420000, 2000)])
    {} (nilBand g) [] (g.transfers.filter (·.kind == .inheritance))
    ((if dutyDeathAssessed g then
        "Article18(1): qualified military/police/civil-service/public-education personnel died because of performance of duties; death-on-duty certificate from service agency at death confirmed. Only the annual exemption is doubled; family/funeral/liability deductions are unchanged. Sources: owners/TW/ESTATE_DUTY_DEATH_REVIEW.md. "
      else "") ++ "遺產及贈與稅法 arts.1,12-1,13,17(1)-(4),(10),17(2),18; " ++
     (if g.year == 2026 then "2026 MOF11404671540,2025-11-27" else "2025 MOF11304671330,2024-11-28") ++
     (if spouseRenunciationAssessed g then
       "; complete resident-national domestic cash estate; valid documented spouse-only renunciation with continuing adult descendant heirs. Art17(2) denies that spouse all deductions under Art17(1)(1)-(5), including the qualifying-disability addition. MOF FAQ3502 confirms the spouse deduction exclusion. Established non-renouncing adult family deductions and any separately qualified Art17(1)(8)/(9) liabilities remain. No descendant substitution, minor/dependent family or spousal remainder claim. Sources/conditions: owners/TW/ESTATE_SPOUSE_RENUNCIATION_REVIEW.md. Existing whole-NTD convention retained."
      else if liabilitiesAssessed g then
       "; complete resident-national domestic cash estate with documented distinct liabilities at death. Art17(1)(8)/(9): actual lawful unpaid bank-loan/tax/administrative-fine/criminal-fine amounts deduct from gross estate, not from tax. MOF FAQ3510/3511: documentary proof, bank term/disbursement/balance and creditor records. No incapacity borrowing, contingencies, guarantees, tax apportionment/joint-return allocation or tax on this inheritance. Prior family deductions remain under Art17(1)(1)-(5),(10) and separately read annual114/115 notices. Original words and conditions: owners/TW/ESTATE_LIABILITIES_REVIEW.md. Existing whole-NTD convention retained."
      else if !(dependentMembers g).isEmpty then
       "; complete resident-national domestic cash estate with established dependent sibling/grandparent facts. Art17(1)(5), annual114/115 notices:560000NTD per eligible supported person; minor sibling addition560000 per remaining year to18, partial years count as one. MOF FAQ3505/3506: adult sibling education/disability/no-earning-capacity grounds; grandparent age60+ or no earning capacity. Art17(1)(4) disability addition remains confined to spouse/descendant heirs/parents. Renunciation and other relief excluded. Sources and full conditions: owners/TW/ESTATE_DEPENDENTS_REVIEW.md. Existing whole-NTD convention retained."
      else if minorScope g then
       "; complete resident-national domestic cash estate and family ledger with established minor descendant ages at death. Article17(1)(2), annual114/115 publications: base560000NTD plus560000 per remaining year to majority18; partial years count as one (official MOF FAQ3503, Civil Code12 effective2023-01-01). Qualified disability addition retained. No renunciation, dependent siblings/grandparents, other relief or spousal remainder claim. Sources and conditions: Existing whole-NTD assessment convention retained."
      else
       "; complete resident-national domestic cash estate and adult-family ledger. Spouse, descendant heirs and parents; qualified severe disability/serious illness. No renunciation, minors, dependent siblings/grandparents, other relief or spousal remainder claim. Annual figures and original words: Existing whole-NTD assessment convention retained."))

def ordinaryNotes (g : CanonGlobal) : List String :=
  if !present g then [] else if spouseRenunciationClaimPresent g &&
      (!complete g || !spouseRenunciationAssessed g) then
    ["Resident cash estate: spouse renunciation assessment unresolved. Establish valid documented spouse-only renunciation, explicit current ineligibility, preceding eligibility and continuing eligible adult descendant heirs. All estate prerequisites and non-renouncing adult-family facts must be complete. No new renunciation calculation is applied; preceding charges remain estimates."]
  else if spouseRenunciationAssessed g && complete g then
    ["Resident cash estate: documented spouse renunciation assessed under Article17(2); no spouse or spouse qualifying-disability deduction. Established remaining adult-family deductions and any separately supported documented liabilities remain. Descendant substitution, minors, dependent siblings/grandparents, spousal remainder and other adjustments remain separate."]
  else if liabilityClaimPresent g &&
      (!complete g || (!liabilityDataNeutral g && !liabilitiesAssessed g)) then
    ["Resident cash estate: liability assessment unresolved. Supply a complete documented list of supported lawful obligations at death, explicit absence=false and no prior gifts/credits. Bank proof, incapacity exclusion and tax allocation restrictions must be established. No new liability deduction is added; a contradictory legacy absence declaration preserves its preceding family estimate."]
  else if !complete g &&
      trueFact (declaration g) "dependentFamilyFactsAtDeathConfirmed" then
    ["Resident cash estate: family assessment unresolved. Supported sibling/grandparent records require explicit absence=false, actual support, established ages and legal dependency grounds, and every preceding estate prerequisite. The fallback estimate does not establish the requested deductions."]
  else if !complete g then
    if trueFact (declaration g) "minorDescendantAgesAtDeathConfirmed" then
      ["Resident cash estate: family assessment unresolved. A complete minor-descendant ledger needs Boolean noMinorDescendantHeirs=false, established completed ages at death from0 through17, eligible descendant status and all ordinary estate facts. Adult records retain their existing requirements. The fallback estimate does not establish the requested family deductions."]
    else
      ["Resident cash estate: family assessment unresolved. Supply a complete matching-year resident-national cash estate and unique eligible adult-family records, including explicit disability status and all ordinary-scope facts. The fallback estate estimate does not establish the requested family deductions."]
  else if liabilitiesAssessed g then
    ["Resident cash estate: Article17 documented liabilities deducted from the estate base alongside the established family deductions. This is not a tax credit. Prior gifts, estate credits, special property adjustments, other debts, guarantees, incapacity borrowing and tax apportionment remain separate."]
  else if !(dependentMembers g).isEmpty then
    ["Resident cash estate: Article17 family deductions assessed from the complete ledger, including eligible supported siblings/grandparents and minor sibling additions. Qualifying-disability additions apply only to spouse/descendant heirs/parents. Renunciation, noncash property and other adjustments remain separate."]
  else if minorScope g then
    ["Resident cash estate: Article17 family deductions assessed, including minor descendant additions from established completed ages at death. Recipient relationship does not establish family membership. Renunciation limits, dependent siblings/grandparents, noncash property and other deductions remain separate."]
  else
    ["Resident cash estate: Article17 adult-family deductions assessed from the complete declared estate and family ledger. Recipient relationship alone is not used to infer surviving family. Minor additions, renunciation limits, dependent siblings/grandparents, noncash property and other deductions remain separate."]

def notes (g : CanonGlobal) : List String :=
  ordinaryNotes g ++
    (if !present g || dutyDeathDataNeutral g then []
     else if complete g && dutyDeathAssessed g then
       ["Resident cash estate: Article18 duty-death exemption assessed. The applicable annual exemption alone is doubled; all independently established ordinary deductions and restrictions remain."]
     else
       ["Resident cash estate: Article18 duty-death assessment unresolved. Establish qualifying personnel status, causal duty-related death, service-agency-at-death certificate, explicit legacy absence=false and no other exempt property/deductions. No additional exemption is inferred; preceding charges remain estimates."])

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.name != TwGlobal.Transfers.inhF.name then f else
      { f with run := fun args g previous =>
          let original := f.run args g previous
          if !complete g then original else
          [estate g] ++ original.filter (fun c => c.tax != "遺產稅") }
    unsupported := fun args g =>
      ((m.unsupported args g).filter fun s => !complete g ||
        s != "deductions for spouse (553萬), descendants, funeral costs (art. 17) not modelled") ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end TwGlobal.EstateFamily

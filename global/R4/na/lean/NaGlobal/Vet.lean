import NaGlobal.CompensationAssessment
import TaxKernel.Keys
import TaxKernel.KeyRead
import NaGlobal.FamilyIds

namespace NaGlobal.Vet
open Lean TaxKernel TaxKernel.Global

def fact (record : Json) (key : String) : Option Bool :=
  (record.getObjVal? key).toOption.bind fun value => value.getBool?.toOption

def criteria (record : Json) (keys : List String) : Option Bool :=
  let values := keys.map (fact record)
  if values.contains (some false) then some false
  else if values.contains none then none else some true

def municipalCouncilExempt (record : Json) : Option Bool := do
  if (record.getObjVal? TaxKernel.K.«legalClass».name).isOk && jsonText record "legalClass" != "namibianStatutoryLocalAuthority" then none else
    let name := (jsonText record "municipalCouncilOf").trimAscii.toString.toLower
    let partOne ← match name with
      | "swakopmund" | "walvis bay" | "windhoek" => some true
      | "gobabis" | "grootfontein" | "hentiesbaai" | "keetmanshoop" | "mariental" | "okahandja"
      | "omaruru" | "otjiwarongo" | "outjo" | "tsumeb" => some false
      | _ => none
    if (record.getObjVal? TaxKernel.K.«inPartIOfSchedule1».name).isOk && fact record "inPartIOfSchedule1" != some partOne then none
    else if partOne && (record.getObjVal? TaxKernel.K.«effectiveMinisterialExemption».name).isOk && fact record "effectiveMinisterialExemption" != some false then none
    else some (!partOne)

def institutionKeys : String → Option (List String)
  | "namibianPublicServiceOfficeMinistryAgency" | "namibianCabinet" | "namibianNationalAssembly"
  | "namibianNationalCouncil" | "namibianJudiciary" | "namibianStatutoryRegionalCouncil" => some []
  | "publicEducation" => some ["providesInstructionOrEducationServices", "governmentOwned", "governmentFunded", "educationalPurpose"]
  | "faithBased" => some ["promotionOfReligionMainObjective", "writtenFaithConstitutionAndAdherence", "constitutionalIncomeRestriction"]
  | "charitable" => some ["charitablePurposeAndActivities", "writtenConstitution", "constitutionalPropertyAndIncomeRestriction", "noMemberDistribution", "membersHelpConstitutionalBeneficiaries", "registrationRequirementsMet"]
  | "privateEducation" => some ["privateEducationalInstitution", "educationTrainingCoreInFoundingDocument", "registeredWithAllRelevantAuthorities"]
  | "diplomaticMission" => some ["listedInDiplomaticPrivilegesActSection2_1"]
  | "donorOrganisationOrAgency" => some ["developmentAidMainObjective"]
  | "nonprofitVoluntaryOrNGO" => some ["annexCVoluntaryOrNGODefinition", "writtenConstitution", "registrationRequirementsMet", "membersHelpConstitutionalBeneficiaries", "constitutionalIncomeRestriction"]
  | "nonprofitNonvoluntary" => some ["annexCNonvoluntaryPurpose", "establishedByActOfParliament", "registrationRequirementsMet", "compulsoryMembership", "skillsDevelopment", "membersBenefitFromSkillsDevelopment"]
  | _ => none

def exempt (employer : Json) : Option Bool :=
  let record := (employer.getObjVal? TaxKernel.K.«vetEmployer».name).toOption.getD Json.null
  if (record.getObjVal? TaxKernel.K.«municipalCouncilOf».name).isOk then municipalCouncilExempt record else
  match jsonText record "legalClass" with
  | "" => if record == Json.null || record == Json.mkObj [] then some false else none
  | "other" | "publicEnterprise" => some ((fact record "effectiveMinisterialExemption").getD false)
  | "namibianStatutoryLocalAuthority" => (fact record "inPartIOfSchedule1").map (!·)
  | kind => (institutionKeys kind).bind (criteria record)

def companyRecord (input : CanonGlobal) : Json :=
  (input.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Json.null

def companyExempt (input : CanonGlobal) : Option Bool := Id.run do
  let record := companyRecord input
  let direct := exempt record
  let notice := record.getObjValD TaxKernel.K.«ecfAssessment».name
  if jsonText notice "method" != "statePublicService" || direct == some true then return direct
  let identity := record.getObjValD TaxKernel.K.«vetEmployer».name
  if identity != Json.null && identity != Json.mkObj [] then return none
  return if (NaGlobal.CompensationAssessment.checkStateNotice input.year notice).isOk then some true else none

def missing (label : String) : String :=
  s!"3000 VET levy: {label}: employer classification or qualifying facts incomplete (GN 67/2021 para. 4 and Annexure C); no charge computed"

def exactAmount : Json → Option Rat
  | .num number => some (mkRat number.mantissa (10 ^ number.exponent))
  | _ => none

structure WorkerShare where
  amount : Rat := 0
  reachesThreshold : Bool := false
  note : Option String := none
  deriving Inhabited

def joinedInstitutionStatus (first second : Json) : Option (Option Bool) := Id.run do
  let absent := fun record => record == Json.null || record == Json.mkObj []
  let kind := jsonText (if absent first then second else first) "legalClass"
  let some keys := institutionKeys kind | return none
  for record in [first, second] do
    if !absent record && (jsonText record "legalClass" != kind || (record.getObjVal? TaxKernel.K.«municipalCouncilOf».name).isOk) then return none
  let mut evidence := Json.mkObj []
  for key in keys do
    for record in [first, second] do
      if let .ok value := record.getObjVal? key then
        if !value.getBool?.isOk then return some none
        if let .ok other := evidence.getObjVal? key then
          if other != value then return some none
        evidence := evidence.setObjVal! key value
  return some (criteria evidence keys)

def share (input : CanonGlobal) (adult : Adult) (index : Nat) (status : Option Bool) : WorkerShare := Id.run do
  let record := adultJson input index
  if status == some true then return {}
  let declared := (record.getObjVal? TaxKernel.K.«vetEmployeeRemuneration».name).toOption
  if adult.wages ≤ 0 && declared.isNone then return {}
  let warn := fun (why : String) => ({ note := some s!"3000 VET levy: adult {index + 1}: {why}; worker share not computed (GN 67/2021 paras. 1, 3, 5)" } : WorkerShare)
  let payrollKey := (record.getObjVal? TaxKernel.K.«employerPayroll».name).toOption
  let payroll := payrollKey.bind exactAmount
  if payrollKey.isSome && payroll.isNone then return warn "employer payroll must be a numeric NAD amount"
  if let some value := payroll then
    if value < 0 && value != -1 then return warn "employer payroll cannot be negative"
  let stated := declared.bind exactAmount
  if let some total := payroll then
    if total ≥ 0 && total < 1000000 then
      if stated.getD 0 > total then return warn "stated employee remuneration exceeds the employer's entire payroll for this period"
      return {}
  if declared.isSome && (stated.isNone || stated.getD 0 < 0) then return warn "employee remuneration from this employer must be a nonnegative NAD amount"
  let amount := stated.getD ((exactAmount (record.getObjValD TaxKernel.K.«wages».name)).getD adult.wages)
  if amount ≤ 0 then return {}
  if status.isNone then return { note := some (missing s!"adult {index + 1}") }
  if payroll.getD (-1) ≥ 0 && amount > payroll.getD 0 then
    return warn "employee remuneration for this employer and financial year is not established: the attributed amount exceeds the employer's entire payroll"
  return { amount := amount, reachesThreshold := payroll.getD (-1) < 0 && stated.getD 0 ≥ 1000000 }

def checkedShares (input : CanonGlobal) : List WorkerShare := Id.run do
  let key := fun (index : Nat) => (adultJson input index).getObjVal? TaxKernel.K.«vetEmployerPeriodKey».name
  let firstKey := (key 0).toOption.bind (·.getStr?.toOption)
  let linked := input.household.adults.length == 2 && !(firstKey.getD "").trimAscii.toString.isEmpty && firstKey == (key 1).toOption.bind (·.getStr?.toOption)
  let common := if linked then joinedInstitutionStatus ((adultJson input 0).getObjValD TaxKernel.K.«vetEmployer».name) ((adultJson input 1).getObjValD TaxKernel.K.«vetEmployer».name) else none
  let status := fun index => common.getD (exempt (adultJson input index))
  let shares := input.household.adults.zipIdx.map fun (adult, index) => share input adult index (status index)
  let [first, second] := shares | return shares
  let council := fun (index : Nat) => (jsonText ((adultJson input index).getObjValD TaxKernel.K.«vetEmployer».name) "municipalCouncilOf").trimAscii.toString.toLower
  let marked := (key 0).isOk || (key 1).isOk
  let sameCouncil := !(council 0).isEmpty && council 0 == council 1
  if marked then
    if !linked then return shares
  else if !sameCouncil then return shares
  let employer := if sameCouncil then "same municipal employer" else "same employer and financial period"
  let inconsistent := [0, 1].map fun (index : Nat) => ({ note := some s!"3000 VET levy: adult {index + 1}: facts for the {employer} do not reconcile; no share computed (GN 67/2021 paras. 1, 3, 5)" } : WorkerShare)
  if marked && (!(council 0).isEmpty && !(council 1).isEmpty && !sameCouncil ||
      status 0 != status 1) then return inconsistent
  if status 0 != some false || status 1 != some false then return shares
  let reported := fun (index : Nat) field => exactAmount ((adultJson input index).getObjValD field)
  let firstTotal := (reported 0 "employerPayroll").getD (-1)
  let secondTotal := (reported 1 "employerPayroll").getD (-1)
  let total := max firstTotal secondTotal
  let stated := fun (index : Nat) => max 0 ((reported index "vetEmployeeRemuneration").getD 0)
  if (firstTotal ≥ 0 && secondTotal ≥ 0 && firstTotal != secondTotal) || (total ≥ 0 && stated 0 + stated 1 > total) ||
      (total ≥ 1000000 && first.amount + second.amount > total) then return inconsistent
  if total ≥ 0 && total < 1000000 then return [{}, {}]
  let confirmed := fun (index : Nat) => ((adultJson input index).getObjVal? TaxKernel.K.«vetEmployeeRemuneration».name).isOk
  if total ≥ 1000000 || (confirmed 0 && confirmed 1 && first.amount + second.amount ≥ 1000000) then
    return [{ first with reachesThreshold := firstTotal < 0 }, { second with reachesThreshold := secondTotal < 0 }]
  return shares

def levyHousehold (input : CanonGlobal) : CanonGlobal :=
  let shares := checkedShares input
  let adults := (input.household.adults.zip shares).map fun (adult, part) => { adult with wages := part.amount.floor }
  let raw := input.household.raw
  let rows := ((TaxKernel.K.«adults».arr raw).toList.zip shares).map fun (record, part) =>
    if part.reachesThreshold then record.setObjVal! TaxKernel.K.«employerPayroll».name (toJson (1000000 : Int)) else
    match exactAmount (record.getObjValD TaxKernel.K.«employerPayroll».name) with
    | some amount => record.setObjVal! TaxKernel.K.«employerPayroll».name (toJson amount.floor)
    | none => record
  let eligibility := if (raw.getObjVal? TaxKernel.K.«adults».name).isOk then raw.setObjVal! TaxKernel.K.«adults».name (.arr rows.toArray) else raw
  { input with household := { input.household with adults := adults, raw := eligibility } }

def employerPayroll (input : CanonGlobal) : Except String Rat := do
  let record := companyRecord input
  let supplied := exactAmount (record.getObjValD TaxKernel.K.«payroll».name)
  let ordinary := supplied.getD input.company.payroll
  let .ok schedule := record.getObjVal? TaxKernel.K.«vetIncludedExpensePayments».name | return ordinary
  let .arr payments := schedule | throw "included expense payments must be an array"
  if payments.isEmpty then return ordinary
  let some gross := supplied | throw "a gross employer payroll including the listed payments is required"
  if gross < 0 then throw "gross employer payroll cannot be negative"
  let mut included : Rat := 0
  let mut repaid : Rat := 0
  let mut seen : List String := []
  for payment in payments do
    let key := (jsonText payment "paymentId").trimAscii.toString
    if key.isEmpty || seen.contains key then throw "each included payment needs a distinct nonempty identifier"
    seen := key :: seen
    let some amount := exactAmount (payment.getObjValD TaxKernel.K.«amount».name) | throw "each included amount must be a nonnegative NAD amount"
    let some actual := exactAmount (payment.getObjValD TaxKernel.K.«actualEmployeeExpenseRepaid».name) | throw "the amount repaying actual employee expenditure in the course of employment must be established"
    if amount < 0 || actual < 0 || actual > amount then throw "the repayment must be between zero and the included payment"
    if actual > 0 && actual < amount then throw "a mixed payment is not wholly a reimbursement; its remaining remuneration classification is unresolved"
    included := included + amount
    repaid := repaid + actual
  if included > gross then throw "listed payments exceed the employer payroll that includes them"
  return gross - repaid

def family (original : Family) : Family :=
  if (original.id == some NaGlobal.FamilyIds.fam3000VocationalEducationAndTrainingLev) then
    { original with run := fun args input previous =>
        if input.entity != .company then original.run args input previous
        else if companyExempt input != some false then []
        else match employerPayroll input with
          | .error _ => []
          | .ok payroll =>
            let gross := (exactAmount ((companyRecord input).getObjValD TaxKernel.K.«payroll».name)).getD input.company.payroll
            let lines := original.run args { input with company := { input.company with payroll := payroll.floor } } previous
            if payroll == gross then lines else lines.map fun line =>
                { line with statute := line.statute ++ "; GN 67/2021 para. 1; Income Tax Act, Schedule 2 Part I para. 1, remuneration exclusion (v): whole repayments of actual employee expenditure in the course of employment excluded" } }
  else if (original.id == some NaGlobal.FamilyIds.fam3000VetLevyEmployerOfHouseholdWages) then
    { original with run := fun args input previous =>
        let proven := (checkedShares input).zipIdx.filterMap fun (part, index) =>
          if part.reachesThreshold then some s!"adult {index + 1} wages" else none
        (original.run args (levyHousehold input) previous).map fun line =>
          if proven.contains line.event then { line with statute := line.statute ++ "; identified remuneration or payroll for this employer establishes the threshold, not necessarily its total annual payroll" } else line }
  else original

def notes (input : CanonGlobal) (prior : List String) : List String :=
  if input.entity == .company then
    if companyExempt input == some true then prior else
      match employerPayroll input with
      | .error issue => prior ++ [s!"3000 VET levy: company: {issue}; levy not computed (GN 67/2021 para. 1; Income Tax Act Schedule 2 Part I para. 1(v))"]
      | .ok payroll => if payroll >= 1000000 && (companyExempt input).isNone then prior ++ [missing "company"] else prior
  else Id.run do
    let remaining := NaGlobal.vetLevyHhLevy.unknown (levyHousehold input)
    let removed := (NaGlobal.vetLevyHhLevy.unknown input).filter fun note => !remaining.contains note
    let unresolved := (checkedShares input).filterMap (·.note)
    let added := remaining.filter fun note => !(NaGlobal.vetLevyHhLevy.unknown input).contains note && !prior.contains note
    return (prior.filter fun note => !removed.contains note) ++ added ++ unresolved

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families.map family, unsupported := fun args input => notes input (original.unsupported args input) }

def model26 (original : GlobalModel) : GlobalModel :=
  let current := model original
  { current with unsupported := fun args input => Id.run do
      let existing := current.unsupported args input
      let wages : Bool := if input.entity == .company then 0 < input.company.payroll else input.household.adults.any (0 < ·.wages)
      if !wages then return existing
      let compensation := "2200 Employees' Compensation Fund: assessment not computed; employee coverage, employer exemptions and the Commission's assessment according to estimated risk and cost of accidents are not established by payroll alone (Employees' Compensation Act 30/1941 ss. 3, 69, 70)"
      let missingPayroll := NaGlobal.vetLevyHhLevy.unknown (levyHousehold input)
      return existing ++ ((compensation :: missingPayroll).filter fun note => !existing.contains note) }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry => if (toString entry.year) == "2026" then model26 entry else entry }

end NaGlobal.Vet

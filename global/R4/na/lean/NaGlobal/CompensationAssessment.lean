import NaGlobal.Social
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NaGlobal.CompensationAssessment
open Lean TaxKernel TaxKernel.Global

/-- L057 (reviewer D5 2026-12-12): the employer's stated legal class (`vetEmployer.legalClass`) as far as the s. 70 test
reads it; was a String compared with "namibianPublicServiceOfficeMinistryAgency". Any other stated class is `other`
(it does not confirm State public-service employment, as before). -/
inductive NaEmployerClass where
  | unstated | publicServiceOfficeMinistryAgency | other (text : String)
  deriving Repr, BEq, Inhabited
def NaEmployerClass.ofString : String → NaEmployerClass
  | "" => .unstated | "namibianPublicServiceOfficeMinistryAgency" => .publicServiceOfficeMinistryAgency | s => .other s

structure Employer where
  label : String
  facts : Json
  company : Bool
  wages : Int
  councilEmployer : Bool := false
  stateEmployment : Bool := false
  statedEmployerClass : NaEmployerClass := .unstated

def namesCouncil (identity : Json) : Bool :=
  ["namibianStatutoryLocalAuthority", "namibianStatutoryRegionalCouncil"].contains (TaxKernel.K.«legalClass».str identity) ||
    !(TaxKernel.K.«municipalCouncilOf».str identity).trimAscii.toString.isEmpty

def employers (input : CanonGlobal) : List Employer :=
  if input.entity == .company then
    let record := input.raw.getObjValD TaxKernel.K.«company».name
    let identity := record.getObjValD TaxKernel.K.«vetEmployer».name
    [{ label := "company", facts := record.getObjValD TaxKernel.K.«ecfAssessment».name, company := true, wages := input.company.payroll, councilEmployer := namesCouncil identity }]
  else input.household.adults.zipIdx.map fun (adult, index) =>
    let record := adultJson input index
    let identity := record.getObjValD TaxKernel.K.«vetEmployer».name
    { label := s!"adult {index + 1}", facts := record.getObjValD TaxKernel.K.«ecfAssessment».name, company := false, wages := adult.wages,
      councilEmployer := namesCouncil identity, statedEmployerClass := NaEmployerClass.ofString (TaxKernel.K.«legalClass».str identity),
      stateEmployment := TaxKernel.K.«activityKind».str record == "namibianStatePublicServiceEmploymentOnly" } -- Employees' Compensation Act s. 70

def noticeMinimum (record : Json) : Except String (Option JsonNumber) := do
  let .ok value := record.getObjVal? TaxKernel.K.«minimumAmount».name | return none
  let .num amount := value | throw "the stated Commission minimum must be a nonnegative amount"
  if amount.mantissa < 0 then throw "the stated Commission minimum must be a nonnegative amount"
  return some amount

def nonnegativeNumber? : Json → Option Rat
  | .num amount => if amount.mantissa < 0 then none else some (mkRat amount.mantissa (10 ^ amount.exponent))
  | _ => none

def method (employer : Employer) : String := Id.run do
  let data := employer.facts
  if employer.stateEmployment then return "statePublicService"
  let stated := TaxKernel.K.«method».str data
  if stated != "" then return stated
  if !(data.getObjVal? TaxKernel.K.«assessedClasses».name).isOk then
    if TaxKernel.K.«assessmentDate».str data == "" || (!(data.getObjVal? TaxKernel.K.«coveredWages».name).isOk && !(data.getObjVal? TaxKernel.K.«perEmployeeWages».name).isOk) || !(data.getObjVal? TaxKernel.K.«ratePerMillion».name).isOk then return ""
  let .ok (some amount) := noticeMinimum data | return "unknownMinimum"
  return if amount.mantissa == 0 then "percentageOnly" else "percentageWithMinimum"

def title := "Employees' Compensation Fund assessment"

def wageBase (employer : Employer) : Except String Rat := do
  let data := employer.facts
  let aggregate := nonnegativeNumber? (data.getObjValD TaxKernel.K.«coveredWages».name)
  let maximum : Rat := 70600
  if let .ok schedule := data.getObjVal? TaxKernel.K.«perEmployeeWages».name then
    if !employer.company then throw "per-employee schedule is for an employer assessment, not an individual share"
    let .arr entries := schedule | throw "per-employee annual wage schedule must be an array"
    let mut total : Rat := 0
    for entry in entries do
      let some wages := nonnegativeNumber? entry | throw "each covered employee needs a nonnegative annual wage amount"
      total := total + min wages maximum
    if (data.getObjVal? TaxKernel.K.«coveredWages».name).isOk && aggregate != some total then throw "stated covered aggregate differs from the capped per-employee schedule"
    return total
  let some wages := aggregate | throw "covered wages for the assessment must be a nonnegative amount"
  return if employer.company then wages else min wages maximum

def classAmounts (employer : Employer) (schedule : Json) : Except String (Rat × Rat) := do
  if !employer.company then throw "a class schedule describes an employer assessment, not an individual worker's share"
  let .arr entries := schedule | throw "assessed classes must be an array"
  if entries.isEmpty then throw "the complete class schedule is empty"
  let data := employer.facts
  let mut labels : List String := []
  let mut base : Rat := 0
  let mut weighted : Rat := 0
  for entry in entries do
    let label := (TaxKernel.K.«classId».str entry).trimAscii.toString
    if label.isEmpty || labels.contains label then throw "each assessed class needs a distinct nonempty local label"
    labels := label :: labels
    if (entry.getObjVal? TaxKernel.K.«assessmentDate».name).isOk && TaxKernel.K.«assessmentDate».str entry != TaxKernel.K.«assessmentDate».str data then throw "class entries must belong to the same assessment"
    if (entry.getObjVal? TaxKernel.K.«method».name).isOk && TaxKernel.K.«method».str entry != "percentageOnly" then throw "alternative or class-specific minimum methods cannot be consolidated"
    if let some amount ← noticeMinimum entry then
      if amount.mantissa != 0 then throw "a class-specific minimum cannot be treated as an employer minimum"
    if (entry.getObjVal? TaxKernel.K.«perEmployeeWages».name).isOk then throw "class inputs need final disjoint covered bases, not overlapping individual wage lists"
    let some wages := nonnegativeNumber? (entry.getObjValD TaxKernel.K.«coveredWages».name) | throw "each class needs a nonnegative final covered wage base"
    let some rate := nonnegativeNumber? (entry.getObjValD TaxKernel.K.«ratePerMillion».name) | throw "each class needs a nonnegative Commission rate per million"
    if (data.getObjVal? TaxKernel.K.«ratePerMillion».name).isOk && nonnegativeNumber? (data.getObjValD TaxKernel.K.«ratePerMillion».name) != some rate then throw "the stated uniform rate disagrees with the assessed classes"
    base := base + wages
    weighted := weighted + wages * rate
  if (data.getObjVal? TaxKernel.K.«coveredWages».name).isOk || (data.getObjVal? TaxKernel.K.«perEmployeeWages».name).isOk then
    if (← wageBase employer) != base then throw "class wages do not reconcile to the employer's covered total"
  return (base, weighted)

def checkStateNotice (year : Nat) (data : Json) : Except String Unit := do
  if (data.getObjVal? TaxKernel.K.«assessedClasses».name).isOk then throw "a stated class assessment conflicts with the State public-service exemption"
  for key in ["ratePerMillion", "minimumAmount"] do
    if let .ok value := data.getObjVal? key then
      if value.getInt?.toOption != some 0 then throw "stated rate or minimum conflicts with State public-service exemption"
  if let .ok value := data.getObjVal? TaxKernel.K.«assessmentDate».name then
    let some (noticeYear, _, _) := value.getStr?.toOption.bind isoYmd? | throw "invalid date on the stated State public-service assessment"
    if noticeYear != year then throw "State public-service assessment is not for this model year of issue"

def assessment (year : Nat) (employer : Employer) : Except String Charge := do
  let form := method employer
  let data := employer.facts
  let bearer := if employer.company then Bearer.entity else Bearer.employer
  let line := fun (base amount : Int) (law : String) => charge .sscEmployer title base id (fun _ => amount)
    (event := employer.label) (bearer := bearer) (level := .social) (statute := "Employees' Compensation Act 30/1941 " ++ law)
  if form == "statePublicService" then
    if employer.councilEmployer then throw "the named council is a separate employer; the State public-service capacity under s. 70 is not established"
    if employer.stateEmployment then
      if employer.statedEmployerClass != NaEmployerClass.unstated && employer.statedEmployerClass != NaEmployerClass.publicServiceOfficeMinistryAgency then
        throw "the stated employer class does not confirm employment exclusively in the State public service"
      if data != Json.null && !data.getObj?.isOk then throw "invalid assessment record accompanying the State public-service employment"
      if let .ok stated := data.getObjVal? TaxKernel.K.«method».name then
        if stated.getStr?.toOption != some form then throw "stated assessment method conflicts with the State public-service employment"
    checkStateNotice year data
    return line 0 0 "s. 70: no assessment payable by the State in respect of employees in the employ of the public service; s. 74 contributions are separate"
  if form == "" then throw "employee coverage and applicable Commission assessment not established by wages alone"
  if form == "unknownMinimum" then throw "whether the Commission imposed a minimum is not stated"
  if form != "percentageOnly" && form != "percentageWithMinimum" then throw "Commission assessment method not classified"
  let some (noticeYear, _, _) := isoYmd? (TaxKernel.K.«assessmentDate».str data) | throw "valid date of the applicable Commission assessment not given"
  if noticeYear != year then throw "Commission assessment is not for this model year of issue"
  let floor := (← noticeMinimum data).getD (0 : JsonNumber)
  if form == "percentageWithMinimum" && !employer.company then throw "an employer minimum cannot be apportioned to an individual employee from that employee's wages"
  if form == "percentageWithMinimum" && floor.mantissa == 0 then throw "positive minimum levied by the Commission is not given"
  if form == "percentageOnly" && floor.mantissa > 0 then throw "positive employer minimum conflicts with the stated percentage-only assessment"
  let display := fun (amount : Rat) => divR .halfUp amount.num amount.den
  let rounded := fun (weighted : Rat) => max (display (weighted / 1000000)) (numToInt floor)
  if let .ok schedule := data.getObjVal? TaxKernel.K.«assessedClasses».name then
    let (covered, weighted) ← classAmounts employer schedule
    return line (display covered) (rounded weighted) ("ss. 68(2), 69(1)-(6), 71: separate class wage totals at the rates fixed by the Commission; reg. 4(a)-(c), GN 251/2013: disjoint covered bases after each employee's annual wage limit" ++
      (if floor.mantissa > 0 then s!"; single Commission minimum for the employer N${floor}" else ""))
  let covered ← wageBase employer
  let statedRate := data.getObjValD TaxKernel.K.«ratePerMillion».name
  let some rate := nonnegativeNumber? statedRate | throw "a nonnegative rate fixed by the Commission is required"
  let due := rounded (covered * rate)
  let scope := if employer.company then "employer assessment" else "part of employer's percentage-only assessment attributable to the stated employee"
  return line (display covered) due (s!"ss. 68, 69(1)-(6), 71: {scope}; Commission rate {statedRate} per million on covered assessment-period wages" ++
    (if !employer.company || (data.getObjVal? TaxKernel.K.«perEmployeeWages».name).isOk then "; reg. 4(a)-(c), GN 251/2013: annual assessable wages limited separately per employee" else "") ++
    (if form == "percentageWithMinimum" then s!"; Commission minimum N${floor}" else ""))

def family : Family :=
  { name := "2200 " ++ title, covers := [.sscEmployer], run := fun _ input _ =>
      (employers input).filterMap fun employer => if method employer == "" then none else (assessment input.year employer).toOption }

def notes (input : CanonGlobal) (previous : List String) : List String := Id.run do
  let entries := employers input
  if !(entries.any fun employer => method employer != "") then return previous
  let relevant := entries.filter fun employer => method employer != "" || employer.wages > 0
  let updated := relevant.filterMap fun employer =>
    match assessment input.year employer with
    | .error reason => some s!"2200 Employees' Compensation Fund: {employer.label}: {reason}; not computed"
    | .ok _ => if method employer == "statePublicService" then some s!"2200 Employees' Compensation Fund: {employer.label}: s. 70 exempts the assessment only; separate s. 74 obligations of an employer individually liable are not computed" else none
  return (previous.filter fun message => !message.startsWith "2200 Employees' Compensation Fund") ++ updated

def model (original : GlobalModel) : GlobalModel :=
  { original with families := original.families ++ [family], unsupported := fun args input => notes input (original.unsupported args input) }

def dated (models : DatedModel) : DatedModel :=
  { base := model models.base, years := models.years.map fun entry => if (toString entry.year) == "2026" then model entry else entry }

end NaGlobal.CompensationAssessment

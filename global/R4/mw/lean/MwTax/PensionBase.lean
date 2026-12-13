import MwTax.Basic
import MwTax.FarmIncome
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MwTax.PensionBase
open TaxKernel

private inductive PeriodState where
  | conflict | domesticSplit
  | permitEarlier | permitIncomplete | permitSplit
  | officeEarlier | officeInvalid
  | absent | exempt | earlier | invalid
  deriving BEq

private def periodState (year : Nat) (period : Lean.Json) : PeriodState :=
  if period == .null || period == Lean.Json.mkObj [] then .absent else
    let first := TaxKernel.K.«from».str period
    let last := TaxKernel.K.«through».str period
    if !Global.validDate first || !Global.validDate last || first > last ||
        Global.dateYear? first != some year || Global.dateYear? last != some year then .invalid
    else if year == 2025 && first < "2025-07-04" then .earlier
    else if year == 2025 || year == 2026 then .exempt else .invalid

private def engagementState (year : Nat) (period : Lean.Json) : PeriodState :=
  let state := periodState year period
  let engagement := TaxKernel.K.«engagedOn».str period
  let office := TaxKernel.K.«office».str period
  if ["MW:president", "MW:firstVicePresident", "MW:secondVicePresident", "MW:memberOfParliament", "MW:councillor"].contains office then
    let hasEngagement := ((period.getObjVal? TaxKernel.K.«engagedOn».name).toOption.getD .null) != .null
    if state == .invalid || (hasEngagement && (!Global.validDate engagement || engagement > TaxKernel.K.«from».str period)) then .officeInvalid
    else if state == .earlier then .officeEarlier else state
  else if state == .absent || state == .invalid then state else
    let threshold := TaxKernel.K.«retirementAgeReachedOn».str period
    if !Global.validDate engagement || !Global.validDate threshold || engagement > TaxKernel.K.«from».str period then .invalid
    else if engagement > threshold then state else .absent

private def priorScope (year : Nat) (record : Lean.Json) : PeriodState × Bool :=
  let householdWork := (record.getObjVal? TaxKernel.K.«mwDomesticEmploymentPeriod».name).toOption.getD .null
  let employment := (record.getObjVal? TaxKernel.K.«mwEmploymentEngagement».name).toOption.getD .null
  let domestic := periodState year householdWork
  let employmentPeriod := periodState year employment
  let engagement := engagementState year employment
  if [.exempt, .earlier].contains domestic && [.exempt, .earlier].contains employmentPeriod &&
      ["from", "through"].any (fun key => Global.strField householdWork key != Global.strField employment key) then (.conflict, false)
  else if domestic == .exempt then (domestic, false)
  else if engagement == .exempt then (engagement, true)
  else if domestic == .earlier then (domestic, false)
  else if engagement == .earlier then (engagement, true)
  else if engagement == .officeEarlier || engagement == .officeInvalid then (engagement, true)
  else if domestic == .invalid then (domestic, false) else (engagement, true)

private def permitState (year : Nat) (permit : Lean.Json) : PeriodState := Id.run do
  if !permit.getObj?.isOk || permit == Lean.Json.mkObj [] then return .absent
  let origin := ((permit.getObjVal? TaxKernel.K.«foreignOrigin».name).bind (·.getBool?)).toOption
  let kind := TaxKernel.K.«permitKind».str permit
  if origin == some false || kind == "none" || kind == "other" then return .absent
  let timing := periodState year permit
  let validFrom := TaxKernel.K.«validFrom».str permit
  let validThrough := TaxKernel.K.«validThrough».str permit
  if origin != some true || TaxKernel.K.«workCountry».str permit != "MW" || kind != "temporaryEmployment" ||
      ![.earlier, .exempt].contains timing || !Global.validDate validFrom || !Global.validDate validThrough ||
      validThrough < validFrom then return .permitIncomplete
  let first := TaxKernel.K.«from».str permit
  let last := TaxKernel.K.«through».str permit
  if validThrough < first || last < validFrom then return .absent
  if timing == .earlier then return .permitEarlier
  if first < validFrom || validThrough < last then return .permitSplit
  return .exempt

private def employeeScope (year : Nat) (record : Lean.Json) : PeriodState × Bool := Id.run do
  let domestic := (record.getObjVal? TaxKernel.K.«mwDomesticEmploymentPeriod».name).toOption.getD .null
  let first := TaxKernel.K.«from».str domestic
  let last := TaxKernel.K.«through».str domestic
  if (year == 2025 || year == 2026) && Global.validDate first && Global.validDate last &&
      Global.dateYear? first == some 2025 && Global.dateYear? last == some 2026 then
    if ["mwEmploymentEngagement", "mwEmploymentPermitPeriod"].any (fun key =>
        let other := (record.getObjVal? key).toOption.getD .null
        other != .null && other != Lean.Json.mkObj [] &&
          (TaxKernel.K.«from».str other != first || TaxKernel.K.«through».str other != last)) then
      return (.conflict, false)
    return (if first < "2025-07-04" then .domesticSplit else .exempt, false)
  let prior := priorScope year record
  let permit := (record.getObjVal? TaxKernel.K.«mwEmploymentPermitPeriod».name).toOption.getD .null
  if !permit.getObj?.isOk || permit == Lean.Json.mkObj [] then return prior
  let dated := fun period => [PeriodState.earlier, .exempt].contains (periodState year period)
  if dated permit && ["mwDomesticEmploymentPeriod", "mwEmploymentEngagement"].any (fun key =>
      let other := (record.getObjVal? key).toOption.getD .null
      dated other && ["from", "through"].any (fun field => Global.strField other field != Global.strField permit field)) then
    return (.conflict, false)
  if prior.1 == .conflict || prior.1 == .exempt then return prior
  let state := permitState year permit
  if state == .absent then return prior
  return (state, false)

def employmentScopeNotes (canon : HouseholdLine) : List String :=
  if !(canon.bool? "w5Contrib").getD true then [] else
    let states := (TaxKernel.K.«adults».arr canon.raw).toList.map (employeeScope canon.year)
    (if states.contains (.officeEarlier, true) then
      ["Employee occupational pension: the public-office pay includes time before the 4 July 2025 Order. The contribution for that worker is not assessed, not determined exempt."] else []) ++
    (if states.contains (.officeInvalid, true) then
      ["Employee occupational pension: the public-office pay period or engagement date is invalid. Give a complete pay period in the rule year; a stated engagement must not follow its start. The contribution for that worker is not assessed."] else []) ++
    (if states.contains (.permitEarlier, false) then
      ["Employee occupational pension: the permit-related pay includes time before the 4 July 2025 Order. The contribution for that worker is not assessed."] else []) ++
    (if states.contains (.permitIncomplete, false) then
      ["Employee occupational pension: the reported facts do not establish foreign origin, work in Malawi and a valid Temporary Employment Permit for a dated employment period. The contribution for that worker is not assessed."] else []) ++
    (if states.contains (.permitSplit, false) then
      ["Employee occupational pension: the Temporary Employment Permit covers only part of the reported pay period. Separate the remuneration by period; the contribution for that worker is not assessed."] else []) ++
    (if states.contains (.earlier, false) then
      ["Employee occupational pension: the domestic employment period includes time before the 4 July 2025 Order. The contribution for that worker is not assessed, not determined exempt."] else []) ++
    (if states.contains (.domesticSplit, false) then
      ["Employee occupational pension: the reported domestic employment spans both rule years and begins before the 4 July 2025 Order. Separate the pay for the earlier period; this worker's contribution is unassessed."] else []) ++
    (if states.contains (.invalid, false) then
      ["Employee occupational pension: domestic employment requires a complete, ordered period in the rule year. The ordinary calculation is retained; exemption was not determined."] else []) ++
    (if states.contains (.earlier, true) then
      ["Employee occupational pension: employment after the employer's retirement age includes pay before the 4 July 2025 Order. The contribution for that worker is not assessed, not determined exempt."] else []) ++
    (if states.contains (.invalid, true) then
      ["Employee occupational pension: the engagement, employer retirement-age date and pay-period dates are incomplete or inconsistent. The ordinary calculation is retained; exemption was not determined."] else []) ++
    (if states.contains (.conflict, false) then
      ["Employee occupational pension: the periods given for the same worker do not match. That worker's contribution is not assessed; separate the employment amounts."] else [])

def adjustment (canon : HouseholdLine) : Int :=
  if !(canon.bool? "w5Contrib").getD true then 0 else
  sumInts ((canon.adults.zip (TaxKernel.K.«adults».arr canon.raw).toList).map fun (person, record) =>
    let base := TaxKernel.K.«socialContributionAssessmentBase».int record
    match (employeeScope canon.year record).1 with
    | .exempt | .earlier | .conflict | .domesticSplit | .permitEarlier | .permitIncomplete | .permitSplit | .officeEarlier | .officeInvalid => -(pensionEmployee.amount person.wages)
    | _ => if base > 0 then pensionEmployee.amount base - pensionEmployee.amount person.wages else 0)

def out (canon : HouseholdLine) : Out :=
  let prior := MwTax.out canon
  let delta := adjustment canon
  let notes := employmentScopeNotes canon ++ MwTax.FarmIncome.notes canon
  if delta == 0 && notes.isEmpty then prior else
    let amount := prior.employeeSocial + delta
    { prior with employeeSocial := amount, unsupported := prior.unsupported ++ notes, detail := prior.detail.map fun line =>
      if line.1 == "pensionActEmployee" then Out.d line.1 amount else line }

def country : Country := { MwTax.country with compute := out, computeWith := fun _ => out }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unchanged (canon : HouseholdLine) (neutral : adjustment canon = 0) (noNotes : employmentScopeNotes canon = [])
    (noFarm : MwTax.FarmIncome.notes canon = []) :
    out canon = MwTax.out canon := by
  simp [out, neutral, noNotes, noFarm]

end MwTax.PensionBase

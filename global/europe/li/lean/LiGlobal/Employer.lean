import LiGlobal.Payroll

namespace LiGlobal.Employer
open TaxKernel TaxKernel.Global Lean

private def additionalWages (entity : CanonGlobal) (index : Nat) : Bool :=
  entity.incomes.any fun income => income.kind == .wages && income.amount != 0 && income.person == index

private def why (entity : CanonGlobal) (adult : Adult) (index : Nat) : Option String := Id.run do
  let raw := ((arrField entity.household.raw "adults")[index]?).getD .null
  if entity.entity == .company || entity.company.payroll > 0 then
    return some "household and company payroll cannot be reconciled per employment"
  if additionalWages entity index then return some "additional wage items require per-employment coverage and pay periods"
  if boolField entity.household.raw "nonResident" then return some "applicable insurance state for nonresident employment not established"
  for key in ["socialContributionAssessmentBase", "foreignWorkdays", "wagesForWorkAbroad"] do
    if raw.getObjValD key != .null && (raw.getObjValD key).getNat?.isOk == false then
      return some "nonnegative pay or foreign-work measurement not established"
  match (raw.getObjValD "age").getNat? with
  | .error _ => return some "year-end age not specified"
  | .ok _ => pure ()
  let duration := raw.getObjValD "employmentDays"
  if duration != .null && duration != toJson (0 : Nat) && duration != toJson (365 : Nat) then
    return some "annual covered pay and employment period not established (ALVG Art. 4, 30)"
  if raw.getObjValD "employments" != .null && (raw.getObjValD "employments").getArr?.isOk == false then
    return some "employment list not established"
  return Payroll.employmentReason adult raw

private def family (year : String) : Family :=
  { name := "AHV / IV / FAK / ALV Arbeitgeberbeiträge", covers := [], run := fun _ entity _ =>
      entity.household.adults.zipIdx.filterMap fun (adult, index) =>
        if adult.wages <= 0 || (why entity adult index).isSome then none else
          let eligible := adult.age >= 18 && adult.age < 65
          let statute := "AHVG Art. 34, 36, 38, 47-48; IVG Art. 27; " ++ (if year == "2026" then "FZEG" else "FZG") ++ " Art. 44-45; ALVG Art. 3-4, 30"
          some (charge .sscEmployer "AHV / IV / FAK / ALV Arbeitgeberbeiträge" adult.wages
            (fun wages => if eligible then wages else 0)
            (fun wages => divR .halfUp (wages * 680 + min wages LiTax.alvCeiling * 50) BP)
            (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := statute)) }

private def issues (entity : CanonGlobal) : List String := Id.run do
  let active := entity.household.adults.any (fun adult => adult.wages > 0) || entity.company.payroll > 0 ||
    entity.incomes.any (fun income => income.kind == .wages && income.amount != 0)
  if !active then return []
  let mut reasons := ["2200 Employer contributions: administration, accident, health and occupational pension costs not computed"]
  if entity.company.payroll > 0 then reasons := reasons ++ ["2200 Employer contributions: aggregate company payroll does not establish covered wages per job, age or period"]
  for (adult, index) in entity.household.adults.zipIdx do
    if adult.wages > 0 then
      if let some text := why entity adult index then reasons := reasons ++ [s!"2200 Employer contributions: adult {index + 1}: {text}"]
  if entity.incomes.any (fun income => income.kind == .wages && income.amount != 0) then
    reasons := reasons ++ ["2200 Employer contributions: additional wage items are not allocated to verified jobs"]
  return reasons

def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family model.year], unsupported := fun args entity =>
      (model.unsupported args entity).filter (fun text => !text.startsWith "2200 Employer social contributions and payroll taxes: not modelled (incomplete: not read") ++ issues entity }

end LiGlobal.Employer

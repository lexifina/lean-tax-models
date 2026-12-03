import LiGlobal.Payroll

namespace LiGlobal.Employer
open TaxKernel TaxKernel.Global Lean

private def additionalWages (entity : CanonGlobal) (index : Nat) : Bool :=
  entity.incomes.any fun income => income.kind == .wages && income.amount != 0 && income.person == index

private def why (year : String) (entity : CanonGlobal) (adult : Adult) (index : Nat) : Option String := Id.run do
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
  if Payroll.statedPeriod raw && (!Payroll.localPeriod entity.raw || Municipal.limitedResidence entity entity.household) then
    return some "applicable insurance state for dated employment not established"
  if (Payroll.coveredPay year raw adult.wages).isNone then
    return some "annual covered pay and employment period not established (ALVG Art. 4, 30)"
  if raw.getObjValD "employments" != .null && (raw.getObjValD "employments").getArr?.isOk == false then
    return some "employment list not established"
  return Payroll.employmentReason year entity.household.raw adult raw

private def family (year : String) : Family :=
  { name := "AHV / IV / FAK / ALV Arbeitgeberbeiträge", covers := [], run := fun _ entity _ =>
      entity.household.adults.zipIdx.flatMap fun (adult, index) =>
        if adult.wages <= 0 || (why year entity adult index).isSome then [] else
          let raw := ((arrField entity.household.raw "adults")[index]?).getD .null
          let retMonth := if adult.age == 65 then Payroll.retirementMonth? raw else none
          let eligible := (adult.age >= 18 && adult.age < 65) || retMonth.isSome
          let statute := "AHVG Art. 34, 36, 38, 47-48; IVG Art. 27; " ++ (if year == "2026" then "FZEG" else "FZG") ++ " Art. 44-45; ALVG Art. 3-4, 30"
          let amount := fun wage insured event => charge .sscEmployer "AHV / IV / FAK / ALV Arbeitgeberbeiträge" wage
            (fun wages => if eligible then wages else 0)
            -- 2 Dec 2026: AHVG Art. 49bis Abs. 2 (the employer owes the Verwaltungskostenbeitrag)
            -- and AHVV Art. 66 "5 % aller Versicherungsbeiträge": 5 % of the AHV/IV/FAK contributions of both sides
            -- (4.7 % + 4.9 % + 1.9 % = 11.5 %), i.e. 0.575 % of the wage, added to the employer's 6.80 %.
            (fun wages => divR .halfUp (wages * 6800 + wages * 575 + min wages insured * 500) (10 * BP))
            (event := event) (level := .social) (bearer := .employer) (statute := statute ++ (if Payroll.statedPeriod raw then Payroll.periodSource else ""))
          if Payroll.hasJobList raw then
            ((Payroll.allocatedJobs year raw adult.wages).getD []).zipIdx.map fun (job, number) =>
              amount job.wages job.insured s!"adult {index + 1} employment {number + 1}"
          else match retMonth with
            | some m =>
              let w := divR .halfUp (adult.wages * m) 12
              [amount w (min w (min LiTax.alvCeiling (m * 10500))) s!"adult {index + 1}"]
            | none => [amount adult.wages ((Payroll.coveredPay year raw adult.wages).getD 0) s!"adult {index + 1}"] }

private def issues (year : String) (entity : CanonGlobal) : List String := Id.run do
  let reports := fun index => Payroll.hasJobList (((arrField entity.household.raw "adults")[index]?).getD .null)
  let active := entity.household.adults.zipIdx.any (fun (adult, index) => adult.wages > 0 || reports index) || entity.company.payroll > 0 ||
    entity.incomes.any (fun income => income.kind == .wages && income.amount != 0)
  if !active then return []
  let mut reasons := ["2200 Employer contributions: administration, accident, health and occupational pension costs not computed"]
  if entity.company.payroll > 0 then reasons := reasons ++ ["2200 Employer contributions: aggregate company payroll does not establish covered wages per job, age or period"]
  for (adult, index) in entity.household.adults.zipIdx do
    if adult.wages > 0 || reports index then
      if let some text := why year entity adult index then reasons := reasons ++ [s!"2200 Employer contributions: adult {index + 1}: {text}"]
  if entity.incomes.any (fun income => income.kind == .wages && income.amount != 0) then
    reasons := reasons ++ ["2200 Employer contributions: additional wage items are not allocated to verified jobs"]
  return reasons

def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family model.year], unsupported := fun args entity =>
      (model.unsupported args entity).filter (fun text => !text.startsWith "2200 Employer social contributions and payroll taxes: not modelled (incomplete: not read") ++ issues model.year entity }

end LiGlobal.Employer

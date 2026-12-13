import LiGlobal.Payroll
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LiGlobal.Employer
open TaxKernel TaxKernel.Global Lean

private def additionalWages (entity : CanonGlobal) (index : Nat) : Bool :=
  entity.incomes.any fun income => income.kind == .wages && income.amount != 0 && income.person == index

private def why (year : String) (entity : CanonGlobal) (adult : Adult) (index : Nat) : Option String := Id.run do
  let raw := ((TaxKernel.K.«adults».arr entity.household.raw)[index]?).getD .null
  if entity.entity == .company || entity.company.payroll > 0 then
    return some "household and company payroll cannot be reconciled per employment"
  if additionalWages entity index then return some "additional wage items require per-employment coverage and pay periods"
  if TaxKernel.K.«nonResident».bool entity.household.raw then return some "applicable insurance state for nonresident employment not established"
  for key in ["socialContributionAssessmentBase", "foreignWorkdays", "wagesForWorkAbroad"] do
    if raw.getObjValD key != .null && (raw.getObjValD key).getNat?.isOk == false then
      return some "nonnegative pay or foreign-work measurement not established"
  match (raw.getObjValD TaxKernel.K.«age».name).getNat? with
  | .error _ => return some "year-end age not specified"
  | .ok _ => pure ()
  if Payroll.statedPeriod raw && (!Payroll.localPeriod entity.raw || Municipal.limitedResidence entity entity.household) then
    return some "applicable insurance state for dated employment not established"
  if (Payroll.coveredPay year raw adult.wages).isNone then
    return some "annual covered pay and employment period not established (ALVG Art. 4, 30)"
  if raw.getObjValD TaxKernel.K.«employments».name != .null && (raw.getObjValD TaxKernel.K.«employments».name).getArr?.isOk == false then
    return some "employment list not established"
  return Payroll.employmentReason year entity.household.raw adult raw

private def family (year : String) : Family :=
  { name := "AHV / IV / FAK / ALV Arbeitgeberbeiträge", covers := [.sscEmployer], run := fun _ entity _ =>  -- L033 (reviewer D3): it computes 2200
      entity.household.adults.zipIdx.flatMap fun (adult, index) =>
        if adult.wages <= 0 || (why year entity adult index).isSome then [] else
          let raw := ((TaxKernel.K.«adults».arr entity.household.raw)[index]?).getD .null
          let retMonth := if adult.age == 65 then Payroll.retirementMonth? raw else none
          let eligible := (adult.age >= 18 && adult.age < 65) || retMonth.isSome
          let statute := "AHVG Art. 34, 36-38, 47-48, 49bis Abs. 2; AHVV Art. 66; IVG Art. 27; " ++ (if year == "2026" then "FZEG" else "FZG") ++ " Art. 44-45; ALVG Art. 3-4, 30"
          let vkBp : Int := if year == "2026" then 585 else 575
          let amount := fun wage insured event => charge .sscEmployer "AHV / IV / FAK / ALV Arbeitgeberbeiträge" wage
            (fun wages => if eligible then wages else 0)
            -- AHVG Art. 49bis Abs. 2 (employer owes Verwaltungskostenbeitrag) and AHVV Art. 66 ("5 % aller Versicherungsbeiträge"):
            -- 2025: 5 % of 11.5 % (AHV 8.25 % + IV 1.35 % + FAK 1.9 %) = 0.575 % (575 per 100,000);
            -- 2026: 5 % of 11.7 % (AHV 8.25 % + IV 1.35 % + FAK 2.1 %, LGBl. 2025 Nr. 7) = 0.585 % (585 per 100,000),
            -- added to employer's 6.80 % (AHV 4.225 % + IV 0.675 % + FAK 1.9 %) plus 0.50 % capped ALV.
            (fun wages => divR .halfUp (wages * (6800 + vkBp) + min wages insured * 500) (10 * BP))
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
  let reports := fun index => Payroll.hasJobList (((TaxKernel.K.«adults».arr entity.household.raw)[index]?).getD .null)
  let active := entity.household.adults.zipIdx.any (fun (adult, index) => adult.wages > 0 || reports index) || entity.company.payroll > 0 ||
    entity.incomes.any (fun income => income.kind == .wages && income.amount != 0)
  if !active then return []
  let mut reasons := ["2200 Employer contributions: accident, health and occupational pension costs not computed"]
  if entity.company.payroll > 0 then reasons := reasons ++ ["2200 Employer contributions: aggregate company payroll does not establish covered wages per job, age or period"]
  for (adult, index) in entity.household.adults.zipIdx do
    if adult.wages > 0 || reports index then
      if let some text := why year entity adult index then reasons := reasons ++ [s!"2200 Employer contributions: adult {index + 1}: {text}"]
  if entity.incomes.any (fun income => income.kind == .wages && income.amount != 0) then
    reasons := reasons ++ ["2200 Employer contributions: additional wage items are not allocated to verified jobs"]
  return reasons

def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family (toString model.year)], unsupported := fun args entity =>
      (model.unsupported args entity).filter (fun text => !text.startsWith "2200 Employer social contributions and payroll taxes: not modelled (grade C: not read in the P4 pass") ++ issues (toString model.year) entity }

end LiGlobal.Employer

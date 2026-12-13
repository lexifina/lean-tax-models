import SzGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SzGlobal.EnpfScope
open Lean TaxKernel TaxKernel.Global

def covered (household : HouseholdLine) : Bool := household.bool? "w5Contrib" != some false

def nonCitizen (household : HouseholdLine) (index : Nat) : Bool :=
  let record := (TaxKernel.K.«adults».arr household.raw).toList.getD index Json.null
  jsonBool? record "national" == some false

def hasIneligibleWages (household : HouseholdLine) : Bool :=
  household.adults.zipIdx.any fun (adult, index) => adult.wages > 0 && nonCitizen household index

def employerHousehold (household : HouseholdLine) : HouseholdLine :=
  { household with adults := household.adults.zipIdx.map fun (adult, index) =>
      if nonCitizen household index then { adult with wages := 0 } else adult }

def pitWithEligibility (pit : List String → HouseholdLine → Json) (annual monthly : Int → Int)
    (args : List String) (household : HouseholdLine) : Json :=
  if !covered household || !hasIneligibleWages household then pit args household else
    let fund := if household.bool? "szEnpfAnnualCap" == some true then annual else monthly
    let deductions := household.adults.zipIdx.map fun (adult, index) =>
      (index, if nonCitizen household index then 0 else fund adult.wages)
    let netWages := deductions.foldl (fun current (index, amount) =>
      if amount == 0 then current else MF.addWages current index (-amount)) household
    let result := pit args { netWages with raw := netWages.raw.setObjVal! TaxKernel.K.«w5Contrib».name (.bool false) }
    let employee := toJson (isum (deductions.map (·.2)))
    let detail := (result.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«enpf».name employee
    (result.setObjVal! TaxKernel.K.«employeeSocial».name employee).setObjVal! TaxKernel.K.«detail».name detail

def missingCompanyHeadcount (entity : CanonGlobal) : Bool :=
  entity.entity == .company && entity.company.payroll > 0 && entity.company.employees == 0

private def companyNotes (entity : CanonGlobal) : List String :=
  if missingCompanyHeadcount entity then
    ["2200 Eswatini ENPF employer contribution not modelled: positive company payroll with no usable employee count"]
  else if entity.entity == .company && entity.company.payroll > 0 && entity.company.employees > 1 then
    ["2200 Employer ENPF estimated from aggregate payroll and employee count; individual monthly wages are not modelled (grade C)"]
  else []

def withEligibility (family : Family) : Family :=
  if !family.isFamily SzGlobal.enpf && !family.isFamily SzGlobal.Y2026.Social.enpf26 then family else
    { family with run := fun args entity previous =>
        if missingCompanyHeadcount entity then []
        else if entity.entity != .household then family.run args entity previous
        else if !covered entity.household then []
        else if hasIneligibleWages entity.household then
          family.run args { entity with household := employerHousehold entity.household } previous
        else family.run args entity previous }

def scope (annual monthly : Int → Int) (year : GlobalModel) : GlobalModel :=
  { year with
    pit := pitWithEligibility year.pit annual monthly
    families := year.families.map withEligibility
    unsupported := fun args entity => year.unsupported args entity ++ companyNotes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with
    base := scope SzTax.enpf.amount SzTax.enpfMonthly model.base
    years := model.years.map fun year =>
      if (toString year.year) == "2026" then scope SzTax26.enpf.amount SzTax26.enpfMonthly year else year }

end SzGlobal.EnpfScope

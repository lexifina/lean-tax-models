import SzGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SzGlobal.WageRecords
open TaxKernel TaxKernel.Global

private def ordinary (household : HouseholdLine) (income : Income) : Bool :=
  !income.foreign && income.amount > 0 && income.person < household.adults.length

def addRecords (entity : CanonGlobal) (household : HouseholdLine) : HouseholdLine :=
  if entity.entity != .household then household else
    entity.incomes.foldl (fun current income =>
      if income.kind == .wages && ordinary current income then
        MF.addWages current income.person income.amount
      else current) household

def withWages (entity : CanonGlobal) : CanonGlobal :=
  { entity with household := addRecords entity entity.household }

def wageFamily (family : Family) : Family :=
  if !family.isFamily SzGlobal.enpf && !family.isFamily SzGlobal.Y2026.Social.enpf26 then family else
    { family with run := fun args entity previous => family.run args (withWages entity) previous }

private def employerHousingNotes (entity : CanonGlobal) : List String :=
  if entity.entity == .household && (TaxKernel.K.«adults».arr entity.household.raw).any (fun adult =>
      match adult.getObjVal? TaxKernel.K.«employerHousingValue».name with
      | .ok (.num amount) => amount.mantissa > 0
      | _ => false) then
    ["1100 Separate employer-provided housing valuation is not modelled (grade C)"]
  else []

private def wageNotes (entity : CanonGlobal) : List String :=
  if entity.entity == .household && entity.incomes.any (fun income =>
      income.kind == .wages && income.amount != 0 && !ordinary entity.household income) then
    ["1100 Separate wage records outside the ordinary domestic wage route are not modelled (grade C)"]
  else []

def scope (year : GlobalModel) : GlobalModel :=
  { year with
    route := fun entity => addRecords entity (year.route entity)
    families := year.families.map wageFamily
    unsupported := fun args entity =>
      year.unsupported args (withWages entity) ++ employerHousingNotes entity ++ wageNotes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := scope model.base, years := model.years.map scope }

end SzGlobal.WageRecords

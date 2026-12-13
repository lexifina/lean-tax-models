import SzGlobal.MF

namespace SzGlobal.BusinessIncomeRecords
open TaxKernel TaxKernel.Global

private def hasDomesticRecipient (household : HouseholdLine) (income : Income) : Bool :=
  !income.foreign && income.person < household.adults.length

def addRecords (entity : CanonGlobal) (household : HouseholdLine) : HouseholdLine :=
  if entity.entity != .household then household else
    entity.incomes.foldl (fun current income =>
      if income.kind == .selfEmployment && income.amount != 0 && hasDomesticRecipient current income then
        MF.addSE current income.person income.amount
      else current) household

private def notes (entity : CanonGlobal) : List String :=
  if entity.entity == .household && entity.incomes.any (fun income =>
      income.kind == .selfEmployment && income.amount != 0 && !hasDomesticRecipient entity.household income) then
    ["1100 Separate business-income records with a foreign source or no matching household adult are not modelled (grade C)"]
  else []

def dated (model : DatedModel) : DatedModel :=
  let scope (year : GlobalModel) : GlobalModel :=
    { year with
      route := fun entity => addRecords entity (year.route entity)
      unsupported := fun args entity => year.unsupported args entity ++ notes entity }
  { model with base := scope model.base, years := model.years.map scope }

end SzGlobal.BusinessIncomeRecords

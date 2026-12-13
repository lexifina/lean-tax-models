import SzGlobal.MF

namespace SzGlobal.PensionRecords
open TaxKernel TaxKernel.Global

def ordinary (entity : CanonGlobal) (income : Income) : Bool :=
  income.amount > 0 && !income.foreign && income.person < entity.household.adults.length &&
    (adultNationality entity income.person).resident != some false

def addRecords (entity : CanonGlobal) (household : HouseholdLine) : HouseholdLine :=
  if entity.entity != .household then household else
    entity.incomes.foldl (fun current income =>
      if income.kind == .pension && ordinary entity income then
        StackField.pension.addTo current income.person income.amount
      else current) household

def notes (entity : CanonGlobal) : List String :=
  if entity.entity == .household && entity.incomes.any (fun income =>
      income.kind == .pension && income.amount != 0 && !ordinary entity income) then
    ["1100 Eswatini pension records outside ordinary domestic positive income for a household adult not modelled"]
  else []

def scope (year : GlobalModel) : GlobalModel :=
  { year with
    route := fun entity => addRecords entity (year.route entity)
    unsupported := fun args entity => year.unsupported args entity ++ notes entity }

def dated (model : DatedModel) : DatedModel :=
  { model with base := scope model.base, years := model.years.map scope }

end SzGlobal.PensionRecords

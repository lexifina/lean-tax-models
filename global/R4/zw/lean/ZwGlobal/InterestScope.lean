import TaxKernel.Global2.MultiYear

namespace ZwGlobal.InterestScope
open TaxKernel.Global

private def interestNotes (g : CanonGlobal) : List String :=
  if g.entity == .household && g.incomes.any (fun income => income.kind == .interest && income.amount > 0) then
    ["Household interest on income records: not modelled (Income Tax Act s. 34 and Twenty-First Schedule; source and withholding eligibility not determined)"]
  else []

private def withInterestScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ interestNotes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withInterestScope model.base, years := model.years.map withInterestScope }

end ZwGlobal.InterestScope

import SzGlobal.Y2026.Model

namespace SzGlobal.TrainingCoverage
open TaxKernel TaxKernel.Global

def yearModel (year : GlobalModel) : GlobalModel :=
  { year with
    absent := year.absent.filter (·.oecd != .payroll)
    unsupported := fun args entity => year.unsupported args entity ++
      (if entity.company.payroll > 0 || entity.household.adults.any (fun adult => adult.wages > 0) then
        ["3000 Industry training levy not modelled; no applicable industry order under Industrial and Vocational Training Act 16 of 1982 s. 13 verified (incomplete)"]
       else []) }

def dated (model : DatedModel) : DatedModel :=
  { model with base := yearModel model.base, years := model.years.map yearModel }

end SzGlobal.TrainingCoverage

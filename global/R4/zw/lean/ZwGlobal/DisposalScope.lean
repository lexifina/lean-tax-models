import TaxKernel.Global2.MultiYear

namespace ZwGlobal.DisposalScope
open TaxKernel.Global

private def disposalNotes (g : CanonGlobal) : List String :=
  g.disposals.zipIdx.filterMap fun (disposal, index) =>
    if disposal.kind.isRealEstate then
      some s!"Capital gains tax, disposal {index + 1}: immovable-property disposal not modelled"
    else none

private def withDisposalScope (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ disposalNotes g }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withDisposalScope model.base, years := model.years.map withDisposalScope }

end ZwGlobal.DisposalScope

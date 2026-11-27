import TaxKernel.Global2.MultiYear

/-! Report pension income that the generic input cannot classify by scheme and accrual period. -/
namespace SgGlobal.PensionDisclosure
open TaxKernel TaxKernel.Global

def extra (g : CanonGlobal) : List String :=
  if g.household.adults.any (fun a => a.pension != 0) then
    ["Pension income: taxability depends on scheme and accrual period; amount not computed"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ extra g }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end SgGlobal.PensionDisclosure

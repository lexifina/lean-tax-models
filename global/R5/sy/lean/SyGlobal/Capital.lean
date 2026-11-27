import TaxKernel.Global

namespace SyGlobal
open TaxKernel.Global

def capitalUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
    (if g.household.interest != 0 || g.household.dividends != 0 then
      ["SY household interest and dividends: tax on movable capital income is not computed"] else []) ++
    (if g.household.rentalIncome != 0 then ["SY household rental income: tax on this input is not computed"] else []) ++
    (if g.household.capitalGains != 0 then ["SY household capital gains: tax on this input is not computed"] else [])

end SyGlobal

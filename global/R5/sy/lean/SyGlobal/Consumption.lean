import TaxKernel.Global

namespace SyGlobal
open TaxKernel TaxKernel.Global

def consumptionUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .household && g.consumption.any (fun spend => spend.good == .insurance && spend.amount > 0) then
    ["SY household insurance: stamp duty on the policy is not computed"]
  else []

end SyGlobal

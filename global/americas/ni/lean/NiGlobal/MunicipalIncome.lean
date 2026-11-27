import NiGlobal.X3Company4

namespace NiGlobal.MunicipalIncome
open TaxKernel.Global

private def municipal (family : Family) : Family :=
  { family with run := fun args facts prior =>
      (family.run args facts prior).map fun item =>
        if item.oecd == .salesTax then { item with level := .local } else item }

def family25 : Family := municipal X3Company4.family25
def family26 : Family := municipal X3Company4.family26

def scope (facts : CanonGlobal) : List String :=
  if facts.entity == .company && facts.company.turnover > 0 then
    ["Municipal IMI: total turnover is an estimate of taxable local receipts. Export and financial-service receipts are not separated; the municipal registration tax is not computed (Ley 822 art. 296(6)-(7))."]
  else []

end NiGlobal.MunicipalIncome

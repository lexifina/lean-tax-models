import TaxKernel.Canon

namespace MwTax.FarmIncome
open TaxKernel

def notes (canon : Canon) : List String :=
  (arrField canon.raw "adults").toList.zipIdx.filterMap fun (adult, index) =>
    if intField adult "farmIncome" != 0 || intField adult "agriculturalIncome" != 0 then
      some s!"Farm income: the separate agricultural amount for adult {index + 1} is not added to household income or used to calculate personal tax. Gross produce payments and any tax withheld cannot be determined from it."
    else none

end MwTax.FarmIncome

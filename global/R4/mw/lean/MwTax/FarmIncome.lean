import TaxKernel.Canon
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MwTax.FarmIncome
open TaxKernel

def notes (canon : HouseholdLine) : List String :=
  (TaxKernel.K.«adults».arr canon.raw).toList.zipIdx.filterMap fun (adult, index) =>
    if TaxKernel.K.«farmIncome».int adult != 0 || TaxKernel.K.«agriculturalIncome».int adult != 0 then
      some s!"Farm income: the separate agricultural amount for adult {index + 1} is not added to household income or used to calculate personal tax. Gross produce payments and any tax withheld cannot be determined from it."
    else none

end MwTax.FarmIncome

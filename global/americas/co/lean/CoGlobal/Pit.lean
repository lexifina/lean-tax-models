import CoTax.Legacy
import CoGlobal.EmployeeContributions
import TaxKernel.Global
import AmerCommon

namespace CoGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry CoTax.country

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := (CoGlobal.EmployeeContributions.out args c).incomeTax

end CoGlobal

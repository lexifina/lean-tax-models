import UyTax.Legacy
import TaxKernel.Global
import AmerCommon

namespace UyGlobal
open TaxKernel TaxKernel.Global Lean

/-- Annual IRPF under T.O. 2023 Titulo 7 arts. 46-48; the legacy endpoint
continues to expose the monthly advance basis of Decreto 148/007 art. 60. -/
def base : GlobalModel := GlobalModel.ofCountry UyTax.annualCountry

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end UyGlobal

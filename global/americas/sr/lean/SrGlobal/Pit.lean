import SrTax.Legacy
import TaxKernel.Global
import AmerCommon

namespace SrGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry SrTax.country

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

/-- 2025 fix (builder B15, 2026-11-23, FINDINGS SR 2025-FIX-B15; errata reviewer R16 SR pit): the wage-tax decrees of 2025
the 1.x model has no input for, listed for households with wages. -/
def decreeNotes25 (g : CanonGlobal) : List String :=
  if g.household.adults.any (·.wages > 0) then ["wage-tax decrees of 2025 not modelled (no input): S.B. 2025 no. 129 (exempt holiday allowance and bonus SRD 19,500 from 1.1.2025; overtime tariff 5/15/25 % from 1.7.2025), S.B. 2025 no. 130 (IB 1922 art. 18 mortgage-interest ceiling SRD 871,500 from 1.1.2025)"] else []

end SrGlobal

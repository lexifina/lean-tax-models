import KzTax.Legacy
import TaxKernel.Global
import KzGlobal.Interest

namespace KzGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
-- Social Code207(1),248(3)(1), OSMS26(1)(7),28(7)(1): global household retirement rules.
-- Legacy salary contract retains its explicitly unsupported retirement profile.
def retirementCountry : Country :=
  { KzTax.country with
    compute := fun c => Interest.add c (KzTax.out c true)
    computeWith := fun _ c => Interest.add c (KzTax.out c true) }
def base : GlobalModel := GlobalModel.ofCountry retirementCountry

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end KzGlobal

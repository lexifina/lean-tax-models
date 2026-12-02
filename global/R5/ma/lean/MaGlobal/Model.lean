import MaTax.Legacy
import TaxKernel.Global
import MaGlobal.Consumption
import MaGlobal.Corporate
import MaGlobal.Capital
import MaGlobal.Social
import MaGlobal.Transfers
import MaGlobal.Wealth
import MaGlobal.Vehicles
import MaGlobal.Other

/-! # Morocco: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace MaGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ capitalUnsupported g ++ socialUnsupported g ++ transfersUnsupported g ++ wealthUnsupported g ++ homeTaxUnsupported g ++ vehiclesUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry MaTax.country) with
    route := routeNetDeposit,
    families := [consumption, corporate, capital, social, transfers, wealth, homeTax, vehicles], unsupported := unsupported, absent := otherAbsent,
    notes := ["Morocco 2025, kernel 2.0 (global/R5/ma); statutes cited per charge"] }

/-- Every 1.x output with no routed net-regime deposit interest is unchanged. -/
theorem model_pit (args : List String) (c : Canon) (h : netDepositTaxable (CanonGlobal.ofCanon c) = 0) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MaTax.country.computeWith args c).toJson := by
  simp [GlobalModel.computeGlobal, model, GlobalModel.ofCountry, routeNetDeposit, h]; rfl

end MaGlobal

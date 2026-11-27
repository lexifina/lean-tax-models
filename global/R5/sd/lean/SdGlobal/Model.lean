import SdTax.Legacy
import TaxKernel.Global
import SdGlobal.Consumption
import SdGlobal.Corporate
import SdGlobal.Capital
import SdGlobal.Social
import SdGlobal.Payroll
import SdGlobal.Other

/-! # Sudan: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace SdGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ capitalUnsupported g ++ socialUnsupported g ++ payrollUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry SdTax.country) with
    families := [consumption, corporate, capital, social], unsupported := unsupported, absent := otherAbsent,
    notes := ["Sudan 2025, kernel 2.0 (global/R5/sd); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (SdTax.country.computeWith args c).toJson :=
  conservative_pit model SdTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end SdGlobal

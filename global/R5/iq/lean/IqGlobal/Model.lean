import IqTax.Legacy
import TaxKernel.Global
import IqGlobal.Consumption
import IqGlobal.Corporate
import IqGlobal.Social
import IqGlobal.Payroll
import IqGlobal.Property
import IqGlobal.Transfers
import IqGlobal.Other
import IqGlobal.F3Stack0

/-! # Iraq: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace IqGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g ++ propertyUnsupported g ++ transfersUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry IqTax.country) with
    families := [consumption, corporate, social, property, transfers] ++ [IqGlobal.F3Stack0.family25 (GlobalModel.ofCountry IqTax.country)], unsupported := fun a g => unsupported a g ++ IqGlobal.F3Stack0.notes25 (GlobalModel.ofCountry IqTax.country) a g, absent := otherAbsent,
    notes := ["Iraq 2025, kernel 2.0 (global/R5/iq); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (IqTax.country.computeWith args c).toJson :=
  conservative_pit model IqTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end IqGlobal

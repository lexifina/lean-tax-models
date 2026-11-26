import JoTax.Legacy
import TaxKernel.Global
import JoGlobal.Consumption
import JoGlobal.Corporate
import JoGlobal.Social
import JoGlobal.Payroll
import JoGlobal.Property
import JoGlobal.Transfers
import JoGlobal.Customs
import JoGlobal.Other
import JoGlobal.F2Property4

/-! # Jordan: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace JoGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g ++ propertyUnsupported g ++ transfersUnsupported g ++ customsUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry JoTax.country) with
    families := [consumption, corporate, social, payroll, transfers, customs] ++ [JoGlobal.F2Property4.family25], unsupported := fun a g => unsupported a g ++ JoGlobal.F2Property4.notes25 g, absent := otherAbsent,
    notes := ["Jordan 2025, kernel 2.0 (global/R5/jo); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (JoTax.country.computeWith args c).toJson :=
  conservative_pit model JoTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end JoGlobal

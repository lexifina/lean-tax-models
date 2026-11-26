import YeTax.Legacy
import TaxKernel.Global
import YeGlobal.Consumption
import YeGlobal.Corporate
import YeGlobal.Social
import YeGlobal.Payroll
import YeGlobal.Other
import YeGlobal.F3Property4
import YeGlobal.F3Property5
import YeGlobal.F3Company1
import YeGlobal.F3Company7
import YeGlobal.G2Vat6

/-! # Yemen: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace YeGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry YeTax.country) with
    families := [] ++ [YeGlobal.F3Property4.family25] ++ [YeGlobal.F3Property5.family25] ++ [YeGlobal.F3Company1.family25] ++ [YeGlobal.F3Company7.family25] ++ [YeGlobal.G2Vat6.family25], unsupported := fun a g => unsupported a g ++ YeGlobal.F3Property4.notes25 g ++ YeGlobal.F3Property5.notes25 g ++ YeGlobal.F3Company1.notes25 g ++ YeGlobal.F3Company7.notes25 g ++ YeGlobal.G2Vat6.notes25 g, absent := otherAbsent,
    notes := ["Yemen 2025, kernel 2.0 (global/R5/ye); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (YeTax.country.computeWith args c).toJson :=
  conservative_pit model YeTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end YeGlobal

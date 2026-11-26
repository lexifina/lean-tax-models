import KiGlobal.Pit
import KiGlobal.Corporate
import KiGlobal.Social
import KiGlobal.Consumption
import KiGlobal.Other
import KiGlobal.F3Company2
import KiGlobal.F3Company3

/-! # Kiribati: kernel-2.0 model (generated from the family files present:
Corporate, Social, Consumption, Other) -/

namespace KiGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Consumption.families ++ Other.families ++ [KiGlobal.F3Company2.family25] ++ [KiGlobal.F3Company3.family25],
    absent := Corporate.absent ++ Social.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Social.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ KiGlobal.F3Company2.notes25 g ++ KiGlobal.F3Company3.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (KiTax.country.computeWith args c).toJson :=
  conservative_pit model KiTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end KiGlobal

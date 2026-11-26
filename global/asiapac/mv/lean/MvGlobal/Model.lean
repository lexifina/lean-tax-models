import MvGlobal.Pit
import MvGlobal.Corporate
import MvGlobal.Social
import MvGlobal.Consumption
import MvGlobal.Other
import MvGlobal.Z2Excise1

/-! # Maldives: kernel-2.0 model (generated from the family files present:
Corporate, Social, Consumption, Other) -/

namespace MvGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Consumption.families ++ Other.families ++ [MvGlobal.Z2Excise1.family25],
    absent := Corporate.absent ++ Social.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Social.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ MvGlobal.Z2Excise1.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MvTax.country.computeWith args c).toJson :=
  conservative_pit model MvTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MvGlobal

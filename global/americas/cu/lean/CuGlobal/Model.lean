import CuGlobal.Pit
import CuGlobal.Consumption
import CuGlobal.Corporate
import CuGlobal.Capital
import CuGlobal.Social
import CuGlobal.Transfers

/-! # Cuba: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Transfers) -/

namespace CuGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Transfers.families,
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Transfers.unsupported args g }

/-- Every output of the 1.x model with the 2025 note fix (`country25`, CuGlobal/Pit.lean) unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (country25.computeWith args c).toJson :=
  conservative_pit model country25 (fun _ _ => rfl) (fun _ => rfl) args c

end CuGlobal

import BsGlobal.Pit
import BsGlobal.Consumption
import BsGlobal.Corporate
import BsGlobal.Capital
import BsGlobal.Social
import BsGlobal.Property
import BsGlobal.Transfers
import BsGlobal.G3Wages6

/-! # Bahamas: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace BsGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [BsGlobal.G3Wages6.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ BsGlobal.G3Wages6.notes25 g }

/-- Every output of the 1.x model with the 2025 ceiling (`country25`, BsGlobal/Pit.lean, BS 2025-FIX-1) unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (country25.computeWith args c).toJson :=
  conservative_pit model country25 (fun _ _ => rfl) (fun _ => rfl) args c

end BsGlobal

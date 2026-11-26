import EcGlobal.Pit
import EcGlobal.Consumption
import EcGlobal.Corporate
import EcGlobal.Capital
import EcGlobal.Social
import EcGlobal.Property
import EcGlobal.Transfers
import EcGlobal.F2Gifts15
import EcGlobal.F3Wages7
import EcGlobal.X4Vehicles13
import EcGlobal.K3UsedVehicles13

/-! # Ecuador: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace EcGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [EcGlobal.F2Gifts15.family25] ++ [EcGlobal.F3Wages7.family25] ++ [EcGlobal.X4Vehicles13.family25] ++ [EcGlobal.K3UsedVehicles13.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ EcGlobal.F2Gifts15.notes25 g ++ EcGlobal.F3Wages7.notes25 g ++ EcGlobal.X4Vehicles13.notes25 g ++ EcGlobal.K3UsedVehicles13.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (EcTax.country.computeWith args c).toJson :=
  conservative_pit model EcTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end EcGlobal

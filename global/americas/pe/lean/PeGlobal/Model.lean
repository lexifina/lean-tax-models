import PeGlobal.Pit
import PeGlobal.Consumption
import PeGlobal.Corporate
import PeGlobal.Capital
import PeGlobal.Social
import PeGlobal.Property
import PeGlobal.Transfers
import PeGlobal.Flows
import PeGlobal.K3Records11

/-! # Peru: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace PeGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [Flows.family] ++ [PeGlobal.K3Records11.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ Flows.notes g ++ PeGlobal.K3Records11.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (PeTax.country.computeWith args c).toJson :=
  conservative_pit model PeTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end PeGlobal

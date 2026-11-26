import GdGlobal.Pit
import GdGlobal.Consumption
import GdGlobal.Corporate
import GdGlobal.Capital
import GdGlobal.Social
import GdGlobal.Property
import GdGlobal.Transfers
import GdGlobal.F2Property16

/-! # Grenada: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace GdGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [GdGlobal.F2Property16.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ GdGlobal.F2Property16.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GdTax.country.computeWith args c).toJson :=
  conservative_pit model GdTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GdGlobal

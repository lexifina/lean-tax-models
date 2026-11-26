import GtGlobal.Pit
import GtGlobal.Consumption
import GtGlobal.Corporate
import GtGlobal.Capital
import GtGlobal.Social
import GtGlobal.Property
import GtGlobal.Transfers
import GtGlobal.RealProperty
import GtGlobal.G2Company15

/-! # Guatemala: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace GtGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [RealProperty.family] ++ [GtGlobal.G2Company15.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ RealProperty.notes g ++ GtGlobal.G2Company15.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GtTax.country.computeWith args c).toJson :=
  conservative_pit model GtTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GtGlobal

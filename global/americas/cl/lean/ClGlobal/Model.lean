import ClGlobal.Pit
import ClGlobal.Consumption
import ClGlobal.Corporate
import ClGlobal.Capital
import ClGlobal.Social
import ClGlobal.Property
import ClGlobal.Transfers
import ClGlobal.K3Records14
import ClGlobal.G3Property10
import ClGlobal.Cover

/-! # Chile: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace ClGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [ClGlobal.K3Records14.family25] ++ [ClGlobal.G3Property10.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ ClGlobal.K3Records14.notes25 g ++ ClGlobal.G3Property10.notes25 g }

/-- The released 2025 model with the optional inputs of `ClGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel :=
  Cover.wrapModel pitOf
    { model0 with
      families := model0.families ++ [Social.independentHealth25],
      unsupported := fun args g => model0.unsupported args g ++ Social.independentHealthNotes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ClTax.country.computeWith args c).toJson :=
  conservative_pit model ClTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ClGlobal

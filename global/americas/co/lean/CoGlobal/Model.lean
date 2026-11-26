import CoGlobal.Pit
import CoGlobal.Consumption
import CoGlobal.Corporate
import CoGlobal.Capital
import CoGlobal.Social
import CoGlobal.Property
import CoGlobal.Transfers
import CoGlobal.Flows
import CoGlobal.F1Gifts18

/-! # Colombia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace CoGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [Flows.family] ++ [CoGlobal.F1Gifts18.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ Flows.notes g ++ CoGlobal.F1Gifts18.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (CoTax.country.computeWith args c).toJson :=
  conservative_pit model CoTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end CoGlobal

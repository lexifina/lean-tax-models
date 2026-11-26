import BbGlobal.Pit
import BbGlobal.Consumption
import BbGlobal.Corporate
import BbGlobal.Capital
import BbGlobal.Social
import BbGlobal.Property
import BbGlobal.Transfers
import BbGlobal.Y2Property16
import BbGlobal.Y2Wages5
import BbGlobal.Z3Property7

/-! # Barbados: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace BbGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [BbGlobal.Y2Property16.family25] ++ [BbGlobal.Y2Wages5.family25] ++ [BbGlobal.Z3Property7.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ BbGlobal.Y2Property16.notes25 g ++ BbGlobal.Y2Wages5.notes25 g ++ BbGlobal.Z3Property7.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (BbTax.country.computeWith args c).toJson :=
  conservative_pit model BbTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end BbGlobal

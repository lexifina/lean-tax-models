import JmGlobal.Pit
import JmGlobal.Consumption
import JmGlobal.Corporate
import JmGlobal.Capital
import JmGlobal.Social
import JmGlobal.Property
import JmGlobal.Transfers
import JmGlobal.F1Excise2
import JmGlobal.F2Property17
import JmGlobal.G2Company6
import JmGlobal.G2Wages7

/-! # Jamaica: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace JmGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [JmGlobal.F1Excise2.family25] ++ [JmGlobal.F2Property17.family25] ++ [JmGlobal.G2Company6.family25] ++ [JmGlobal.G2Wages7.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ JmGlobal.F1Excise2.notes25 g ++ JmGlobal.F2Property17.notes25 g ++ JmGlobal.G2Company6.notes25 g ++ JmGlobal.G2Wages7.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (JmTax.country.computeWith args c).toJson :=
  conservative_pit model JmTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end JmGlobal

import RuGlobal.Pit
import RuGlobal.Consumption
import RuGlobal.Corporate
import RuGlobal.Capital
import RuGlobal.Social
import RuGlobal.Property
import RuGlobal.Wealth
import RuGlobal.Other
import RuGlobal.F2Property9
import RuGlobal.G3Gains0
import RuGlobal.Cover

/-! # Russia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace RuGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [RuGlobal.F2Property9.family25] ++ [RuGlobal.G3Gains0.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent,
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ RuGlobal.F2Property9.notes25 g ++ RuGlobal.G3Gains0.notes25 g }

/-- The released 2025 model with the optional inputs of `RuGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = (RuTax.country.computeWith args c).toJson :=
  conservative_pit model0 RuTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end RuGlobal

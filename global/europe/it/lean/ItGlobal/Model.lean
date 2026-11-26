import ItGlobal.Pit
import ItGlobal.Consumption
import ItGlobal.Corporate
import ItGlobal.Capital
import ItGlobal.Social
import ItGlobal.Property
import ItGlobal.Wealth
import ItGlobal.Other
import ItGlobal.F2Gains0
import ItGlobal.Cover

/-! # Italy: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace ItGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [ItGlobal.F2Gains0.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent,
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ ItGlobal.F2Gains0.notes25 g }

/-- The released 2025 model with the optional inputs of `ItGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged: the PIT is the 1.x exe's own line function on the household's input line. -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = pitLine args c.raw := rfl

end ItGlobal

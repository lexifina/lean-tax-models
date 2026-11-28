import CzGlobal.Pit
import CzGlobal.Consumption
import CzGlobal.Corporate
import CzGlobal.Capital
import CzGlobal.Social
import CzGlobal.SelfSocial
import CzGlobal.SelfHealth
import CzGlobal.Property
import CzGlobal.Wealth
import CzGlobal.Other
import CzGlobal.Cover

/-! # Czechia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace CzGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ SelfSocial.families ++ SelfHealth.families ++ Property.families ++ Wealth.families ++ Other.families,
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent,
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ SelfSocial.unsupported g ++ SelfHealth.unsupported g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g }

/-- The released 2025 model with the optional inputs of `CzGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged: the PIT is the 1.x exe's own line function on the household's input line. -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = pitLine args c.raw := rfl

end CzGlobal

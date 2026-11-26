import TvGlobal.Pit
import TvGlobal.Corporate
import TvGlobal.Social
import TvGlobal.Consumption
import TvGlobal.Other
import TvGlobal.G2Company2
import TvGlobal.G2Company3

/-! # Tuvalu: kernel-2.0 model (generated from the family files present:
Corporate, Social, Consumption, Other) -/

namespace TvGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Consumption.families ++ Other.families ++ [TvGlobal.G2Company2.family25] ++ [TvGlobal.G2Company3.family25],
    absent := Corporate.absent ++ Social.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Social.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ TvGlobal.G2Company2.notes25 g ++ TvGlobal.G2Company3.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (TvTax.country.computeWith args c).toJson :=
  conservative_pit model TvTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end TvGlobal

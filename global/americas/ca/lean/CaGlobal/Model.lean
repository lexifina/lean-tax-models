import CaGlobal.Pit
import CaGlobal.Consumption
import CaGlobal.Corporate
import CaGlobal.Capital
import CaGlobal.MinimumTax
import CaGlobal.Social
import CaGlobal.Transfers
import CaGlobal.G2Vat12
import CaGlobal.Y2Estate22
import CaGlobal.Cover

/-! # Canada: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Transfers) -/

namespace CaGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Transfers.families ++ [CaGlobal.MinimumTax.family base.pit] ++ [CaGlobal.G2Vat12.family25] ++ [CaGlobal.Y2Estate22.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Transfers.unsupported args g ++ CaGlobal.G2Vat12.notes25 g ++ CaGlobal.Y2Estate22.notes25 g ++ CaGlobal.MinimumTax.unsupported g }

/-- The released 2025 model with the optional inputs of `CaGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = (CaTax.country.computeWith args c).toJson :=
  conservative_pit model0 CaTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end CaGlobal

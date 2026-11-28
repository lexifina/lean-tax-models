import BoGlobal.Pit
import BoGlobal.Consumption
import BoGlobal.Corporate
import BoGlobal.Capital
import BoGlobal.ProfessionalIT
import BoGlobal.Social
import BoGlobal.Property
import BoGlobal.Transfers
import BoGlobal.Tgb
import BoGlobal.F2Property8
import BoGlobal.K3Records11
import BoGlobal.K4Attr13

/-! # Bolivia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace BoGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ [ProfessionalIT.family] ++ Social.families ++ Property.families ++ Transfers.families ++ [Tgb.family] ++ [BoGlobal.F2Property8.family25] ++ [BoGlobal.K3Records11.family25] ++ [BoGlobal.K4Attr13.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ ProfessionalIT.notes g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ Tgb.notes g ++ BoGlobal.F2Property8.notes25 g ++ BoGlobal.K3Records11.notes25 g ++ BoGlobal.K4Attr13.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (country25.computeWith args c).toJson :=
  conservative_pit model country25 (fun _ _ => rfl) (fun _ => rfl) args c

end BoGlobal

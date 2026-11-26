import TtGlobal.Pit
import TtGlobal.Consumption
import TtGlobal.Corporate
import TtGlobal.Capital
import TtGlobal.Social
import TtGlobal.Property
import TtGlobal.Transfers
import TtGlobal.F2Property8
import TtGlobal.F2Excise2
import TtGlobal.K3Records11
import TtGlobal.Y2Vat11
import TtGlobal.K4Attr13

/-! # Trinidad and Tobago: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace TtGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [TtGlobal.F2Property8.family25] ++ [TtGlobal.F2Excise2.family25] ++ [TtGlobal.K3Records11.family25] ++ [TtGlobal.Y2Vat11.family25] ++ [TtGlobal.K4Attr13.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent,
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ TtGlobal.F2Property8.notes25 g ++ TtGlobal.F2Excise2.notes25 g ++ TtGlobal.K3Records11.notes25 g ++ TtGlobal.Y2Vat11.notes25 g ++ TtGlobal.K4Attr13.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (TtTax.country.computeWith args c).toJson :=
  conservative_pit model TtTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end TtGlobal

import HnGlobal.Pit
import HnGlobal.Consumption
import HnGlobal.Corporate
import HnGlobal.Capital
import HnGlobal.Social
import HnGlobal.Property
import HnGlobal.Transfers
import HnGlobal.RealProperty
import HnGlobal.F2Excise3

/-! # Honduras: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace HnGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [RealProperty.family] ++ [HnGlobal.F2Excise3.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .estate, why := "4300: no inheritance, estate or gift tax: Deloitte Honduras Highlights 2025 (updated January 2025): \"There is no inheritance tax or estate tax\"; its complete list of other taxes names no gift tax" }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ RealProperty.notes g ++ HnGlobal.F2Excise3.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (HnTax.country.computeWith args c).toJson :=
  conservative_pit model HnTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end HnGlobal

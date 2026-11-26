import SvGlobal.Pit
import SvGlobal.Consumption
import SvGlobal.Corporate
import SvGlobal.Capital
import SvGlobal.Social
import SvGlobal.Property
import SvGlobal.Transfers
import SvGlobal.RealProperty
import SvGlobal.X4Wages20

/-! # El Salvador: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace SvGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [RealProperty.family] ++ [SvGlobal.X4Wages20.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent tax on immovable property: Deloitte El Salvador Highlights 2025: 'There is no real property tax.'; municipal charges (tasas) are fees for services" }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ RealProperty.notes g ++ SvGlobal.X4Wages20.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (SvTax.country.computeWith args c).toJson :=
  conservative_pit model SvTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end SvGlobal

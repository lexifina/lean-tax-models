import SbGlobal.Pit
import SbGlobal.Corporate
import SbGlobal.Social
import SbGlobal.Property
import SbGlobal.Consumption
import SbGlobal.Other
import SbGlobal.Y3Income5
import SbGlobal.K4Attr1

/-! # Solomon Islands: kernel-2.0 model (generated from the family files present:
Corporate, Social, Property, Consumption, Other) -/

namespace SbGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Property.families ++ Consumption.families ++ Other.families ++ [SbGlobal.Y3Income5.family25] ++ [SbGlobal.K4Attr1.family25],
    absent := Corporate.absent ++ Social.absent ++ Property.absent ++ Consumption.absent ++ Other.absent ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: RW2: no national recurrent property tax: the national tax statutes are the Income Tax, Goods Tax, Sales Tax, Stamp Duties, Customs and Excise Acts, with no property or land-value tax Act in the IRD legislation list or in the 2025-26 Acts lists (R9 screen). Honiara City Council levies a rates charge under its own Act; its rates were not found and are not modelled. Same in 2025 and 2026." }],
    notes := Corporate.notes ++ Social.notes ++ Property.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ SbGlobal.Y3Income5.notes25 g ++ SbGlobal.K4Attr1.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (SbTax.country.computeWith args c).toJson :=
  conservative_pit model SbTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end SbGlobal

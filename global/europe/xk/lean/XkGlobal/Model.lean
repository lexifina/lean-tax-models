import XkGlobal.Pit
import XkGlobal.Consumption
import XkGlobal.Corporate
import XkGlobal.Capital
import XkGlobal.Social
import XkGlobal.Property
import XkGlobal.Wealth
import XkGlobal.Other
import XkGlobal.F2Vehicles6
import XkGlobal.F3Stack0

/-! # Kosovo: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace XkGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [XkGlobal.F2Vehicles6.family25] ++ [XkGlobal.F3Stack0.family25 (base)],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .transactions, why := "4400: no real-estate transfer tax and no stamp tax: PwC Kosovo, corporate other taxes (7.8.2026; 2025 captures on disk): 'There are no stamp taxes in Kosovo'; transfers bear notary fees and a municipal transaction fee of EUR 150 per unit (100 m2 of building, 1 ha of land), a fee not set by value; no 2025 law amends the property tax law 06/L-005" }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ XkGlobal.F2Vehicles6.notes25 g ++ XkGlobal.F3Stack0.notes25 (base) args g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (XkTax.country.computeWith args c).toJson :=
  conservative_pit model XkTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end XkGlobal

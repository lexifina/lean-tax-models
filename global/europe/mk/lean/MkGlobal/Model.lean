import MkGlobal.Pit
import MkGlobal.Consumption
import MkGlobal.Corporate
import MkGlobal.Capital
import MkGlobal.Social
import MkGlobal.Property
import MkGlobal.Wealth
import MkGlobal.Other
import MkGlobal.F2Gains0

/-! # North Macedonia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace MkGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [MkGlobal.F2Gains0.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Zakon za danocite na imot cl. 1 (the property taxes are the property tax, the inheritance and gift tax and the real-estate transfer tax) and the north-macedonia-law act list at HEAD 16.11.2026, which holds no act creating a net wealth tax; PwC North Macedonia 2025 and 2026 list no such tax." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ MkGlobal.F2Gains0.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MkTax.country.computeWith args c).toJson :=
  conservative_pit model MkTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MkGlobal

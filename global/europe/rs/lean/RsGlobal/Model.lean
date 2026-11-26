import RsGlobal.Pit
import RsGlobal.Consumption
import RsGlobal.Corporate
import RsGlobal.Capital
import RsGlobal.Social
import RsGlobal.Property
import RsGlobal.Wealth
import RsGlobal.Other
import RsGlobal.F1Gains0

/-! # Serbia: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace RsGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [RsGlobal.F1Gains0.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Serbia Highlights 2025 and 2026 (both updated January), Other taxes, same wording; consistent with R19 (Zakon o porezima na imovinu, Paragraf text to 94/2024: property, inheritance/gift and transfer taxes only)." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ RsGlobal.F1Gains0.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (RsTax.country.computeWith args c).toJson :=
  conservative_pit model RsTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end RsGlobal

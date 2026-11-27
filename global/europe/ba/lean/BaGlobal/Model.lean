import BaGlobal.Pit
import BaGlobal.Consumption
import BaGlobal.Corporate
import BaGlobal.Capital
import BaGlobal.Social
import BaGlobal.Property
import BaGlobal.Wealth
import BaGlobal.Other
import BaGlobal.F1Excise2
import TaxKernel.Global2

/-! # Bosnia and Herzegovina: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace BaGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  ({ base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [BaGlobal.F1Excise2.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Bosnia and Herzegovina Highlights 2026 (updated January 2026, so stating the law at the start of 2026, after all 2025 acts), Other taxes; R15 screened the state, FBiH and RS act lists for 2025-26 (no wealth tax act at any level), so 2025 had none either." }],
    notes := base.notes ++ Consumption.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ BaGlobal.F1Excise2.notes25 g } : GlobalModel).withStack [Capital.shareDisposal] "1100 Share disposal income (property rights; FBiH PIT)"

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (BaTax.country.computeWith args c).toJson :=
  conservative_pit model BaTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end BaGlobal

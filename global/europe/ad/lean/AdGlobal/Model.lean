import AdGlobal.Pit
import AdGlobal.Consumption
import AdGlobal.Corporate
import AdGlobal.Capital
import AdGlobal.Social
import AdGlobal.Property
import AdGlobal.Wealth
import AdGlobal.Other

/-! # Andorra: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace AdGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families,
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .estate, why := "4300: no inheritance or gift tax: Deloitte Andorra Highlights 2025 (updated April 2025), other taxes; andorra-law laws.csv: no Llei of 2025 creates one (the ITP reaches only lucrative inter vivos transfers of real estate, heading 4400) (R19)" }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Andorra Highlights 2025 (updated April 2025) and 2026 (updated February 2026), Other taxes, identical wording in both; consistent with R19 andorra-law laws.csv screen (no Llei of 2025 or 2026 creates such a tax)." }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: Not levied as a separate residual tax in 2025 and 2026: the Deloitte Andorra Highlights 2025 (April 2025) and 2026 (February 2026) list of other taxes names only social contributions (employer 14.5 %), the local real property tax (4100) and the real-estate transfer tax (4400), with no capital, stamp, wealth or inheritance tax; no Llei of 2025-26 creates a tax (laws.csv screen of every Llei 2025: 1-30 and 2026: 1-22). The registry row names no statute." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (AdTax.country.computeWith args c).toJson :=
  conservative_pit model AdTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end AdGlobal

import McGlobal.Pit
import McGlobal.Consumption
import McGlobal.Corporate
import McGlobal.Capital
import McGlobal.Social
import McGlobal.Property
import McGlobal.Wealth
import McGlobal.Other
import McGlobal.F2Property7
import McGlobal.F2Gifts10

/-! # Monaco: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace McGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [McGlobal.F2Property7.family25] ++ [McGlobal.F2Gifts10.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .pit, why := "1100: not levied in 2025 and 2026: Monaco levies no personal income tax, so neither gains nor other income of individuals bear an 1100 tax (the 1.x model books income tax 0): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording: residents other than French nationals (taxed by France under the 1963 convention) pay no income tax, and the only direct tax is the business profit tax, so gains of individuals are not taxed in Monaco." }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ McGlobal.F2Property7.notes25 g ++ McGlobal.F2Gifts10.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (McTax.country.computeWith args c).toJson :=
  conservative_pit model McTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end McGlobal

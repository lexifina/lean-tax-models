import LiGlobal.Pit
import LiGlobal.Consumption
import LiGlobal.Corporate
import LiGlobal.Capital
import LiGlobal.Social
import LiGlobal.Property
import LiGlobal.Wealth
import LiGlobal.Other
import LiGlobal.F2Gains0
import LiGlobal.F2Excise2
import LiGlobal.X1Vehicles5
import LiGlobal.K3Records7

/-! # Liechtenstein: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace LiGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [LiGlobal.F2Gains0.family25] ++ [LiGlobal.F2Excise2.family25] ++ [LiGlobal.X1Vehicles5.family25] ++ [LiGlobal.K3Records7.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax: Steuergesetz (SteG) Art. 1 (version of 1.1.2025, v34) levies none; real estate is in the wealth-tax base at the 4 % notional return; PwC 9.6.2026 'No property taxes are applicable in Liechtenstein'" }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ LiGlobal.F2Gains0.notes25 g ++ LiGlobal.F2Excise2.notes25 g ++ LiGlobal.X1Vehicles5.notes25 g ++ LiGlobal.K3Records7.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (LiTax.country.computeWith args c).toJson :=
  conservative_pit model LiTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end LiGlobal

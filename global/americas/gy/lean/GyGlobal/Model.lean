import GyGlobal.Pit
import GyGlobal.Consumption
import GyGlobal.Corporate
import GyGlobal.Capital
import GyGlobal.Social
import GyGlobal.Property
import GyGlobal.Transfers
import GyGlobal.K3Wealth14

/-! # Guyana: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace GyGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [GyGlobal.K3Wealth14.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: not levied in 2025 and 2026: PwC WWTS Guyana individual other taxes, reviewed 15.7.2025 (copy of 7.11.2025) and 2.6.2026, both state that Guyana does not impose inheritance, estate or gift taxes." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ GyGlobal.K3Wealth14.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GyTax.country.computeWith args c).toJson :=
  conservative_pit model GyTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GyGlobal

import VcGlobal.Pit
import VcGlobal.Consumption
import VcGlobal.Corporate
import VcGlobal.Capital
import VcGlobal.Social
import VcGlobal.Property
import VcGlobal.Transfers
import VcGlobal.F2Property16

/-! # Saint Vincent and the Grenadines: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace VcGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [VcGlobal.F2Property16.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: not levied in 2025 and 2026: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026;'s screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: \"There is no inheritance tax or estate tax.\"." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ VcGlobal.F2Property16.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (VcTax.country.computeWith args c).toJson :=
  conservative_pit model VcTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end VcGlobal

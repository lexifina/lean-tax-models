import KnGlobal.Pit
import KnGlobal.Consumption
import KnGlobal.Corporate
import KnGlobal.Capital
import KnGlobal.Social
import KnGlobal.Property
import KnGlobal.Transfers

/-! # Saint Kitts and Nevis: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace KnGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families,
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: not levied in 2025 and 2026: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: \"There is no inheritance tax or estate tax.\"." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (KnTax.country.computeWith args c).toJson :=
  conservative_pit model KnTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end KnGlobal

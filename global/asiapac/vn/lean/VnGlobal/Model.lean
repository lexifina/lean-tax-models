import VnGlobal.Pit
import VnGlobal.Corporate
import VnGlobal.Capital
import VnGlobal.Social
import VnGlobal.Property
import VnGlobal.Transfers
import VnGlobal.Consumption
import VnGlobal.Other
import VnGlobal.CoverageSct

/-! # Viet Nam: kernel-2.0 model (generated from the family files present:
Corporate, Capital, Social, Property, Transfers, Consumption, Other) -/

namespace VnGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ Consumption.families ++ Other.families ++ CoverageSct.families,
    absent := Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ CoverageSct.unsupported args g }

/-- Every output of the 1.x model with the 954 deductions (`Pit.country25`, 2025 fix 2026-11-22) unchanged (kernel
theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (country25.computeWith args c).toJson :=
  conservative_pit model country25 (fun _ _ => rfl) (fun _ => rfl) args c

end VnGlobal

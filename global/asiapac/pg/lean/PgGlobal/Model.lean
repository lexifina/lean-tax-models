import PgGlobal.Pit
import PgGlobal.Corporate
import PgGlobal.Social
import PgGlobal.Consumption
import PgGlobal.Other
import PgGlobal.F1Excise1
import PgGlobal.Y3Income4

/-! # Papua New Guinea: kernel-2.0 model (generated from the family files present:
Corporate, Social, Consumption, Other) -/

namespace PgGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Consumption.families ++ Other.families ++ [PgGlobal.F1Excise1.family25] ++ [PgGlobal.Y3Income4.family25],
    absent := Corporate.absent ++ Social.absent ++ Consumption.absent ++ Other.absent,
    notes := Corporate.notes ++ Social.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g ++ PgGlobal.F1Excise1.notes25 g ++ PgGlobal.Y3Income4.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (PgTax.country.computeWith args c).toJson :=
  conservative_pit model PgTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end PgGlobal

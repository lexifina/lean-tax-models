import MtGlobal.Pit
import MtGlobal.Consumption
import MtGlobal.Corporate
import MtGlobal.Capital
import MtGlobal.Social
import MtGlobal.Property
import MtGlobal.Wealth
import MtGlobal.Other
import MtGlobal.Cover

/-! # Malta: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace MtGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families,
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax: PwC Malta, corporate other taxes (30.9.2026): 'Maltese tax legislation does not contain any wealth taxes or other similar taxes on property, save for the property transfers tax' (heading 4400); no 2025-26 act creates one" }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g }

/-- The released 2025 model with the optional inputs of `MtGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MtTax.country.computeWith args c).toJson :=
  conservative_pit model MtTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MtGlobal

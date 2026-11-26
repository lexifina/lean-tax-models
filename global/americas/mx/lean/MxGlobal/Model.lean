import MxGlobal.Pit
import MxGlobal.Consumption
import MxGlobal.Corporate
import MxGlobal.Capital
import MxGlobal.Social
import MxGlobal.Property
import MxGlobal.Transfers
import MxGlobal.Cover

/-! # Mexico: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace MxGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families,
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MEX, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribuciones de mejoras yield no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g }

/-- The released 2025 model with the optional inputs of `MxGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MxTax.country.computeWith args c).toJson :=
  conservative_pit model MxTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MxGlobal

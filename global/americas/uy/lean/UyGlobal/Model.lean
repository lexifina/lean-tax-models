import UyGlobal.Pit
import UyGlobal.Consumption
import UyGlobal.Corporate
import UyGlobal.Capital
import UyGlobal.Social
import UyGlobal.Property
import UyGlobal.Transfers
import UyGlobal.RealProperty
import UyGlobal.F1Gifts15
import UyGlobal.Cover

/-! # Uruguay: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers) -/

namespace UyGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [RealProperty.family] ++ [UyGlobal.F1Gifts15.family25],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, URY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribucion por mejoras yields no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ RealProperty.notes g ++ UyGlobal.F1Gifts15.notes25 g }

/-- The released 2025 model with the optional inputs of `UyGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- The global PIT line is the annual assessment (Titulo 7 arts. 46-48). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (UyTax.annualCountry.computeWith args c).toJson :=
  conservative_pit model UyTax.annualCountry (fun _ _ => rfl) (fun _ => rfl) args c

end UyGlobal

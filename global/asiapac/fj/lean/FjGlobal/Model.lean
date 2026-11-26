import FjGlobal.Pit
import FjGlobal.Corporate
import FjGlobal.Social
import FjGlobal.Property
import FjGlobal.Consumption
import FjGlobal.Other

/-! # Fiji: kernel-2.0 model (generated from the family files present:
Corporate, Social, Property, Consumption, Other) -/

namespace FjGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Corporate.families ++ Social.families ++ Property.families ++ Consumption.families ++ Other.families,
    absent := Corporate.absent ++ Social.absent ++ Property.absent ++ Consumption.absent ++ Other.absent ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, FJI, general government S13, heading 4100, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. EY Worldwide Personal Tax and Immigration Guide 2026 (Fiji): Fiji does not impose tax on property, net worth, inheritances or gifts. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := Corporate.notes ++ Social.notes ++ Property.notes ++ Consumption.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (FjTax.country.computeWith args c).toJson :=
  conservative_pit model FjTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end FjGlobal

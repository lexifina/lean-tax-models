import PyGlobal.Pit
import PyGlobal.Consumption
import PyGlobal.Corporate
import PyGlobal.Capital
import PyGlobal.Social
import PyGlobal.Property
import PyGlobal.Transfers
import PyGlobal.RealProperty
import PyGlobal.Personal

/-! # Paraguay: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Transfers).
Owner personal-service registration rendered
unrelated content preserved. -/

namespace PyGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := Personal.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Transfers.families ++ [RealProperty.family],
    absent := Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Transfers.absent ++ [{ oecd := .transactions, why := "4400: no stamp tax and no real-estate transfer tax: PwC WWTS Paraguay (pages last reviewed 19.10.2026): 'There are no stamp taxes in Paraguay'; no transfer tax in Ley 125/91 as amended by Ley 6380/19; the sale of real estate bears VAT at 5 % (heading 5111)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, PRY, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The special paving contribution yields no recorded revenue. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Transfers.notes,
    unsupported := fun args g => Personal.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Transfers.unsupported args g ++ RealProperty.notes g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (PyTax.country.computeWith args c).toJson :=
  conservative_pit model PyTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end PyGlobal

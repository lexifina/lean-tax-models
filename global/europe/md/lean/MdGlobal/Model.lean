import MdGlobal.Pit
import MdGlobal.Consumption
import MdGlobal.Corporate
import MdGlobal.Capital
import MdGlobal.Social
import MdGlobal.Property
import MdGlobal.Wealth
import MdGlobal.Other
import MdGlobal.RealProperty
import MdGlobal.F1Excise2
import MdGlobal.F2Vehicles6
import MdGlobal.F3Wages10

/-! # Moldova: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace MdGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [RealProperty.family] ++ [MdGlobal.F1Excise2.family25] ++ [MdGlobal.F2Vehicles6.family25] ++ [MdGlobal.F3Wages10.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .transactions, why := "4400: no real-estate transfer or stamp tax: Codul fiscal (consolidated text of 20.11.2026; amending laws in force 2025-2027 screened article by article) levies none; transfers bear notarial duties and state fees by tariff (PwC corporate other taxes 24.6.2026)" }] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Moldova Highlights 2025 (updated January 2025) and 2026 (updated May 2026), Other taxes, same wording; PwC 2025 and 2026: inheritance received by Moldovan citizens is not taxable and there is no separate gift tax (gifts follow the income tax rules)." }] ++ [{ oecd := .other, why := "6000: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, MDA, general government S13, heading 6000, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ RealProperty.notes g ++ MdGlobal.F1Excise2.notes25 g ++ MdGlobal.F2Vehicles6.notes25 g ++ MdGlobal.F3Wages10.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MdTax.country.computeWith args c).toJson :=
  conservative_pit model MdTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MdGlobal

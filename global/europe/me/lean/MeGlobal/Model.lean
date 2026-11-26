import MeGlobal.Pit
import MeGlobal.Consumption
import MeGlobal.Corporate
import MeGlobal.Capital
import MeGlobal.Social
import MeGlobal.Property
import MeGlobal.Wealth
import MeGlobal.Other
import MeGlobal.G3Vehicles7
import MeGlobal.K4Excise8

/-! # Montenegro: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace MeGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [MeGlobal.G3Vehicles7.family25] ++ [MeGlobal.K4Excise8.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: montenegro-law ACTS.md at HEAD 16.11.2026, the complete list of acts (36,001, Sluzbeni list to 27.10.2026), screened by title: no act in force levies a net wealth tax; the only porezi na imovinu acts are 1994-1999 amendments of a Yugoslav-era law superseded by the Zakon o porezu na nepokretnosti (4100) and the Zakon o porezu na promet nepokretnosti (4400); R8 and R19 screens of 2024-26 found none." }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ MeGlobal.G3Vehicles7.notes25 g ++ MeGlobal.K4Excise8.notes25 g }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (MeTax.country.computeWith args c).toJson :=
  conservative_pit model MeTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end MeGlobal

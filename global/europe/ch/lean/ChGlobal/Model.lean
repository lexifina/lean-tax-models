import ChGlobal.Pit
import ChGlobal.Consumption
import ChGlobal.Corporate
import ChGlobal.Capital
import ChGlobal.Social
import ChGlobal.Property
import ChGlobal.Wealth
import ChGlobal.Other
import ChGlobal.K3Records17
import ChGlobal.Cover

/-! # Switzerland: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace ChGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [ChGlobal.K3Records17.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .propertyRecurrent, why := "4100: no recurrent property tax in the canton and city of Zürich (the model's reference): StG ZH (Nachtrag 127) § 1 lists the state taxes (income and wealth, profit and capital, withholding) and § 205 gives the municipalities only the Grundstückgewinnsteuer; real estate enters the wealth tax" }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ ChGlobal.K3Records17.notes25 g }

/-- The released 2025 model with the optional inputs of `ChGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ChTax.country.computeWith args c).toJson :=
  conservative_pit model0 ChTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ChGlobal

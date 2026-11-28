import KzGlobal.Pit
import KzGlobal.Corporate
import KzGlobal.Capital
import KzGlobal.Social
import KzGlobal.Property
import KzGlobal.Consumption
import KzGlobal.Customs
import KzGlobal.Other

/-! # Kazakhstan: kernel-2.0 model (generated from the family files present:
Corporate, Capital, Social, Property, Consumption, Customs, Other) -/

namespace KzGlobal
open TaxKernel TaxKernel.Global

def model : GlobalModel :=
  { base with
    route := Interest.route,
    families := Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Consumption.families ++ Customs.families ++ Other.families,
    absent := Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Consumption.absent ++ Customs.absent ++ Other.absent,
    notes := Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Consumption.notes ++ Customs.notes ++ Other.notes,
    unsupported := fun args g => Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Consumption.unsupported args g ++ Customs.unsupported args g ++ Other.unsupported args g }

/-- Global PIT uses the retirement-aware household calculation (SC248(3), OSMS28(7)).
The legacy salary contract remains separately available through KzTax.country. -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit =
      (retirementCountry.computeWith args (Interest.route (CanonGlobal.ofCanon c))).toJson := by
  rfl

end KzGlobal

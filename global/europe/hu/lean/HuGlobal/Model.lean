import HuGlobal.Pit
import HuGlobal.Consumption
import HuGlobal.Corporate
import HuGlobal.Capital
import HuGlobal.Social
import HuGlobal.Property
import HuGlobal.Wealth
import HuGlobal.Other
import HuGlobal.Cover

/-! # Hungary: kernel-2.0 model (generated from the family files present:
Consumption, Corporate, Capital, Social, Property, Wealth, Other) -/

namespace HuGlobal
open TaxKernel TaxKernel.Global

def model0 : GlobalModel :=
  { base with
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families,
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent,
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ Cover.kataSupplementalUnsupported g ++ Cover.kataFullTimeUnsupported g ++ Cover.kataCompanyUnsupported g ++ (if (g.household.adults.zip (List.range g.household.adults.length)).any
        (fun (a, i) => HuTax.flatRateOverLimit g.household (HuTax.rawAdult g.household i) a.selfEmployment) then
      ["flat-rate eligibility ends at the statutory receipts limit; stated gross receipts require booked withdrawal for ordinary PIT, while income that itself exceeds the limit is treated as ordinary personal income; other business profit, dividend and part-year minimum contributions without month-level dates remain unmodelled"] else []) }

/-- The released 2025 model with the optional inputs of `HuGlobal.Cover` (absent: unchanged). -/
def model : GlobalModel := Cover.wrapModel 2025 model0

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model0.computeGlobal args (CanonGlobal.ofCanon c)).pit = (HuTax.country.computeWith args c).toJson :=
  conservative_pit model0 HuTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end HuGlobal

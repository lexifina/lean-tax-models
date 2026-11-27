import StTax.Legacy
import StGlobal.Consumption
import StGlobal.Corporate
import StGlobal.Social

/-! # ST: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace StGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ socialNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry StTax.country) with
    families := [vat, corporate, inss], unsupported,
    notes := ["Sao Tome and Principe 2025 (R4): Lei 13/2019 (IVA), Lei 10/2009 (IRC), DL 6/2016 (minimum contribution); the held 2024 budget texts are a government proposal and a committee final proposal, not the promulgated Lei 03/2024. The applicable budget and minimum for the rule year are unverified"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (StTax.country.computeWith args c).toJson :=
  conservative_pit model StTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end StGlobal

import NgTax.Legacy
import NgGlobal.Consumption
import NgGlobal.Corporate
import NgGlobal.Other
import NgGlobal.Social
import NgGlobal.Capital
import NgGlobal.Customs
import NgGlobal.F3Company5

/-! # NG: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace NgGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ socialNotes g ++ capitalNotes g

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry NgTax.country) with
    families := [vat, corporate, stampConveyance, tet, itf, nsitf, nhia, divWht] ++ [NgGlobal.F3Company5.family25], unsupported := fun a g => unsupported a g ++ NgGlobal.F3Company5.notes25 g,
    notes := ["Nigeria 2025 (R4): -"] } : GlobalModel).withCustoms [tariff]

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (NgTax.country.computeWith args c).toJson :=
  conservative_pit model NgTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end NgGlobal

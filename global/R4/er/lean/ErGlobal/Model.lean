import ErTax.Legacy
import ErGlobal.Consumption
import ErGlobal.Corporate
import ErGlobal.Social

/-! # ER: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace ErGlobal
open TaxKernel TaxKernel.Global

/-- The 1.x income tax is a stub (no accessible statute: tax 0) and no corporate income tax statute is held: both are
incomplete, said in the notes the composer and the searches read (`<heading> ... incomplete`). -/
def gradeC (g : CanonGlobal) : List String :=
  if g.year != 2025 then [] else
  if g.entity == .company then ["1200 corporate income tax: 2025 not modelled (incomplete): no statute text held"]
  else ["1100 incomeTax: 2025 not modelled (incomplete): the 1.x income tax is a stub (no accessible statute), tax 0"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  gradeC g ++ consumptionNotes g ++ corporateNotes g ++ socialNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry ErTax.country) with
    families := [], unsupported,
    notes := ["Eritrea 2025 (R4): -"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ErTax.country.computeWith args c).toJson :=
  conservative_pit model ErTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ErGlobal

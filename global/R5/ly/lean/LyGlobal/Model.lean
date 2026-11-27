import LyTax.Legacy
import TaxKernel.Global
import LyGlobal.Corporate
import LyGlobal.Social
import LyGlobal.Transfers
import LyGlobal.Other
import LyGlobal.Pit

/-! # Libya: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace LyGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := corporateUnsupported g ++ socialUnsupported g ++ transfersUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry country25) with
    families := [corporate, social, transfers], unsupported := unsupported, absent := otherAbsent,
    notes := ["Libya 2025, kernel 2.0 (global/R5/ly); statutes cited per charge"] }

/-- The dated PIT uses `country25` (LyGlobal/Pit.lean); the current-year Law 44/1970 charge is uncomputed pending its primary status. -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (country25.computeWith args c).toJson :=
  conservative_pit model country25 (fun _ _ => rfl) (fun _ => rfl) args c

end LyGlobal

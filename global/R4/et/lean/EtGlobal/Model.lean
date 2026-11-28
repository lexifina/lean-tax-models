import EtTax.Legacy
import EtGlobal.Consumption
import EtGlobal.Corporate
import EtGlobal.Other
import EtGlobal.Capital
import EtGlobal.Social

/-! # ET: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace EtGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ capitalNotes g ++ socialNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry EtTax.country) with
    families := [vat, excise, corporate, stampTitle, divTax, intTax, shareGainFamily, typedRentFamily, poessa], unsupported,
    notes := ["Ethiopia 2025 (R4): VAT Proclamation No. 1341/2024 (Federal Negarit Gazette No. 61, 21 August 2024); tax year EFY 2018 (8 July 2025 - 7 July 2026), the fiscal year beginning in 2025 (Proclamation 1395/2025 art. 4: income derived as of July 8, 2025); EFY 2017 (8 July 2024 - 7 July 2025) is in no key"] }

-- FIXES_2025 batch 3 (row 25): key 2025 = EFY 2018 (period 2025-07-08..2026-07-07, Periods.lean; 1.x EtTax/Basic.lean), so the note names EFY 2018
#guard model.notes.length == 1
#guard ((model.notes.headD "").splitOn "tax year EFY 2018 (8 July 2025 - 7 July 2026)").length == 2
#guard ((model.notes.headD "").splitOn "holds most of 2025").length == 1

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (EtTax.country.computeWith args c).toJson :=
  conservative_pit model EtTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end EtGlobal

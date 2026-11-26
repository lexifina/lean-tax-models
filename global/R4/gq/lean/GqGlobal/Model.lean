import GqTax.Legacy
import GqGlobal.Consumption
import GqGlobal.Corporate
import GqGlobal.Property
import GqGlobal.Transfers
import GqGlobal.Social

/-! # GQ: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace GqGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ propertyNotes g ++ transfersNotes g ++ socialNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry GqTax.country) with
    families := [vat, excise, corporate, itp, ibi, patrimonio, inseso], unsupported, absent := [] ++ [{ oecd := .estate, why := "4300: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, GNQ, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years.  (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["Equatorial Guinea 2025 (R4): Ley Tributaria Núm. 1/2024 (in force for 2025)"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GqTax.country.computeWith args c).toJson :=
  conservative_pit model GqTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GqGlobal

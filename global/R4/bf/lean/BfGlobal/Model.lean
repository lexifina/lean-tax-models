import BfTax.Legacy
import BfGlobal.Consumption
import BfGlobal.Corporate
import BfGlobal.Other
import BfGlobal.Capital
import BfGlobal.Social
import BfGlobal.Property
import BfGlobal.Transfers
import BfGlobal.Absent
import BfGlobal.Customs
import BfGlobal.Z1Records4
import BfGlobal.MicroBusiness -- CGI arts. 533-2 and 536, individual CME forfait.

/-! # BF: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace BfGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ capitalNotes g ++ socialNotes g ++ propertyNotes g ++ transfersNotes g ++ cmeForfaitNotes g

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry BfTax.country) with
    families := [vat, excise, corporate, patente, tvm, ircmDiv, ircmInt, irf, tpvi, tpa, cnss, cfBuilt, cfLand, mutImm, gratuit] ++ [BfGlobal.Z1Records4.family25, cmeForfait, cmeDeclarative], unsupported := fun a g => unsupported a g ++ BfGlobal.Z1Records4.notes25 g, absent := absentList,
    notes := ["Burkina Faso 2025 (R4): CGI à jour LF 2023 (DGI); LF 2024 OCR held; CME arts. 533-1/533-2/536: CGI 2026 original and CGI 2023 forfait table held; 2025 fixed table carried, separate 2025 table unread; other regimes incomplete"] } : GlobalModel).withCustoms [tariff]

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (BfTax.country.computeWith args c).toJson :=
  conservative_pit model BfTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end BfGlobal

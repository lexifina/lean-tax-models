import GaTax.Legacy
import GaGlobal.Consumption
import GaGlobal.Corporate
import GaGlobal.Capital
import GaGlobal.Social
import GaGlobal.Property
import GaGlobal.Transfers
import GaGlobal.Other
import GaGlobal.PatenteScope
import GaGlobal.Absent
import GaGlobal.Z1Records10

/-! # GA: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace GaGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ capitalNotes g ++ socialNotes g ++ propertyNotes g ++ transfersNotes g ++ otherNotes g ++ patenteScopeNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry GaTax.country) with
    families := [vat, excise, corporate, ircm, ircmInt, tsil, cnamgs, fnh, cnss, regImm, cfuHome, cfuOther, succession, donation, scopedPatente, vehLuxe] ++ [GaGlobal.Z1Records10.family25], unsupported := fun a g => unsupported a g ++ GaGlobal.Z1Records10.notes25 g, absent := absentList,
    notes := ["Gabon 2025 (R4): CGI 2025"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GaTax.country.computeWith args c).toJson :=
  conservative_pit model GaTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GaGlobal

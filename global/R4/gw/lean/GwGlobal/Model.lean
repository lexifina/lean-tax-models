import GwTax.Legacy
import GwGlobal.Consumption
import GwGlobal.Corporate
import GwGlobal.Social
import GwGlobal.Customs

/-! # GW: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace GwGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ socialNotes g

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry GwTax.country) with
    families := [vat], unsupported,
    notes := ["Guinea-Bissau 2025 (R4): Lei n.º 4/2022 (Código do IVA, Boletim Oficial n.º 8, fourth supplement, 25 February 2022); Despacho n.º 130/GMF/2024, provision 1, dated 31 October 2024, sets nationwide IVA implementation to 1 January 2025. Complete subsequent amendments remain unverified. The separate 2026 plan retains its explicit unverified carry."] } : GlobalModel).withCustoms [tariff]

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (GwTax.country.computeWith args c).toJson :=
  conservative_pit model GwTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end GwGlobal

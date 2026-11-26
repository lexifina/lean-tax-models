import KwTax.Legacy
import TaxKernel.Global
import KwGlobal.Consumption
import KwGlobal.Corporate
import KwGlobal.Social
import KwGlobal.Payroll
import KwGlobal.Zakat
import KwGlobal.Customs
import KwGlobal.Other

/-! # Kuwait: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace KwGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g ++ zakatUnsupported g ++ customsUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry KwTax.country) with
    families := [corporate, zakat, nlst, customs, social], unsupported := unsupported, absent := consumptionAbsent ++ otherAbsent ++ [{ oecd := .transactions, why := "4400: no tax on transfers of immovable property and no stamp duty: PwC Kuwait, corporate other taxes (last reviewed 22.7.2026): 'There are no transfer taxes (e.g. stamp duty, real estate) in Kuwait'; no law in force in 2025 levies one (the Constitution art. 134 reserves taxes to law; tax laws read as for 4100-4300); Real Estate Registration Department fees not read" }],
    notes := ["Kuwait 2025, kernel 2.0 (global/R5/kw); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (KwTax.country.computeWith args c).toJson :=
  conservative_pit model KwTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end KwGlobal

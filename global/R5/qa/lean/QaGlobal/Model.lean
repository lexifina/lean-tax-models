import QaTax.Legacy
import TaxKernel.Global
import QaGlobal.Consumption
import QaGlobal.Corporate
import QaGlobal.Social
import QaGlobal.Payroll
import QaGlobal.Customs
import QaGlobal.Other

/-! # Qatar: kernel-2.0 model (generated from the family modules; DESIGN.md §6) -/

namespace QaGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String := consumptionUnsupported g ++ corporateUnsupported g ++ socialUnsupported g ++ payrollUnsupported g ++ customsUnsupported g

def model : GlobalModel :=
  { (GlobalModel.ofCountry QaTax.country) with
    families := [consumption, corporate, social, payroll, customs], unsupported := unsupported, absent := consumptionAbsent ++ otherAbsent ++ [{ oecd := .transactions, why := "4400: not levied in 2025 and 2026: Not levied in 2025 and 2026: Deloitte Qatar Highlights 2025 and 2026 (identical wording): \"Transfer tax: There is no transfer tax. Stamp duty: There is no stamp duty. Real property tax: There is no real property tax.\"; PwC Qatar 17.9.2026 agrees. Only registration fees (MoJ Decisions 70/2025 and 72/2025, fee schedule not read) are charged, which are fees, not a tax." }],
    notes := ["Qatar 2025, kernel 2.0 (global/R5/qa); statutes cited per charge"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (QaTax.country.computeWith args c).toJson :=
  conservative_pit model QaTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end QaGlobal

import TaxKernel.Global

/-! # Sd: unpriced payroll and workforce levies (OECD 3000) -/

namespace SdGlobal
open TaxKernel TaxKernel.Global

def payrollNote : String :=
  "3000 payroll and workforce incomplete: the archived Non-Sudanese Employment Act 2001 arts. 4–7, 12–13 and 16 describes work permits and exceptions. The applicable fee instrument, payer and chargeable event are unverified for 2025 and 2026; no payroll or permit charge is computed."

def payrollUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [payrollNote] else []

end SdGlobal

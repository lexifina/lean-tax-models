import TaxKernel.Global

/-! # Iq: taxes on payroll and workforce (OECD 3000), incomplete

3000 taxes on payroll and workforce: work-permit fees for foreign workers (Labour Law 37/2015 and its instructions; not read); no payroll tax in the laws read (ITL 113/1982, Retirement and Social Security Law 18/2023). Maintainer decision OECD 3000 covers taxes paid by employers as a fixed amount per person employed, so a per-worker fee levied by law on employers belongs here and the heading is not cited absent until the fee text is read; a one-off permit issuance charge that does not scale with the workforce is not a tax (note only). No company input carries the workforce by nationality. Incomplete.
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global

def payrollNote : String := "3000 taxes on payroll and workforce: work-permit fees for foreign workers (Labour Law 37/2015 and its instructions; not read); no payroll tax in the laws read (ITL 113/1982, Retirement and Social Security Law 18/2023). Maintainer decision OECD 3000 covers taxes paid by employers as a fixed amount per person employed, so a per-worker fee levied by law on employers belongs here and the heading is not cited absent until the fee text is read; a one-off permit issuance charge that does not scale with the workforce is not a tax (note only). No company input carries the workforce by nationality. Incomplete."

def payrollUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [payrollNote] else []

end IqGlobal

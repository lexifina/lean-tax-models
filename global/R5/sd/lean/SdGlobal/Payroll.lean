import TaxKernel.Global

/-! # Sd: taxes on payroll and workforce (OECD 3000), incomplete

3000 taxes on payroll and workforce: fees for work permits of foreign workers (Labour Act 1997; not read); no payroll tax in the laws read (Income Tax Act 1986, VAT Act 2000). Maintainer decision OECD 3000 covers taxes paid by employers as a fixed amount per person employed, so a per-worker fee levied by law on employers belongs here and the heading is not cited absent until the fee text is read; a one-off permit issuance charge that does not scale with the workforce is not a tax (note only). No company input carries the workforce by nationality. Incomplete.
-/

namespace SdGlobal
open TaxKernel TaxKernel.Global

def payrollNote : String := "3000 taxes on payroll and workforce: fees for work permits of foreign workers (Labour Act 1997; not read); no payroll tax in the laws read (Income Tax Act 1986, VAT Act 2000). Maintainer decision OECD 3000 covers taxes paid by employers as a fixed amount per person employed, so a per-worker fee levied by law on employers belongs here and the heading is not cited absent until the fee text is read; a one-off permit issuance charge that does not scale with the workforce is not a tax (note only). No company input carries the workforce by nationality. Incomplete."

def payrollUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [payrollNote] else []

end SdGlobal

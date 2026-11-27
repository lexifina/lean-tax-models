import TaxKernel.Global

namespace IeGlobal.EmploymentEmoluments
open TaxKernel TaxKernel.Global Lean

/-- TCA1997 ss.123(2),(4),201(5),(8),983: the assessable termination payment is
Schedule E emoluments. Revenue TDM05-05-19 (March2026) para3.3: "the first EUR10,160",
"For each complete year ... an additional EUR765"; para3.8: "a lifetime cap of
EUR200,000". Existing basic-exemption calculation shared by the charge and PRSA cap;
inputs cover the basic exemption, not increased exemption or SCSB claims. -/
def terminationTaxable (a : Json) : Int :=
  let num (k : String) := intField a k
  let pay := pos (num "terminationPayment")
  let basicEx := min 200000 (10160 + 765 * pos (num "serviceYears"))
  let priorSame := pos (num "priorTerminationPayment")
  let priorLife := pos (num "priorTerminationExemptionUsed")
  let remBasic := min (pos (basicEx - priorSame)) (pos (200000 - priorLife - min basicEx priorSame))
  pos (pay - remBasic)

end IeGlobal.EmploymentEmoluments

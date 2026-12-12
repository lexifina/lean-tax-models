import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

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

/-- TCA787A(1), FA2024s.12(b): "100 per cent of the employee's emoluments
in the year of assessment from that employer". An explicit amount records actual
Schedule E emoluments from the PRSA contributor. Otherwise wages and housing are
from that employer; terminationPaymentOtherEmployer declares a different payer. -/
def prsaEmoluments (a : Json) : Int :=
  match (a.getObjValAs? Int "employerPrsaSameEmployerEmoluments").toOption with
  | some amount => if amount >= 0 then amount else 0
  | none => pos (TaxKernel.K.«wages».int a) + pos (TaxKernel.K.«employerHousingValue».int a) +
      (if TaxKernel.K.«terminationPaymentOtherEmployer».bool a then 0 else terminationTaxable a)

end IeGlobal.EmploymentEmoluments

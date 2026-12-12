import HrGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace HrGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := TaxKernel.K.«thresholdAssessmentIncome».int g.household.raw
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desired (g : CanonGlobal) : Int :=
  let n := (g.household.children.filter fun c => c.age < 19).length
  let members := g.household.adults.length + n
  round100 (HrTax.dzdYearY HrTax.yp2025 n members (100 * amount g))
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child allowance on statutory household income",
    statute := "Zakon o doplatku za djecu arts. 16-18, NN 156/2023",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end HrGlobal.ThresholdAssessmentConcepts

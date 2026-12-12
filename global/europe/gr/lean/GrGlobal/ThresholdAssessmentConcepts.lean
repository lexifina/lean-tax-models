import GrGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace GrGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := TaxKernel.K.«thresholdAssessmentIncome».int g.household.raw
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desired (g : CanonGlobal) : Int :=
  let kids := (g.household.children.filter fun c => c.age < GRTax.benefitAgeLimit).length
  let parents := if g.household.married && g.household.adults.length >= 2 then 2 else 1
  round100 (GRTax.childBenefit parents kids (100 * amount g))
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child benefit on statutory equivalent-family income",
    statute := "Law 4512/2018 art. 214(3)-(6)",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end GrGlobal.ThresholdAssessmentConcepts

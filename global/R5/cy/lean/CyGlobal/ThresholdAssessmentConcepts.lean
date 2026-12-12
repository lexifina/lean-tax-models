import CyGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace CyGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := TaxKernel.K.«thresholdAssessmentIncome».int g.household.raw
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desired (g : CanonGlobal) : Int :=
  let n := (g.household.children.filter fun c => c.age < CYTax.childAgeLimit).length
  let x := 100 * amount g
  round100 (CYTax.childBenefit n x g.year + CYTax.singleParent (g.household.adults.length == 1) n x g.year)
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child and single-parent benefit on statutory family income",
    statute := "Child Benefit Law 167(I)/2002 Schedule paras 2, 4, 8-9",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end CyGlobal.ThresholdAssessmentConcepts

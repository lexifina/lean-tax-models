import PtGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace PtGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := TaxKernel.K.«thresholdAssessmentIncome».int g.household.raw
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desired (g : CanonGlobal) : Int :=
  let ages := g.household.children.map (fun c => c.age)
  let mono := g.household.adults.length == 1 && !ages.isEmpty
  round100 (PTTax.abono (100 * amount g) ages mono false PTTax.y2025).1
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Family allowance on statutory reference income",
    statute := "Decree-Law 176/2003 arts. 9, 14-15; Portaria 112/2025/1",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end PtGlobal.ThresholdAssessmentConcepts

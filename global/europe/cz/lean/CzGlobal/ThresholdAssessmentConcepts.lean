import CzGlobal.Model
import TaxKernel.Global2.Benefits

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace CzGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := intField g.household.raw "thresholdAssessmentIncome"
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desired (g : CanonGlobal) : Int :=
  let h := _root_.parseHousehold g.household.raw
  let kids := h.children.filter fun c => c.age < 26
  if kids.isEmpty then 0 else
  let z := CzTax.zmP h.year 1
  let eligible := amount g / 12 * 100 <= CzTax.zmFamilyAt h z * CzTax.pridavekCoefPct
  let raised := h.adults.any fun a => a.wages > 0 || a.selfEmployment > 0
  let monthly := (kids.map fun c => if raised then CzTax.pridavekRaised c.age else CzTax.pridavekBasic c.age).foldl (· + ·) 0
  if eligible then monthly * h.pridavekMonths else 0
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child allowance on statutory family net income",
    statute := "Act 117/1995 Coll. sections 5 and 17-18",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end CzGlobal.ThresholdAssessmentConcepts

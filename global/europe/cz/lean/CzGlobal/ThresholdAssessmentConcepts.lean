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
def present (g : CanonGlobal) : Bool :=
  match g.household.raw.getObjVal? "thresholdAssessmentIncome" with
  | .ok (.num value) => decide (value.mantissa ≥ 0)
  | _ => false

def desired (g : CanonGlobal) : Int :=
  let h := _root_.parseHousehold g.household.raw
  -- Act 117/1995 §§4, 6(a), 17–18: the assessment replaces income, not the monthly schedules or the earnings test.
  (CzTax.compute h (some (amount g))).benefits
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child allowance on statutory family net income",
    statute := "Act 117/1995 Coll. sections 5 and 17-18",
    amount := fun g => if present g then some (desired g - (m.computeGlobal [] g).benefits) else none }

def wrap (m : GlobalModel) : GlobalModel :=
  -- Act 152/2025 Art. XIV(1): the transitional payment keeps the prior award; current income does not reassess it.
  if m.year == "2026" then m else m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end CzGlobal.ThresholdAssessmentConcepts

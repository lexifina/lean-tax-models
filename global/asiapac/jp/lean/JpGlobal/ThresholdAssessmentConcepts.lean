import JpGlobal.Model
import JpGlobal.Y2026.Pit.Benefit
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income

`household.thresholdAssessmentIncome` is the amount determined under the named
benefit or refundable-credit statute for its threshold test.  It is not gross,
taxable, or current-year income unless that statute says so.  Absent input is
strictly neutral.  Sources and generic probes are recorded under blockers/R8.
-/

namespace JpGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean

def amount (g : CanonGlobal) : Int := TaxKernel.K.«thresholdAssessmentIncome».int g.household.raw
def present (g : CanonGlobal) : Bool := amount g > 0
def round100 (x : Int) : Int := divR .halfUp x 100

def desiredFuyo (g : CanonGlobal) : Int :=
  let kids := g.household.children.filter fun c => c.age <= 18
  let deps := (g.household.children.filter fun c => c.age < 23).map (fun c => c.age)
  if g.household.married || g.household.adults.length != 1 then 0
  -- The dated module owns the April2026 payment amounts and coefficients.
  else if g.year = 2026 then JpTax26.fuyoYearY g.year kids.length (amount g) deps
  else JpTax.fuyoYearY g.year kids.length (amount g) deps
def oldFuyo (m : GlobalModel) (g : CanonGlobal) : Int :=
  let d := (m.computeGlobal [] g).pit.getObjValD TaxKernel.K.«detail».name
  TaxKernel.Global.jInt d TaxKernel.K.«childRearingAllowance_jidoFuyoTeate».name
def rule (m : GlobalModel) : BenefitRule :=
  { name := "Child-rearing allowance on statutory prior-year income",
    statute := "Child Rearing Allowance Act art. 9; Enforcement Order arts. 2-4",
    amount := fun g => if present g then some (desiredFuyo g - oldFuyo m g) else none }

def wrap (m : GlobalModel) : GlobalModel := m.withBenefits [rule m]
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end JpGlobal.ThresholdAssessmentConcepts

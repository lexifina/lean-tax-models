import KrGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income for refundable incentives

`household.thresholdAssessmentIncome` supplies the annual total-income amount
tested by the refundable child incentive. Absent input leaves the PIT line byte-identical.
-/
namespace KrGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean
def present (c : Canon) : Bool := TaxKernel.K.«thresholdAssessmentIncome».int c.raw > 0
def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      if !present c then j else
      let d := j.getObjValD TaxKernel.K.«detail».name
      let old := TaxKernel.K.«childTaxCredit_janyeoJangryeogeum».int d
      let earned := TaxKernel.K.«earnedTotal_chongGeubyeoDeung».int d
      let kind := (TaxKernel.K.«householdKind_0single_1oneEarner_2dualEarner».int d).toNat
      let n := (c.children.filter fun k => k.age <= KrTax.dependentChildMaxAge).length
      let credits := isum ((TaxKernel.K.«persons».arr d).toList.map fun p => TaxKernel.K.«childCredit_59_2».int p)
      let assessed := TaxKernel.K.«thresholdAssessmentIncome».int c.raw
      let fresh := KrTax.ctc kind n earned assessed credits c.year
      let d' := (d.setObjVal! TaxKernel.K.«childTaxCredit_janyeoJangryeogeum».name (toJson fresh)).setObjVal!
        TaxKernel.K.«totalIncome_chongSodeuk».name (toJson assessed)
      (j.setObjVal! TaxKernel.K.«incomeTax».name (toJson (TaxKernel.K.«incomeTax».int j + old - fresh))).setObjVal! TaxKernel.K.«detail».name d' }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.ThresholdAssessmentConcepts

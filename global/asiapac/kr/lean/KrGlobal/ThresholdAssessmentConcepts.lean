import KrGlobal.Model

/-! # Statutory threshold assessment income for refundable incentives

`household.thresholdAssessmentIncome` supplies the annual total-income amount
tested by the refundable child incentive. Absent input leaves the PIT line byte-identical.
-/
namespace KrGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean
def present (c : Canon) : Bool := intField c.raw "thresholdAssessmentIncome" > 0
def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      if !present c then j else
      let d := j.getObjValD "detail"
      let old := TaxKernel.Global.jInt d "childTaxCredit_janyeoJangryeogeum"
      let earned := TaxKernel.Global.jInt d "earnedTotal_chongGeubyeoDeung"
      let kind := (TaxKernel.Global.jInt d "householdKind_0single_1oneEarner_2dualEarner").toNat
      let n := (c.children.filter fun k => k.age <= KrTax.dependentChildMaxAge).length
      let credits := isum ((arrField d "persons").toList.map fun p => TaxKernel.Global.jInt p "childCredit_59_2")
      let assessed := intField c.raw "thresholdAssessmentIncome"
      let fresh := KrTax.ctc kind n earned assessed credits c.year
      let d' := (d.setObjVal! "childTaxCredit_janyeoJangryeogeum" (toJson fresh)).setObjVal!
        "totalIncome_chongSodeuk" (toJson assessed)
      (j.setObjVal! "incomeTax" (toJson (TaxKernel.Global.jInt j "incomeTax" + old - fresh))).setObjVal! "detail" d' }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.ThresholdAssessmentConcepts

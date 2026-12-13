import KrGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Statutory threshold assessment income for refundable incentives

`household.thresholdAssessmentIncome` supplies the annual total-income amount
tested by the refundable child incentive. Absent input leaves the PIT line byte-identical.
-/
namespace KrGlobal.ThresholdAssessmentConcepts
open TaxKernel TaxKernel.Global Lean
def present (c : HouseholdLine) : Bool := TaxKernel.K.«thresholdAssessmentIncome».int c.raw > 0
/-- The household kind in the PIT detail, decoded from its closed list (L063, reviewer D3 2026-12-12): `0` single, `1`
one earner, `2` dual earner (the kinds of 조세특례제한법 제100조의3 / 제100조의27, written by `KrTax.Out`). It was read
as a number cut at 0 (`(….int d).toNat`), so an absent, negative or non-numeric value silently read as `0` = single;
any value outside the list is now `none`, and the wrapper then leaves the line unchanged. -/
def householdKind? (d : Json) : Option KrTax.Kind :=
  match TaxKernel.K.«householdKind_0single_1oneEarner_2dualEarner».int? d with
  | some 0 => some 0
  | some 1 => some 1
  | some 2 => some 2
  | _ => none
-- provenance: property (a property of the decoder for all inputs; not a check of the law's figures)
/-- Only the three listed codes decode; nothing else is cast to a kind. -/
theorem householdKind?_mem (d : Json) (k : KrTax.Kind) (h : householdKind? d = some k) : k = 0 ∨ k = 1 ∨ k = 2 := by
  unfold householdKind? at h
  split at h <;> (try cases h) <;> simp
def wrap (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      if !present c then j else
      let d := j.getObjValD TaxKernel.K.«detail».name
      let old := TaxKernel.K.«childTaxCredit_janyeoJangryeogeum».int d
      let earned := TaxKernel.K.«earnedTotal_chongGeubyeoDeung».int d
      match householdKind? d with
      | none => j
      | some kind =>
      let n := (c.children.filter fun k => k.age <= KrTax.dependentChildMaxAge).length
      let credits := isum ((TaxKernel.K.«persons».arr d).toList.map fun p => TaxKernel.K.«childCredit_59_2».int p)
      let assessed := TaxKernel.K.«thresholdAssessmentIncome».int c.raw
      let fresh := KrTax.ctc kind n earned assessed credits c.year
      let d' := (d.setObjVal! TaxKernel.K.«childTaxCredit_janyeoJangryeogeum».name (toJson fresh)).setObjVal!
        TaxKernel.K.«totalIncome_chongSodeuk».name (toJson assessed)
      (j.setObjVal! TaxKernel.K.«incomeTax».name (toJson (TaxKernel.K.«incomeTax».int j + old - fresh))).setObjVal! TaxKernel.K.«detail».name d' }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.ThresholdAssessmentConcepts

import TaxKernel.Global
import TaxKernel.Global2.ExciseRule
import TaxKernel.Global2.Vehicle
import TaxKernel.Global2.WhtState
import TaxKernel.Global2.Stack

/-! # L057 (reviewer D15 2026-12-12): what tax text a maker gives its charges

A year plan once dropped other taxes from a family's charges by a tax-text prefix (`!(dl.any (ch.tax.startsWith ·))`).
Where the family can never make such a charge the drop is the identity (`List.filter_taxPrefix_vacuous`); a plan file
proves that, for all inputs, from these facts on the makers: the charge's `tax` is the maker's name argument. -/

namespace TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem charge_tax (oecd : Oecd) (tax : String) (base : Int) (relief schedule : Int → Int) (credit : Int)
    (refundable : Bool) (event : String) (level : Level) (bearer : Bearer) (statute : String) (record : Option Nat)
    (eventTag : Option ChargeEvent) (disposal : Option Nat) (chargeId : Option ChargeId) (onDisposal : Bool) :
    (charge oecd tax base relief schedule credit refundable event level bearer statute record eventTag disposal
      chargeId onDisposal).tax = tax := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem flatCharge_tax (oecd : Oecd) (tax : String) (amount : Int) (event : String) (level : Level) (bearer : Bearer)
    (statute : String) (base : Int) (record : Option Nat) (eventTag : Option ChargeEvent) (disposal : Option Nat)
    (chargeId : Option ChargeId) (onDisposal : Bool) :
    (flatCharge oecd tax amount event level bearer statute base record eventTag disposal chargeId onDisposal).tax = tax := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Charge.withIdOpt_tax (c : Charge) (o : Option ChargeId) : (c.withIdOpt o).tax = c.tax := by
  cases o <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A withholding charge carries the withholding's name. -/
theorem Wht.chargeOf_tax (w : Wht) (p : Payment) (i : Nat) : (w.chargeOf p i).tax = w.name := by
  simp only [Wht.chargeOf, Charge.withIdOpt_tax]; rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Wht.charges_tax (w : Wht) (co : Company) : ∀ c ∈ w.charges co, c.tax = w.name := by
  intro c hc
  simp only [Wht.charges, List.mem_map] at hc
  obtain ⟨⟨p, i⟩, _, rfl⟩ := hc
  exact Wht.chargeOf_tax w p i

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A regime's CIT charge carries the regime's name. -/
theorem CorpRegime.citCharge_tax (r : CorpRegime) (co : Company) (statute : String) (credit : Int) :
    (r.citCharge co statute credit).tax = r.name := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem exciseRuleCharges_tax (rules : List ExciseRule) (g : CanonGlobal) (firstOnly : Bool) :
    ∀ c ∈ exciseRuleCharges rules g firstOnly, ∃ r ∈ rules, c.tax = r.name :=
  fun c hc => (exciseRuleCharges_oecd_tax rules g firstOnly c hc).2

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A vehicle-tax charge carries the tax's name. -/
theorem VehicleTax.toChargeIn_tax (t : VehicleTax) (g : CanonGlobal) (v : Vehicle) (k : Nat) :
    (t.toChargeIn g v k).tax = t.name := by
  unfold VehicleTax.toChargeIn VehicleTax.toCharge
  split <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem vehicleTaxCharges_tax (ts : List VehicleTax) (g : CanonGlobal) (firstOnly : Bool) :
    ∀ c ∈ vehicleTaxCharges ts g firstOnly, ∃ t ∈ ts, c.tax = t.name := by
  intro c hc
  simp only [vehicleTaxCharges, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨⟨v, k⟩, _, t, ht, rfl⟩ := hc
  refine ⟨t, ?_, VehicleTax.toChargeIn_tax t g v k⟩
  split at ht
  · exact (List.mem_filter.mp (List.mem_of_mem_take ht)).1
  · exact (List.mem_filter.mp ht).1

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A tax-prefix drop that matches no charge is the identity**: the schema of the year-plan vacuity theorems. -/
theorem List.filter_taxPrefix_vacuous (l : List Charge) (dl : List String)
    (h : ∀ c ∈ l, (dl.any fun t => c.tax.startsWith t) = false) :
    (l.filter fun ch => !(dl.any fun t => ch.tax.startsWith t)) = l :=
  List.filter_eq_self.mpr fun c hc => by simp [h c hc]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A statement on every element of a conditional list, split by the condition (the vacuity proofs distribute over a
family's `if … then … else …` lists with it). -/
theorem List.forall_mem_ite {α : Type _} (b : Prop) [Decidable b] (l1 l2 : List α) (P : α → Prop) :
    (∀ x ∈ (if b then l1 else l2), P x) ↔ (b → ∀ x ∈ l1, P x) ∧ (¬b → ∀ x ∈ l2, P x) := by
  by_cases h : b <;> simp [h]

/-! K9c (reviewer D15): withholding by recipient state and income stacked on the 1.x model -/
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem StateWht.chargeOf_tax (w : StateWht) (p : Payment) (x : PaymentX) (i : Nat) : (w.chargeOf p x i).tax = w.name := by
  unfold StateWht.chargeOf
  split <;> (simp only [Charge.withIdOpt_tax]; rfl)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem StateWht.charges_tax (w : StateWht) (g : CanonGlobal) : ∀ c ∈ w.charges g, c.tax = w.name := by
  intro c hc
  simp only [StateWht.charges, List.mem_map] at hc
  obtain ⟨⟨p, i⟩, _, rfl⟩ := hc
  exact StateWht.chargeOf_tax w p _ i

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem stackSlices_rule (pit : HouseholdLine → Lean.Json) (g : CanonGlobal) :
    ∀ (rules : List StackRule) (c : HouseholdLine) (j : Lean.Json) (ok : Bool), ∀ s ∈ stackSlices pit g rules c j ok, s.rule ∈ rules := by
  intro rules
  induction rules with
  | nil => intro c j ok s hs; simp [stackSlices] at hs
  | cons r rs ih =>
    intro c j ok s hs
    simp only [stackSlices] at hs
    repeat' split at hs
    all_goals (try simp only [List.mem_cons] at hs)
    all_goals first
      | exact List.mem_cons_of_mem _ (ih _ _ _ s hs)
      | ((rcases hs with rfl | hs) <;> first | exact List.mem_cons_of_mem _ (ih _ _ _ _ hs) | simp)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem shareStackRate_rule (ss : List StackSlice) : ∀ s ∈ shareStackRate ss, ∃ s' ∈ ss, s.rule = s'.rule := by
  intro s hs
  unfold shareStackRate at hs
  split at hs
  · exact ⟨s, hs, rfl⟩
  · simp only [List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    refine ⟨s', hs', ?_⟩
    repeat' split
    all_goals rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- each stacked charge carries the name of one of the rules, or that name with " (local income tax)" -/
theorem stackCharges_tax (pit : List String → HouseholdLine → Lean.Json) (route : CanonGlobal → HouseholdLine)
    (rules : List StackRule) (args : List String) (g : CanonGlobal) :
    ∀ c ∈ stackCharges pit route rules args g, ∃ r ∈ rules, c.tax = r.name ∨ c.tax = r.name ++ " (local income tax)" := by
  intro c hc
  unfold stackCharges at hc
  split at hc
  · simp at hc
  · simp only [List.mem_flatMap] at hc
    obtain ⟨s, hs, hc⟩ := hc
    obtain ⟨s', hs', hr⟩ := shareStackRate_rule _ s hs
    have h1 := stackSlices_rule (pit args) g rules _ _ _ s' hs'
    refine ⟨s.rule, hr ▸ h1, ?_⟩
    unfold StackSlice.charges at hc
    split at hc
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · split at hc
        · simp at hc
        · simp only [List.mem_singleton] at hc; subst hc; exact Or.inr rfl
    · simp at hc

end TaxKernel.Global

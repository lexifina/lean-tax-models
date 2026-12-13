import TaxKernel.Global2

/-!
# TaxKernel.Global2.Valuation (2.19.0, 2026-11-25): the value a transfer tax reads, chosen by each model's statute

`Transfer.statutoryValue` (2.0) reads a transfer's `assessed` key whenever it is given, so `estateCharge` and
`InheritanceTax` value every gift and inheritance at the assessed value. That is the statute where the law values
property by rule (TW 遺產及贈與稅法 art. 10: 公告土地現值 and 評定標準價格; NL WOZ value; DK public valuation), and
not where it charges the market value (UK IHTA 1984 s. 160, ZA Estate Duty Act 1955 s. 5, IE CATCA 2003 s. 26 ...).

`ValueBasis` makes the basis a per-model choice:
* `assessed`: the 2.0 rule (the assessed value when given, else the market value `value`);
* `market`: the market value `value`; an `assessed` key is ignored;
* `higher`: the higher of the two (PH NIRC s. 88 (B): the fair market value or the zonal value, whichever is higher).

`Transfer.atBasis b t` rewrites one transfer so that every existing kernel function (`statutoryValue`, `estateCharge`,
`InheritanceTax.charges`, `TransferX.realPropertyPart`) reads the chosen value; `estateChargeBy` and
`InheritanceTax.chargesBy` apply it to a list. With `.assessed` they are the 2.0 functions (`rfl` theorems below), so
a model that chooses the assessed basis computes exactly as before.

**Additive, nothing imports this module**: no existing kernel olean and no country output changes until a model
imports it and chooses a basis other than `assessed`; lines without transfers never change (the functions only map
the transfer list).
-/

namespace TaxKernel.Global
open TaxKernel

/-- The value a transfer tax reads (see the module doc). -/
inductive ValueBasis where
  | assessed
  | market
  | higher
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The transfer as the chosen basis values it: `statutoryValue` of the result is the value the statute charges. -/
def Transfer.atBasis (b : ValueBasis) (t : Transfer) : Transfer :=
  match b with
  | .assessed => t
  | .market => { t with assessed := -1 }
  | .higher => if t.assessed < 0 then t else { t with assessed := max t.value t.assessed }

/-- The value the chosen basis reads. -/
def Transfer.valueBy (b : ValueBasis) (t : Transfer) : Int := (t.atBasis b).statutoryValue
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Transfer.atBasis_assessed (t : Transfer) : t.atBasis .assessed = t := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem Transfer.valueBy_assessed (t : Transfer) : t.valueBy .assessed = t.statutoryValue := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Transfer.map_atBasis_assessed (ts : List Transfer) : ts.map (Transfer.atBasis .assessed) = ts := by
  have h : Transfer.atBasis .assessed = id := funext fun _ => rfl
  rw [h, List.map_id]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Transfer.valueBy_market (t : Transfer) : t.valueBy .market = t.value := by
  simp [Transfer.valueBy, Transfer.atBasis, Transfer.statutoryValue]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem Transfer.valueBy_higher_ge (t : Transfer) : t.value ≤ t.valueBy .higher := by
  unfold Transfer.valueBy Transfer.atBasis Transfer.statutoryValue
  by_cases h : t.assessed < 0
  · simp [h]
  · simp only [h, if_false]
    have : ¬ (max t.value t.assessed < 0) := by omega
    simp [this]
    omega

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Without an `assessed` key every basis reads the market value: lines that give none never change. -/
theorem Transfer.valueBy_noAssessed (b : ValueBasis) (t : Transfer) (h : t.assessed < 0) : t.valueBy b = t.value := by
  cases b <;> simp [Transfer.valueBy, Transfer.atBasis, Transfer.statutoryValue, h]

/-- `estateCharge` on the transfers valued by the basis. -/
def estateChargeBy (b : ValueBasis) (name : String) (sched : Schedule) (round : Rule) (nilBand : Int)
    (exempt : List Relation) (ts : List Transfer) (statute : String) : Charge :=
  estateCharge name sched round nilBand exempt (ts.map (Transfer.atBasis b)) statute
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem estateChargeBy_assessed (name : String) (sched : Schedule) (round : Rule) (nilBand : Int)
    (exempt : List Relation) (ts : List Transfer) (statute : String) :
    estateChargeBy .assessed name sched round nilBand exempt ts statute
      = estateCharge name sched round nilBand exempt ts statute := by
  simp only [estateChargeBy, Transfer.map_atBasis_assessed]

/-- `InheritanceTax.charges` on the transfers valued by the basis. -/
def InheritanceTax.chargesBy (it : InheritanceTax) (b : ValueBasis) (ts : List Transfer) (statute : String) :
    List Charge :=
  it.charges (ts.map (Transfer.atBasis b)) statute
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem InheritanceTax.chargesBy_assessed (it : InheritanceTax) (ts : List Transfer) (statute : String) :
    it.chargesBy .assessed ts statute = it.charges ts statute := by
  simp only [InheritanceTax.chargesBy, Transfer.map_atBasis_assessed]

def kernelVersionValuation : String := "TaxKernel 2.19.0 (2026-11-25)"

/- Toy calls: an estate of 1,000,000 market value assessed at 400,000; nil band 325,000; 40 %. -/
private def tMv : Transfer := { kind := .inheritance, value := 1000000, relation := .child, assessed := 400000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (estateChargeBy .assessed "t" (Schedule.flat 4000) {} 325000 [] [tMv] "s").due = 30000
#guard (estateChargeBy .market "t" (Schedule.flat 4000) {} 325000 [] [tMv] "s").due = 270000
#guard (estateChargeBy .higher "t" (Schedule.flat 4000) {} 325000 [] [{ tMv with assessed := 1200000 }] "s").due = 350000
#guard (estateChargeBy .market "t" (Schedule.flat 4000) {} 325000 [] [{ tMv with assessed := -1 }] "s").due
  = (estateCharge "t" (Schedule.flat 4000) {} 325000 [] [{ tMv with assessed := -1 }] "s").due

end TaxKernel.Global

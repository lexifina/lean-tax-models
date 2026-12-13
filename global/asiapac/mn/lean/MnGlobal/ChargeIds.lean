import TaxKernel.Global.Master

/-!
# MnGlobal.ChargeIds (L057, reviewer D17 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`HouseholdConcepts.runAct`, act `.stackMnIndirect`); the picking rule (the same act, for the income stacked before)
tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MnGlobal.ChargeIds
open TaxKernel.Global

/-- the PIT on indirect employment income stacked on employment taxable income (printed "ХХОАТ шууд бус орлого — …";
made only by act `.stackMnIndirect`) -/
def PitIndirectIncome : ChargeId := ⟨"MnGlobal.PitIndirectIncome"⟩

end MnGlobal.ChargeIds

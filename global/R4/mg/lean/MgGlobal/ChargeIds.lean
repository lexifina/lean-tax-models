import TaxKernel.Global.Master

/-!
# MgGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`, or the CorpRegime record's `chargeId`, which every CIT maker passes on); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MgGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Impôt sur les revenus (personnes morales)" -/
def ImpotSurLesRevenusPersonnesMorales : ChargeId := ⟨"MgGlobal.ImpotSurLesRevenusPersonnesMorales"⟩

end MgGlobal.ChargeIds

import TaxKernel.Global.Master

/-!
# KgGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace KgGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Акциз (вина)" -/
def tax : ChargeId := ⟨"KgGlobal.tax"⟩

/-- the charge printed as "Акциз (водка, ликеро-водочные изделия)" -/
def tax2 : ChargeId := ⟨"KgGlobal.tax2"⟩

/-- the charge printed as "Акциз (пиво)" -/
def tax3 : ChargeId := ⟨"KgGlobal.tax3"⟩

/-- the charge printed as "Акциз (сигареты)" -/
def tax4 : ChargeId := ⟨"KgGlobal.tax4"⟩

end KgGlobal.ChargeIds

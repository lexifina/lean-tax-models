import TaxKernel.Global.Master

/-!
# KrGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace KrGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "법인지방소득세 (local income tax)" -/
def localIncomeTax : ChargeId := ⟨"KrGlobal.localIncomeTax"⟩

/-- L057 (reviewer D16 2026-12-12): the housing property tax, printed "재산세 (주택)" or "재산세 (주택, 1세대 1주택)" (`Property.prop0`,
`Property.oneHomeTax`, kernel K10 `PropertyTax.chargeId`) -/
def HousingPropertyTax : ChargeId := ⟨"KrGlobal.HousingPropertyTax"⟩

end KrGlobal.ChargeIds

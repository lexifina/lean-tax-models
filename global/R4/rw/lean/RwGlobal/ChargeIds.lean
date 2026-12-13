import TaxKernel.Global.Master

/-!
# RwGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace RwGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Withholding tax on listed dividends (5 %)" -/
def WithholdingTaxOnListedDividends5 : ChargeId := ⟨"RwGlobal.WithholdingTaxOnListedDividends5"⟩

/-- the charge printed as "Corporate income tax" -/
def CorporateIncomeTax : ChargeId := ⟨"RwGlobal.CorporateIncomeTax"⟩

end RwGlobal.ChargeIds

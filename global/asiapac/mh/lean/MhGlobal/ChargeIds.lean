import TaxKernel.Global.Master

/-!
# MhGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MhGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Gross revenue tax (Net Profit Tax Act 2025 § 6)" -/
def GrossRevenueTaxNetProfitTaxAct20256 : ChargeId := ⟨"MhGlobal.GrossRevenueTaxNetProfitTaxAct20256"⟩

/-- the charges of the consumption-tax period before 1.10.2026 (Consumption Tax Act 2025 s. 959 (2): rate 0, printed
"(not levied yet)") -/
def ConsumptionTaxBeforeCommencement : ChargeId := ⟨"MhGlobal.ConsumptionTaxBeforeCommencement"⟩

end MhGlobal.ChargeIds

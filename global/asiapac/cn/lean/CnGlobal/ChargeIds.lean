import TaxKernel.Global.Master

/-!
# CnGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace CnGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "企业所得税 (enterprise income tax)" -/
def enterpriseIncomeTax : ChargeId := ⟨"CnGlobal.enterpriseIncomeTax"⟩

/-- the charge printed as "失业保险 (Guangdong employer 0.8%)" -/
def GuangdongEmployer08 : ChargeId := ⟨"CnGlobal.GuangdongEmployer08"⟩

/-- the charge printed as "失业保险 (employer 0.5 %, Beijing)" -/
def employer05Beijing : ChargeId := ⟨"CnGlobal.employer05Beijing"⟩

end CnGlobal.ChargeIds

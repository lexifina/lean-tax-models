import TaxKernel.Global.Master

/-!
# MyGlobal.ChargeIds (L057, reviewer D14 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace MyGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "SOCSO (employer 1.75 %)" -/
def SOCSOEmployer175 : ChargeId := ⟨"MyGlobal.SOCSOEmployer175"⟩

/-- the charge printed as "Income tax on companies" -/
def IncomeTaxOnCompanies : ChargeId := ⟨"MyGlobal.IncomeTaxOnCompanies"⟩

/-- the charge printed as "Income tax on companies (SME)" -/
def IncomeTaxOnCompaniesSme : ChargeId := ⟨"MyGlobal.IncomeTaxOnCompaniesSme"⟩

end MyGlobal.ChargeIds

import TaxKernel.Global.Master

/-!
# PkGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace PkGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Federal excise duty (cigarettes)" -/
def FederalExciseDutyCigarettes : ChargeId := ⟨"PkGlobal.FederalExciseDutyCigarettes"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Income tax on companies" (the `cit` regime's CIT charge, 2025 and,
through `cit26 := { cit co with … }`, 2026; `minimum113Charge` keeps it) -/
def IncomeTaxOnCompanies : ChargeId := ⟨"PkGlobal.IncomeTaxOnCompanies"⟩

end PkGlobal.ChargeIds

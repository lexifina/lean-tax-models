import TaxKernel.Global.Master

/-!
# CoGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace CoGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "ARL premium (employer, class I)" -/
def ARLPremiumEmployerClassI : ChargeId := ⟨"CoGlobal.ARLPremiumEmployerClassI"⟩

/-- the charge printed as "Caja de compensación familiar 4 %" -/
def CajaDeCompensacionFamiliar4 : ChargeId := ⟨"CoGlobal.CajaDeCompensacionFamiliar4"⟩

/-- the charge printed as "Health contribution (employer)" -/
def HealthContributionEmployer : ChargeId := ⟨"CoGlobal.HealthContributionEmployer"⟩

/-- the charge printed as "Pension and health (employer)" -/
def PensionAndHealthEmployer : ChargeId := ⟨"CoGlobal.PensionAndHealthEmployer"⟩

/-- the charge printed as "Pension contribution (employer)" -/
def PensionContributionEmployer : ChargeId := ⟨"CoGlobal.PensionContributionEmployer"⟩

/-- the charge printed as "SENA 2 % and ICBF 3 %" -/
def SENA2AndIcbf3 : ChargeId := ⟨"CoGlobal.SENA2AndIcbf3"⟩

/-- the charge printed as "ARL initial risk-class assessment" -/
def ARLInitialRiskClassAssessment : ChargeId := ⟨"CoGlobal.ARLInitialRiskClassAssessment"⟩

/-- the withholding charge on interest paid abroad, printed "Withholding tax (non-residents)" (`Corporate.wht`, ET art. 408) -/
def WhtInterestNonResidents : ChargeId := ⟨"CoGlobal.WhtInterestNonResidents"⟩

/-- an inheritance charge of the 4300 family (`F1Gifts18.chargeOf`, ET arts. 302-303, 307, 314); its transfer index is in `Charge.transfer` (reviewer D18) -/
def InheritanceTransfer : ChargeId := ⟨"CoGlobal.InheritanceTransfer"⟩

end CoGlobal.ChargeIds

import TaxKernel.Global.Master

/-!
# CmGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace CmGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Centimes additionnels communaux (IS)" -/
def CentimesAdditionnelsCommunauxIs : ChargeId := ⟨"CmGlobal.CentimesAdditionnelsCommunauxIs"⟩

/-- the charge printed as "Impôt sur les sociétés" -/
def ImpotSurLesSocietes : ChargeId := ⟨"CmGlobal.ImpotSurLesSocietes"⟩

/-- the charge printed as `CmGlobal.tsr.name` ("Taxe spéciale sur les revenus (non-résidents)"), CGI art. 225 ter -/
def Tsr : ChargeId := ⟨"CmGlobal.Tsr"⟩

/-- the charge printed as "Centimes additionnels communaux (TSR)", Law 2024/020 art. C83(2) -/
def CacTsr : ChargeId := ⟨"CmGlobal.CacTsr"⟩

end CmGlobal.ChargeIds

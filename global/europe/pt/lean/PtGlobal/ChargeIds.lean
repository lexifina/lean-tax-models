import TaxKernel.Global.Master

/-!
# PtGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace PtGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Derrama estadual" -/
def DerramaEstadual : ChargeId := ⟨"PtGlobal.DerramaEstadual"⟩

/-- the charge printed as "Imposto sobre o Rendimento das Pessoas Coletivas" -/
def ImpostoSobreORendimentoDasPessoasColetiv : ChargeId := ⟨"PtGlobal.ImpostoSobreORendimentoDasPessoasColetiv"⟩

/-- the charge printed as "Imposto do Selo (verba 1.2)" -/
def ImpostoDoSeloVerba12 : ChargeId := ⟨"PtGlobal.ImpostoDoSeloVerba12"⟩

end PtGlobal.ChargeIds

import TaxKernel.Global.Master

/-!
# PtGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace PtGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5200 Imposto único de circulação (categoria A)" -/
def fam5200ImpostoUnicoDeCirculacaoCategoria : FamilyId := ⟨"PtGlobal.fam5200ImpostoUnicoDeCirculacaoCategoria"⟩

/-- the family printed as "5200 Imposto único de circulação (categoria B) (pass 11)" -/
def fam5200ImpostoUnicoDeCirculacaoCategoria2 : FamilyId := ⟨"PtGlobal.fam5200ImpostoUnicoDeCirculacaoCategoria2"⟩

/-- the family printed as "4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2) (reviewer F1)" -/
def fam4300ImpostoDoSeloSobreTransmissoesGra : FamilyId := ⟨"PtGlobal.fam4300ImpostoDoSeloSobreTransmissoesGra"⟩

/-- the family printed as "5111 Imposto sobre o valor acrescentado" -/
def fam5111ImpostoSobreOValorAcrescentado : FamilyId := ⟨"PtGlobal.fam5111ImpostoSobreOValorAcrescentado"⟩

end PtGlobal.FamilyIds

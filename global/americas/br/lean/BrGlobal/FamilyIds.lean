import TaxKernel.Global.Master

/-!
# BrGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BrGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))" -/
def fam2200RatGilratLei8212Art22IiA : FamilyId := ⟨"BrGlobal.fam2200RatGilratLei8212Art22IiA"⟩

/-- the family printed as "4300 ITCMD (São Paulo, optional input)" -/
def fam4300ItcmdSaoPauloOptionalInput : FamilyId := ⟨"BrGlobal.fam4300ItcmdSaoPauloOptionalInput"⟩

/-- the family printed as "4400 ITBI São Paulo" -/
def fam4400ItbiSaoPaulo : FamilyId := ⟨"BrGlobal.fam4400ItbiSaoPaulo"⟩

/-- the family printed as "1200 IRPJ" -/
def fam1200Irpj : FamilyId := ⟨"BrGlobal.fam1200Irpj"⟩

/-- the family printed as "2200 contribuição patronal (Lei 8.212 art. 22 I)" -/
def fam2200ContribuicaoPatronalLei8212Art22I : FamilyId := ⟨"BrGlobal.fam2200ContribuicaoPatronalLei8212Art22I"⟩

/-- the family printed as "3000 salário-educação (Lei 9.424 art. 15)" -/
def fam3000SalarioEducacaoLei9424Art15 : FamilyId := ⟨"BrGlobal.fam3000SalarioEducacaoLei9424Art15"⟩

end BrGlobal.FamilyIds

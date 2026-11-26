namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Haiti (Décret du 29 septembre 2005 sur l'impôt sur le revenu, texte consolidé, DGI) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "Revenus d'un enfant mineur imposés avec ceux du parent",
    statute := "Décret IR 2005 art. 4 al. 2 (chaque personne physique est assujettie à l'impôt sur le revenu en raison tant de ses revenus personnels que de ceux de ses enfants mineurs et autres personnes à charge); al. 3 (déclaration par l'un ou l'autre des conjoints)",
    taxable := fun c _ => if num c "age" < 18 then num c "childEarnings" else 0, acts := [.add "wages" .pit] },
  { key := "childEarnings", who := .child, name := "Impôt propre d'un enfant majeur sur sa rémunération",
    statute := "Décret IR 2005 art. 4 a) (toute personne physique domiciliée en Haïti, en raison de l'ensemble de ses revenus)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childEarnings" else 0, acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "Revenus de capitaux d'un enfant mineur imposés avec ceux du parent",
    statute := "Décret IR 2005 art. 4 al. 2 (revenus des enfants mineurs et autres personnes à charge imposés chez le parent)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Impôt propre d'un enfant majeur sur ses revenus de capitaux",
    statute := "Décret IR 2005 art. 4 a)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childInvestmentIncome" else 0, acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

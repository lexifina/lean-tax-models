namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## TN: Code de l'IRPP et de l'IS (loi 89-114) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Revenus de capitaux de l'enfant à charge imposés au chef de famille",
    statute := "Code de l'IRPP et de l'IS, art. 5 (le chef de famille est imposable à raison de ses revenus et de ceux de ses enfants à charge; imposition distincte des enfants mineurs sur demande, non appliquée), art. 40 II (enfants de moins de 20 ans)",
    taxable := fun c _ => if num c "age" < 20 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Salaire de l'enfant à charge imposé au chef de famille",
    statute := "Code de l'IRPP et de l'IS, art. 5 (le chef de famille est imposable à raison de ses revenus et de ceux de ses enfants à charge; imposition distincte des enfants mineurs sur demande, non appliquée), art. 40 II (enfants de moins de 20 ans)",
    taxable := fun c _ => if num c "age" < 20 then num c "childEarnings" else 0, acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Code de l'IRPP et de l'IS, art. 2, art. 40 II (enfant de 20 ans ou plus: contribuable distinct)",
    taxable := fun c _ => if num c "age" < 20 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Code de l'IRPP et de l'IS, art. 2, art. 40 II (enfant de 20 ans ou plus: contribuable distinct)",
    taxable := fun c _ => if num c "age" < 20 then 0 else num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

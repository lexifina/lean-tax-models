namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## HR: Zakon o porezu na dohodak (NN 115/16) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Zakon o porezu na dohodak arts. 2(1)-(2), 64-65 (individual taxpayer and interest income)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Zakon o porezu na dohodak arts. 2(1)-(2), 20-21 (individual taxpayer and employment income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

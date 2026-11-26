namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## IQ: Income Tax Law No. 113 of 1982 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a child under 18 merged with the father's",
    statute := "Income Tax Law No. 113 of 1982, art. 6 (4) (the income of unmarried children under 18 is merged with the father's income and assessed in his name)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Earnings of a child under 18 merged with the father's",
    statute := "Income Tax Law No. 113 of 1982, art. 6 (4) (the income of unmarried children under 18 is merged with the father's income and assessed in his name)",
    taxable := fun c _ => if num c "age" < 18 then num c "childEarnings" else 0, acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Law No. 113 of 1982, art. 6 (5) (a child of 18 or more is a taxpayer in its own right)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Law No. 113 of 1982, art. 6 (5) (a child of 18 or more is a taxpayer in its own right)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## MT: Income Tax Act, Cap. 123 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a child under a parent's disposition taxed on the parent",
    statute := "Income Tax Act, Cap. 123, art. 51 (3) (income payable to or for the benefit of a child of the disponer under a disposition made during the disponer's life is the disponer's income while the child is unmarried or under 18; art. 51 (5) child)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 123, art. 4 (employment income is the employee's own; art. 51 (3) covers only income under a disposition)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

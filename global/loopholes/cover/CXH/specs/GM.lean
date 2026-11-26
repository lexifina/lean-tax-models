namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## GM: Income and Value Added Tax Act 2012 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income and Value Added Tax Act 2012 (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income and Value Added Tax Act 2012 (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

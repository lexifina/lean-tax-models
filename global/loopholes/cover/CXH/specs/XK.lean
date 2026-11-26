namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## XK: Ligji Nr. 05/L-028 për tatimin në të ardhurat personale -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Ligji Nr. 05/L-028 për tatimin në të ardhurat personale (each individual is taxed on its own income; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Ligji Nr. 05/L-028 për tatimin në të ardhurat personale (employment income is taxed on the employee, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

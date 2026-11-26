namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## TT: Income Tax Act, Chap. 75:01 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor under a parent's disposition taxed on the parent",
    statute := "Income Tax Act, Chap. 75:01, s. 67 (2) (income payable to or for the benefit of a minor under a disposition made by a disponer is the disponer's income during the minority)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Chap. 75:01 (employment income is taxed on the employee, the child included; s. 67 (2) covers only income under a disposition)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act, Chap. 75:01 (after the minority the income is the child's own)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

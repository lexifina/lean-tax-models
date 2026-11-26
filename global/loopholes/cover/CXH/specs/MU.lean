namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## MU: Income Tax Act 1995 (mra.mu, consolidated to the Finance Act 2026) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 1995 (MRA consolidation to the Finance Act 2026): income is charged on the individual who derives it and no provision includes a child's income in a parent's; s. 2 (“child”, for s. 27), s. 27 (a child under 18 is a dependent for the parent's deduction)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 1995 (MRA consolidation to the Finance Act 2026): emoluments are the employee's income, the child included; no provision includes them in a parent's income",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## FJ: Income Tax Act 2015 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 2015 ss. 8, 18, 101, 112, 125 (own property income; CEO may adjust income transfers under s.101 based on purpose and consideration)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 2015 ss. 8, 15(1)(a), 111, 125 (own employment income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

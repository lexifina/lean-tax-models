namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## JO: Income Tax Law No. 34 of 2014 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Law 34/2014 arts. 2, 3(A)(2), 12 (natural person deriving interest; withholding and exemptions in native model)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Law 34/2014 arts. 2, 3(A), 9, 12 (employment income of natural person; dependent relief and spouse election distinct)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

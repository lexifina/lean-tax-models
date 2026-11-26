namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Yemen (Income Tax Law No. 17 of 2010; English text) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Law No. 17 of 2010 art. 8 (B) (income taxes levied on the income realised by resident natural persons), art. 2 (taxpayer: a person subject to tax); no rule attributes a minor's income to a parent",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Law No. 17 of 2010 art. 8 (B) (each resident natural person taxed on the income it realises)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

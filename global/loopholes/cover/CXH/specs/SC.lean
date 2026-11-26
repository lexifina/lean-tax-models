namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## SC: Income and Non-Monetary Benefits Tax Act, 2010 (Act 10 of 2010, Cap. 273) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income and Non-Monetary Benefits Tax Act, 2010 (Act 10 of 2010, Cap. 273) s. 4 (personal passive interest outside a business is not subject to emoluments tax; no rule attributes a minor's income to the parents)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on emoluments",
    statute := "Income and Non-Monetary Benefits Tax Act, 2010 (Act 10 of 2010, Cap. 273) ss. 4, 5, 13, First Schedule (final withholding tax on emoluments of an employed person, the child included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

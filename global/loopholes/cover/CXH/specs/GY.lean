namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## GY: Income Tax Act, Cap. 81:01 (Laws of Guyana, L.R.O. 1/2012, mola.gov.gy) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income from property transferred to a minor taxed on the transferor",
    statute := "Income Tax Act, Cap. 81:01, s. 75 (1) (a person who transfers property to a minor, directly, indirectly, through a trust or by other means, is taxed on its income during the minority as if the transfer had not been made, and after the minority as well unless the Commissioner-General is satisfied as to the purpose of the transfer; that finding is not an input here)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 81:01 (employment income is the employee's, the child included; s. 75 covers only income from transferred property)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

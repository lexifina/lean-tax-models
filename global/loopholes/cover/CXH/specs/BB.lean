namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## BB: Income Tax Act, Cap. 73 (L.R.O. 2007, bra.gov.bb) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income from property transferred to a minor taxed on the transferor",
    statute := "Income Tax Act, Cap. 73, s. 25 (where a person transfers property, directly or indirectly, so that a minor is beneficially entitled to its income, that income is included in the transferor's assessable income for each income year until the minor is of full age or dies, and in no other person's); Minors Act, Cap. 215 (full age eighteen)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 73 (employment income is the employee's, the child included; s. 25 covers only income from transferred property)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act, Cap. 73, s. 25 (from the year the child is of full age the income is the child's own)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

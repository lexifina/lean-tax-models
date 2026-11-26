namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Sudan (Income Tax Act 1986 as amended; Ministry of Justice English text) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "Income of a minor taxed as part of the parent's income",
    statute := "Income Tax Act 1986 s. 13 (1)-(2) (the income of minor sons and daughters, under eighteen, is subject to tax as part of the income of the parent, except pension and inheritance)",
    taxable := fun c _ => if num c "age" < 18 then num c "childEarnings" else 0, acts := [.add "wages" .pit] },
  { key := "childEarnings", who := .child, name := "The adult child's own tax on earnings",
    statute := "Income Tax Act 1986 s. 13 (1) (tax levied upon the total income of the individual); s. 13 (2) (minor: under eighteen)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childEarnings" else 0, acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "Investment income of a minor taxed as part of the parent's income",
    statute := "Income Tax Act 1986 s. 13 (1)-(2) (income of minor sons and daughters taxed as part of the parent's income)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The adult child's own tax on investment income",
    statute := "Income Tax Act 1986 s. 13 (1)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childInvestmentIncome" else 0, acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

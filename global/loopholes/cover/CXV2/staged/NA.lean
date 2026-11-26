namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## NA: Income Tax Act 24 of 1981 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child from a parent's donation taxed on the parent",
    statute := "Income Tax Act 24 of 1981, s. 12 (3) (income received by or accrued to a minor child by reason of a donation, settlement or other disposition made by the parent is deemed received by the parent)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 24 of 1981, s. 5 (normal tax on each person's taxable income; s. 12 (3) covers only income from a parent's donation)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 24 of 1981, s. 5 (a child of 18 or more is taxed on its own income)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

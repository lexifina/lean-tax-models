namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## BD: Income Tax Act 2023 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a dependent minor child included in the parent's total income",
    statute := "Income Tax Act 2023, s. 31 (1) (b) (the income of a minor child dependent on the person is included in the person's total income unless the child is assessed separately)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "Earnings of a dependent minor child included in the parent's total income",
    statute := "Income Tax Act 2023, s. 31 (1) (b) (the income of a minor child dependent on the person is included in the person's total income unless the child is assessed separately)",
    taxable := fun c _ => if num c "age" < 18 then num c "childEarnings" else 0, acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 2023, s. 31 (1) (b) (a child of 18 or more is not a minor child)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 2023, s. 31 (1) (b) (a child of 18 or more is not a minor child)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

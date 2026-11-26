namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## GD: Income Tax Act, Cap. 149 (laws.gov.gd) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor under a disposition taxed on the disponer",
    statute := "Income Tax Act, Cap. 149, s. 14 (1) (income accrued to a minor child by reason of a disposition made by any disponor, related or not, is deemed to have accrued to the disponor during the minority or until the disponor's prior death), (2) (only income accrued before the child ceases to be a minor); s. 2 (“minor”: an individual under eighteen; “disposition”: a settlement, trust, agreement, arrangement or gift without consideration in money's worth, testamentary dispositions excepted)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 149, s. 12 (each person's chargeable income is charged in that person's name; s. 14 covers only income under a disposition)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act, Cap. 149, s. 12 (after the minority the income is the child's own)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

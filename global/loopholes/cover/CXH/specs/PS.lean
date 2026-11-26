namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Palestine (قرار بقانون رقم (8) لسنة 2011م بشأن ضريبة الدخل) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "قرار بقانون رقم (8) لسنة 2011 بشأن ضريبة الدخل، المادة (3) (all income realised by any person from any source is taxable) and المادة (6) (the tax on the person's total income); no rule attributes a minor's income to a parent",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "قرار بقانون رقم (8) لسنة 2011 بشأن ضريبة الدخل، المادة (3) and المادة (6) (each person taxed on its own income from any source)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

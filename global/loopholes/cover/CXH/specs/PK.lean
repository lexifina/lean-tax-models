namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## PK: Income Tax Ordinance 2001 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child from an asset a parent transferred taxed on the parent",
    statute := "Income Tax Ordinance 2001, s. 90 (4) (income from an asset transferred without adequate consideration to the person's minor child is the transferor's income), s. 2 (minor child: under 18)",
    taxable := fun _ _ => 0, acts := [.add "interest" .pit] /- Parent attribution is computed once by the native income model. -/ },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Ordinance 2001, s. 12 (salary taxed on the employee; s. 91 attributes only a minor child's business income to the parent)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Ordinance 2001, s. 2 (a child of 18 or more is not a minor child; taxed on its own income)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

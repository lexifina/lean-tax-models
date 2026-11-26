namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## LC: Income Tax Act, Cap. 15.02 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child under a parent's disposition taxed on the parent",
    statute := "Income Tax Act, Cap. 15.02, s. 14 (minor children: dispositions to; income from a parent's disposition to an unmarried minor child is the parent's; section text not reachable, heading per the official table of contents)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act, Cap. 15.02, s. 12 (each person chargeable on its own income; s. 14 covers only dispositions)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act, Cap. 15.02, s. 12 (a child of 18 or more is chargeable on its own income)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

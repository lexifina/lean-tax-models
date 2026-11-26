namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## SB: Income Tax Act (Cap. 123, Reprint as at 5 February 2024); SINPF Act (Cap. 109) -/

def sbParentJob (c : Json) : Bool := flag c "childEmployedByParent" && num c "age" < 18

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act (Cap. 123) ss. 3, 8 (a), 36B (1) (each person's income is assessed separately; 10 % tax deducted at source from resident interest)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Dependent child's income from a parent's business",
    statute := "Income Tax Act (Cap. 123) ss. 18 (1), 48A (income of a dependent child from employment or services rendered to a parent or a business or company owned, operated or controlled by the parent is deemed to be the parent's income); SINPF Act (Cap. 109) s. 13",
    taxable := fun c _ => if sbParentJob c then num c "childEarnings" else 0,
    acts := [.sub "selfEmployment" .pit, .add "wages" .income] },
  { key := "childEarnings", who := .child, name := "The child's own tax and NPF contributions on earnings",
    statute := "Income Tax Act (Cap. 123) ss. 3, 5, 28, 32, 48A; SINPF Act (Cap. 109) s. 13, Second Schedule",
    taxable := fun c _ => if sbParentJob c then 0 else num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

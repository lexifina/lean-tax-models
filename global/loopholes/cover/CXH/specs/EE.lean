namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## EE: Tulumaksuseadus (Income Tax Act) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Tulumaksuseadus § 2(1), § 6(1), § 17(1), § 44(1) (natural-person taxpayer and own interest income)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Tulumaksuseadus § 2(1), § 6(1), § 13(1), § 44(1) (natural-person taxpayer and own employment income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

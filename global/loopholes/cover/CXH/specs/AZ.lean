namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## AZ: Tax Code of the Republic of Azerbaijan, ch. 8 (income tax) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Tax Code arts. 95, 96, 123 (natural-person taxpayer, own interest withholding; exemptions and instrument classification remain in native model)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Tax Code arts. 95-98 (natural-person taxpayer and employment income; sector and dated rates remain in native model)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

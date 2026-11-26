namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## AM: Tax Code of the Republic of Armenia (2016), income tax chapter -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Tax Code arts. 140(1), 141(1), 150(5)-(5.1); arts. 53-54 (minor taxpayer represented by parent/guardian; bank-deposit interest 10%)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Tax Code arts. 140(1), 141(1), 144(1)(1), 150(1); arts. 53-54 (minor taxpayer represented by parent/guardian; ordinary salary 20%)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

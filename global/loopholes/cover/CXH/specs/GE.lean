namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Georgia (Tax Code of Georgia 2010; matsne.gov.ge) -/

def geSmall (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≤ 500000

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Income tax on business income of an individual entrepreneur",
    statute := "Tax Code arts. 80(1), 81(1) (ordinary taxable income: gross income less deductions, 20 %); arts. 89(2)-(3), 90(2) (small-business status and monthly threshold rules)",
    taxable := fun a _ => if geSmall a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Small business status: 1 % of gross income",
    statute := "Tax Code arts. 88-90 (small business status for gross income up to GEL 500,000; income tax 1 % of gross income)",
    taxable := fun a _ => if geSmall a then num a "businessRevenue" else 0, acts := [.flat "Income tax (small business, 1 %)" 100] },
  { key := "childEarnings", who := .child, name := "The child's own income tax",
    statute := "Tax Code arts. 79(a), 80(1), 81(1), 101 (resident natural person and salary income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

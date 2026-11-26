namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Israel (Income Tax Ordinance [New Version] 5721-1961; gov.il) -/

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Severance pay above the exempt ceiling",
    statute := "Income Tax Ordinance s. 9 (7a) (severance pay on termination exempt up to 13,750 ILS for each year of service), s. 2 (2)",
    taxable := fun a _ => pos (num a "terminationPayment" - 13750 * num a "serviceYears"), acts := [.add "wages" .pit] },
  { key := "employeeShareBenefit", who := .adult, name := "Employee shares and options",
    statute := "Income Tax Ordinance s. 102 (b) (2) (capital gains track through a trustee: 25 % on the gain), s. 102 (b) (1) (income track: employment income; s. 102 (b) (3) divides listed-share gains between employment income and capital gain), s. 2 (2)",
    taxable := fun a _ => if flag a "employeeShareScheme" then 0 else num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "employeeShareBenefit", who := .adult, name := "Tax on the capital gains track of section 102",
    statute := "Income Tax Ordinance s. 102 (b) (2) (25 % on the gain from shares held by a trustee for 24 months)",
    taxable := fun a _ => if flag a "employeeShareScheme" then num a "employeeShareBenefit" else 0, acts := [.flat "Tax on section 102 capital gains track" 2500] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Income Tax Ordinance s. 2 (2), s. 121",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

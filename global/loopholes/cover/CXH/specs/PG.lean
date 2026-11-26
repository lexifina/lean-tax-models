namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## PG: Income Tax Act 1959 (for 2025); Income Tax Act 2025 (No. 11 of 2025, from 1 January 2026) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 1959 ss. 11, 128-136, 186-187 (each individual is taxed separately; 15 % withholding tax on resident interest)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own salary or wages tax",
    statute := "Income Tax Act 1959 ss. 11, 65E; Income Tax (Salary or Wages Tax) (Rates) Act 1979 Sch. 1 Part 7 Table 1",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 2025 (No. 11 of 2025) ss. 11, 55, 130, 151 (3), 161 (1) (d), Schedule 1 (an individual is a separate taxpayer; 15 % final withholding tax on resident interest)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own salary and wages tax",
    statute := "Income Tax Act 2025 (No. 11 of 2025) ss. 13, 19, 55, 149, 161 (1) (a), Schedule 1 Part I cl. (1), (3)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

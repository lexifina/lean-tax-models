namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## BW: Income Tax Act, Cap. 52:01 -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act Cap.52:01 ss.12-15 (2025: settled minor income attributed to settlor); Income Tax Act13/2026 ss.116,143-144 (new Act effective1 July2026; individual income and transfer adjustment)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act Cap.52:01 ss.12,32 (own employment income); Income Tax Act13/2026 ss.9,16,143-144 (effective1 July2026; native dated rates require review)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

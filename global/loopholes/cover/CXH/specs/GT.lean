namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## GT: Decreto 10-2012, Ley de Actualización Tributaria, Libro I -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Decreto 10-2012 arts. 83-85, 92 (resident beneficial owner of capital income; ordinary interest, not dividend distributions)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Decreto 10-2012 arts. 68-71 (resident individual deriving dependent employment income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

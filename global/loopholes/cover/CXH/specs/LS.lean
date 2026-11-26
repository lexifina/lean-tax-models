namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## LS: Income Tax Act 1993 (Revenue Services Lesotho consolidation to 1 April 2012, rsl.org.ls) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Tax on the chargeable property income of a resident minor",
    statute := "Income Tax Act 1993, s. 9 (2) and Fourth Schedule item 1 (40 % on the chargeable property income of a resident minor), s. 14 (property income less its deductions), s. 73 (2) (a) (personal credit up to M400 against that tax); s. 3 (“minor”: under 18 at the end of the year); s. 74 (income splitting adjusted by the Commissioner General, not an input here)",
    taxable := fun c _ => if num c "age" < 18 then pos (num c "childInvestmentIncome" - 1000) else 0, acts := [.flat "Income tax on a minor's chargeable property income (40 %)" 4000] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 1993, s. 9 (1) (Second Schedule rates on a resident individual's chargeable income), s. 73 (2) (b) (a minor's personal credit against tax on other chargeable income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on investment income",
    statute := "Income Tax Act 1993, s. 9 (1), s. 73 (1) (an individual of 18 or more is taxed at the Second Schedule rates)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

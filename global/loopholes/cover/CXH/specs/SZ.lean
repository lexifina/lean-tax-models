namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## SZ: Income Tax Order, 1975 (King's Order-in-Council No. 21 of 1975, as amended) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child from a parent's donation",
    statute := "Income Tax Order, 1975 s. 11 (3), Third Schedule Part I para. 1 (f) (income received by or accrued to or accumulated for a minor child by reason of a donation, settlement or other disposition by the parent is deemed to have been received by the parent)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Tax of an adult child on investment income",
    statute := "Income Tax Order, 1975 s. 6, Third Schedule Part I para. 1 (f) (an adult child is taxed on their own return)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax and ENPF contributions on remuneration",
    statute := "Income Tax Order, 1975 ss. 6, 7, Third Schedule; Eswatini National Provident Fund Order, 1974 ss. 14-15, Legal Notice No. 5 of 2025",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

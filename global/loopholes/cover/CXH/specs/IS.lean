namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Iceland (lög um tekjuskatt nr. 90/2003; althingi.is, lagasafn) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "Tekjuskattur barns innan 16 ára á launatekjur (4 %)",
    statute := "Lög um tekjuskatt nr. 90/2003, 6. gr. og 64. gr. 2. mgr. (launatekjur barns innan 16 ára skattlagðar sérstaklega hjá því), 66. gr. (4 % af tekjum umfram 180.000 kr., án persónuafsláttar); útsvar barna not modelled",
    taxable := fun c _ => if num c "age" < 16 then pos (num c "childEarnings" - 180000) else 0,
    acts := [.flat "Tekjuskattur barns (4 %)" 400] },
  { key := "childEarnings", who := .child, name := "Eigin skattur barns 16 ára eða eldra",
    statute := "Lög um tekjuskatt nr. 90/2003, 1. gr. og 6. gr. (barn 16 ára eða eldra er sjálfstæður skattaðili)",
    taxable := fun c _ => if num c "age" ≥ 16 then num c "childEarnings" else 0, acts := [.own "wages"] },
  { key := "childInvestmentIncome", who := .child, name := "Fjármagnstekjur barns innan 16 ára taldar með tekjum foreldris",
    statute := "Lög um tekjuskatt nr. 90/2003, 6. gr. (barn innan 16 ára á framfæri foreldra er ekki sjálfstæður skattaðili), 64. gr. 1. mgr. (tekjur barnsins teljast með tekjum þess foreldris sem hærri hefur tekjur)",
    taxable := fun c _ => if num c "age" < 16 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Eigin skattur barns 16 ára eða eldra á fjármagnstekjur",
    statute := "Lög um tekjuskatt nr. 90/2003, 1. gr. og 6. gr. (barn 16 ára eða eldra er sjálfstæður skattaðili)",
    taxable := fun c _ => if num c "age" ≥ 16 then num c "childInvestmentIncome" else 0, acts := [.own "interest"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

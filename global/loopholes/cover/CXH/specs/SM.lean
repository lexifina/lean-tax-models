namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## San Marino (Legge 16 dicembre 2013 n. 166, imposta generale sui redditi; testo coordinato) -/

def rules25 : List Rule := [
  { key := "childInvestmentIncome", who := .child, name := "Redditi del figlio minore imputati al genitore",
    statute := "Legge 16 dicembre 2013 n. 166, art. 12 comma 3 lettera a) (concorrono a formare il reddito del contribuente i redditi, esclusi quelli di lavoro, dei figli minori conviventi); art. 16 comma 2 (dichiarazione unica)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Imposta propria del figlio maggiorenne sui redditi di capitale",
    statute := "Legge 16 dicembre 2013 n. 166, art. 12 comma 3 lettera a) (solo i figli minori)",
    taxable := fun c _ => if num c "age" ≥ 18 then num c "childInvestmentIncome" else 0, acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Imposta propria del figlio sui redditi di lavoro",
    statute := "Legge 16 dicembre 2013 n. 166, art. 12 comma 3 lettera a) (i redditi di lavoro dei figli minori sono redditi propri, non imputati al genitore)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

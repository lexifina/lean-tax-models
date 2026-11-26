namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Romania (Legea 227/2015 privind Codul fiscal, Titlul IV; HG nr. 1/2016 Normele metodologice) -/

def rules25 : List Rule := [
  { key := "companyCarListPrice", who := .adult, name := "Avantaj din folosirea în scop personal a vehiculului pus la dispoziție de angajator",
    statute := "Codul fiscal art. 76 alin. (3) lit. a); HG nr. 1/2016 Normele metodologice Titlul IV pct. 12 alin. (5) lit. a) (1,7 % din valoarea de intrare a vehiculului pentru fiecare lună = 20,4 % anual); Codul fiscal art. 139 alin. (1), art. 157 alin. (1), art. 220^4 alin. (1)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 2040, acts := [.add "wages" .income] },
  { key := "childInvestmentIncome", who := .child, name := "Impozitul copilului pe dobânzi",
    statute := "Codul fiscal art. 59 alin. (1) lit. a) (contribuabili), art. 91 lit. b), art. 97 alin. (1) (impozit final de 10 % prin reținere la sursă pe veniturile din dobânzi)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Impozitul și contribuțiile copilului pe salariu",
    statute := "Codul fiscal art. 59 alin. (1) lit. a), art. 76, art. 78, art. 139, art. 157",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

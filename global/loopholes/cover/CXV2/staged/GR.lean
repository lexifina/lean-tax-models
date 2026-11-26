namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Greece (Κώδικας Φορολογίας Εισοδήματος, ν. 4172/2013; aade.gr) -/

/-- ν. 4172/2013 άρθρο 13 παρ. 2: ποσοστό της λιανικής τιμής προ φόρων ανά κλίμακα τιμής; αυτοκίνητα μηδενικών ή χαμηλών
εκπομπών (έως 50 g/km) με τιμή έως 40 000 EUR εξαιρούνται. -/
def grCar (a : Json) : Int :=
  let p := num a "companyCarListPrice"
  if (str a "carFuelType" == "electric" || (has a "carCo2" && num a "carCo2" ≤ 50)) && p ≤ 40000 then 0 else
  let r := if p ≤ 12000 then 400 else if p ≤ 16000 then 600 else if p ≤ 20000 then 800 else if p ≤ 25000 then 1200
    else if p ≤ 30000 then 1400 else if p ≤ 35000 then 1600 else if p ≤ 40000 then 1800 else 2000
  bp p r

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Φόρος αποζημίωσης απόλυσης (αυτοτελής φορολόγηση)",
    statute := "ν. 4172/2013 άρθρο 15 παρ. 2 (αποζημίωση απόλυσης: 0 % έως 60 000 EUR, 10 % έως 100 000, 20 % έως 150 000, 30 % πάνω από 150 000)",
    taxable := fun a _ => num a "terminationPayment",
    acts := [.scale "Φόρος αποζημίωσης απόλυσης" [(0, 0), (60000, 1000), (100000, 2000), (150000, 3000)] 10000] },
  { key := "companyCarListPrice", who := .adult, name := "Παροχή σε είδος: εταιρικό αυτοκίνητο",
    statute := "ν. 4172/2013 άρθρο 13 παρ. 2 (ετήσια αξία: 4 % έως 20 % της λιανικής τιμής προ φόρων κατά κλίμακα τιμής; εξαίρεση οχημάτων μηδενικών ή χαμηλών εκπομπών έως 40 000 EUR)",
    taxable := fun a _ => grCar a, acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Τόκοι ανήλικου τέκνου στο εισόδημα του γονέα",
    statute := "ν. 4172/2013 άρθρο 11 παρ. 4 (το εισόδημα των ανήλικων τέκνων προστίθεται στα εισοδήματα του γονέα που ασκεί τη γονική μέριμνα), άρθρο 40 (15 % επί τόκων)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Φόρος του ενήλικου τέκνου επί τόκων",
    statute := "ν. 4172/2013 άρθρο 3, άρθρο 40 (το ενήλικο τέκνο φορολογείται το ίδιο)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Φόρος του τέκνου επί μισθωτών εισοδημάτων",
    statute := "ν. 4172/2013 άρθρο 11 παρ. 4 α) (το εισόδημα του ανηλίκου από εργασιακή σχέση φορολογείται στο ίδιο), άρθρο 12",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

-- statutory values checked against the printed tables
#guard grCar (Json.mkObj [("companyCarListPrice", toJson (30000 : Int))]) == 4200

end __NS__

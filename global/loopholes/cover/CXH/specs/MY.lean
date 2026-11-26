namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Malaysia (Income Tax Act 1967; Public Ruling No. 11/2019 Benefits in Kind; hasil.gov.my) -/

/-- Public Ruling 11/2019 para. 6.2: prescribed annual value of a car by its cost when new. -/
def myCar (p : Int) : Int :=
  if p ≤ 50000 then 1200 else if p ≤ 75000 then 2400 else if p ≤ 100000 then 3600 else if p ≤ 150000 then 5000
  else if p ≤ 200000 then 7000 else if p ≤ 250000 then 9000 else if p ≤ 350000 then 15000 else if p ≤ 500000 then 21250 else 25000

def rules25 : List Rule := [
  { key := "tuitionPaid", who := .household, name := "Relief for education fees (self)",
    statute := "Income Tax Act 1967 s. 46 (1) (f) (fees for courses at a recognised institution for the taxpayer, up to RM 7,000); deducted from total income of every source (s. 5 (1), s. 4 (d) rent)",
    taxable := fun h _ => min (num h "tuitionPaid") 7000, acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent"] },
  { key := "companyCarListPrice", who := .adult, name := "Benefit in kind: motorcar",
    statute := "Income Tax Act 1967 s. 13 (1) (b), s. 32 (1) (benefits in kind are gross employment income); Public Ruling 11/2019 (prescribed value by the cost of the car when new)",
    taxable := fun a _ => myCar (num a "companyCarListPrice"), acts := [.add "wages" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Living accommodation provided by the employer",
    statute := "Income Tax Act 1967 s. 13 (1) (c), s. 32 (2) (a) (the lower of the defined value and 30 % of the gross income under s. 13 (1) (a))",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 3000), acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on interest",
    statute := "Income Tax Act 1967 s. 4 (c), s. 127 (3A); Income Tax (Exemption) (No. 7) Order 2008 [P.U. (A) 351/2008] (interest from licensed banks paid to individuals exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Income Tax Act 1967 s. 4 (b), s. 13",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

-- statutory values checked against the printed tables
#guard myCar 120000 == 5000

end __NS__

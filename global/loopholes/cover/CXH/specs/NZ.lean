namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## New Zealand (Income Tax Act 2007; legislation.govt.nz) -/

/-- s. RD 68: ESCT rate by the employee's salary and contributions of the prior year. -/
def nzEsct (a : Json) : Int :=
  let x := num a "employerPensionContribution"
  let base := num a "wages" + x
  let r := if base ≤ 18720 then 1050 else if base ≤ 64200 then 1750 else if base ≤ 93720 then 3000 else if base ≤ 216000 then 3300 else 3900
  bp x r

def rules25 : List Rule := [
  { key := "farmIncome", who := .adult, name := "Income from a farming business",
    statute := "Income Tax Act 2007 s. CB 1 (business income), s. DA 1 (deductions); income equalisation scheme (Part EH) not applied",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },
  { key := "terminationPayment", who := .adult, name := "Income tax on a redundancy or termination payment",
    statute := "Income Tax Act 2007 s. CE 1 (1) (employment income includes a payment for leaving employment)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Employer's superannuation contribution tax",
    statute := "Income Tax Act 2007 ss. RD 65-RD 68 (ESCT at 10.5 %, 17.5 %, 30 %, 33 % or 39 % by the employee's salary and contributions)",
    taxable := fun a _ => nzEsct a, acts := [.flat "Employer's superannuation contribution tax" 10000] },
  { key := "companyCarListPrice", who := .adult, name := "Fringe benefit tax: motor vehicle",
    statute := "Income Tax Act 2007 s. CX 6, s. RD 50 (20 % of the cost price a year), Sch. 1 Part C (single rate 63.93 %)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 2000, acts := [.levy .pit .employer .central "Fringe benefit tax (motor vehicle)" 6393] },
  { key := "employeeShareBenefit", who := .adult, name := "Benefit under an employee share scheme",
    statute := "Income Tax Act 2007 ss. CE 2, CE 7B (value at the share scheme taxing date less the amount paid)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Interest on a home loan",
    statute := "Income Tax Act 2007 s. DA 2 (1) (private or domestic expenditure not deductible)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [] },
  { key := "investmentLoanInterest", who := .household, name := "Interest on money borrowed to derive income",
    statute := "Income Tax Act 2007 s. DB 6, DB 7 (interest deductible); subpart DH (residential rental interest, 100 % from 1 April 2025); deducted from income of every kind (s. BC 4: net income is assessable income less deductions); dividends not used as a base here (imputation credits, subpart LE)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on interest",
    statute := "Income Tax Act 2007 s. BB 1, BC 1 (income of each person, the child included)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on earnings",
    statute := "Income Tax Act 2007 s. CE 1, BC 1",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Accommodation provided by the employer",
    statute := "Income Tax Act 2007 s. CE 1 (1) (b) and s. CE 5 (market rental value of accommodation is employment income)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

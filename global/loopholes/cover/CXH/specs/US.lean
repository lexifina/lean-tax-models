namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## United States (federal; uscode.house.gov, ecfr.gov, Rev. Proc. 2024-40, Rev. Proc. 2025-32, P.L. 119-21) -/

/-- Treas. Reg. § 1.61-21 (d) (2) (iii): annual lease value table by the car's fair market value. -/
def usAlv (fmv : Int) : Int :=
  if fmv < 26000 then 600 + 250 * (pos fmv / 1000)
  else if fmv < 60000 then 7250 + 500 * ((fmv - 26000) / 2000)
  else fmv / 4 + 500

/-- 26 U.S.C. § 163 (h) (3) (F) (i) (II); P.L. 119-21 § 70108: interest on acquisition indebtedness up to $750,000. -/
def usQri (interest balance : Int) : Int :=
  let i := pos interest
  let b := pos balance
  if b > 750000 then i * 750000 / b else i

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Net profit from business (Schedule C)",
    statute := "26 U.S.C. §§ 61 (a) (2), 162 (a) (gross income from business less ordinary and necessary expenses), § 1402 (a) (self-employment income)",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .income] },
  { key := "terminationPayment", who := .adult, name := "Income tax and FICA on severance pay",
    statute := "26 U.S.C. §§ 61 (a) (1), 3121 (a), 3401 (a) (severance pay is wages for income tax and FICA)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .income] },
  { key := "retirementLumpSum", who := .adult, name := "Distribution from a retirement account",
    statute := "26 U.S.C. §§ 402 (a), 408 (d) (1) (distributions are income when received), § 72 (t) (additional tax before age 59 1/2)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.alias "iraDistributions"] },
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to a defined contribution plan",
    statute := "26 U.S.C. §§ 402 (a), 3121 (a) (5) (employer contributions to a qualified plan are not wages), § 415 (c) (annual additions limit)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.alias "employerPlanContributions"] },
  { key := "companyCarListPrice", who := .adult, name := "Personal use of an employer-provided automobile",
    statute := "26 U.S.C. §§ 61 (a) (1), 3121 (a); Treas. Reg. § 1.61-21 (d) (annual lease value by fair market value; fuel not included)",
    taxable := fun a _ => usAlv (num a "companyCarListPrice"), acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "Property transferred in connection with services",
    statute := "26 U.S.C. § 83 (a) (value less amount paid is wages when the property vests or the option is exercised), § 3121 (a); §§ 421 (a), 422 (incentive stock options: no income at exercise)",
    taxable := fun a _ => if flag a "employeeShareScheme" then 0 else num a "employeeShareBenefit", acts := [.add "wages" .income] },
  { key := "farmIncome", who := .adult, name := "Income tax and self-employment tax on farm profit",
    statute := "26 U.S.C. §§ 61, 162, 1402 (a) (net farm profit is self-employment income, Schedule F)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Qualified residence interest",
    statute := "26 U.S.C. § 163 (h) (2) (D), (3) (F) (i) (II); P.L. 119-21 § 70108 (interest on acquisition indebtedness of the principal residence up to $750,000, itemized)",
    taxable := fun h _ => usQri (num h "homeLoanInterest") (num h "homeLoanBalance"), acts := [.alias "mortgageInterest"] },
  { key := "investmentLoanInterest", who := .household, name := "Investment interest",
    statute := "26 U.S.C. § 163 (d) (deductible up to net investment income, the rest carried forward)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.alias "investmentInterestPaid"] },
  { key := "tuitionPaid", who := .household, name := "Education credits",
    statute := "26 U.S.C. § 25A (American opportunity and lifetime learning credits on qualified tuition)",
    taxable := fun h _ => num h "tuitionPaid", acts := [.alias "ownQualifiedTuition"] },
  { key := "childInvestmentIncome", who := .child, name := "Unearned income of a child up to twice the threshold",
    statute := "26 U.S.C. § 63 (c) (5) (dependant's standard deduction $1,350 against unearned income), § 1 (g) (4) (the next $1,350 at the child's rate); Rev. Proc. 2024-40 § 3.02, Rev. Proc. 2025-32 § 2.02",
    taxable := fun c _ => if num c "age" < 19 then min (num c "childInvestmentIncome") 2700 else 0,
    acts := [.scale "Income tax of the child on unearned income" [(0, 0), (1350, 1000), (2700, 0)] 10000] },
  { key := "childInvestmentIncome", who := .child, name := "Unearned income of a child taxed at the parent's rate",
    statute := "26 U.S.C. § 1 (g) (net unearned income of a child under 19 above $2,700 taxed at the parent's rate)",
    taxable := fun c _ => if num c "age" < 19 then pos (num c "childInvestmentIncome" - 2700) else 0,
    acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Income tax of an adult child on investment income",
    statute := "26 U.S.C. §§ 1, 61 (a) (4) (an adult child is taxed on their own return)",
    taxable := fun c _ => if num c "age" < 19 then 0 else num c "childInvestmentIncome",
    acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own income tax and FICA on earnings",
    statute := "26 U.S.C. §§ 1, 63 (c) (5) (dependant's standard deduction: earned income plus $450), § 3101",
    taxable := fun c _ => if flag c "childEmployedByParent" && num c "age" < 18 then 0 else num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "The child's own income tax on wages from a parent",
    statute := "26 U.S.C. § 63 (c) (5); § 3121 (b) (3) (A) (services of a child under 18 for a parent are not employment for FICA)",
    taxable := fun c _ => if flag c "childEmployedByParent" && num c "age" < 18 then num c "childEarnings" else 0, acts := [.ownPit "wages"] },
  { key := "childEarnings", who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "26 U.S.C. § 162 (a) (1) (reasonable compensation for services actually rendered), § 1402 (a)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .income] },
  { key := "employerHousingValue", who := .adult, name := "Lodging provided by the employer",
    statute := "26 U.S.C. § 61 (a) (1), Treas. Reg. § 1.61-21 (b) (fair market value is wages), § 3121 (a); § 119 (lodging on the business premises as a condition of employment excluded, not applied)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in a Roth IRA, drawn as a qualified distribution (interest)",
    statute := "26 U.S.C. § 408A (d) (1) (a qualified distribution from a Roth IRA is not includible in gross income), (d) (2) (B) (not within the 5-taxable-year period from the first contribution)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "interest")), acts := [.add "interest" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in a Roth IRA, drawn as a qualified distribution (dividends)",
    statute := "26 U.S.C. § 408A (d) (1) (a qualified distribution from a Roth IRA is not includible in gross income), (d) (2) (B) (not within the 5-taxable-year period from the first contribution)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome" - pos (num h "interest"))) (pos (num h "dividends")), acts := [.add "dividends" .income] },
  { key := "taxFavouredAccountContribution", who := .adult, name := "Individual contribution to a health savings account",
    statute := "26 U.S.C. § 223(a), (b) (own cash contribution of an eligible individual deductible within monthly limits); IRS Publication 969 (2025)",
    taxable := fun a _ => pos (num a "taxFavouredAccountContribution"), acts := [.copy "hsaContributions"] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Sale to a related person",
    statute := "26 U.S.C. § 267 (a) (1), (b) (no loss allowed on a sale to a related person; the price is kept)",
    rw := connectedRw (-1) true },
  { key := "acquiredBy", name := "Basis of property acquired by gift, from a decedent or from a spouse",
    statute := "26 U.S.C. § 1014 (a) (fair market value at death), § 1015 (a) (gift: the donor's basis), § 1041 (b) (spouse: the transferor's basis)",
    rw := basisRw false true false },
  { key := "donatedToCharity", name := "Contribution of appreciated property to a charity",
    statute := "26 U.S.C. § 170 (a), (e) (1) (A), § 1222 (3) (fair market value deducted for property held more than 1 year, limited to basis otherwise; the gift realises no gain), § 170 (b) (1) (C); P.L. 119-21 § 70425 (0.5 % AGI floor from 2026)",
    rw := fun d => charityRw true (!has d "heldMonths" || num d "heldMonths" > 12) d } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
#guard usAlv 40000 == 10750
#guard usAlv 25500 == 6850
#guard usAlv 80000 == 20500
#guard usQri 60000 1500000 == 30000
#guard usQri 8000 250000 == 8000

end __NS__

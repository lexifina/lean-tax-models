namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Canada (Income Tax Act, R.S.C. 1985 c. 1 (5th Supp.); laws-lois.justice.gc.ca) -/

def inCite (y26 : Bool) (a b : String) : String := if y26 then b else a

def caRules (y26 : Bool) : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Business income",
    statute := "ITA ss. 9 (income from a business is its profit), 18 (1) (a); CPP Act s. 13 (self-employed earnings)",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .income] },
  { key := "terminationPayment", who := .adult, name := "Retiring allowance",
    statute := "ITA ss. 56 (1) (a) (ii), 248 (1) retiring allowance (included in income; not pensionable or insurable earnings)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .pit] },
  { key := "retirementLumpSum", who := .adult, name := "RRSP withdrawal",
    statute := "ITA s. 146 (8) (amounts received out of an RRSP are income)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.alias "rrspWithdrawal"] },
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to a registered pension plan",
    statute := "ITA s. 6 (1) (a) (i) (employer contributions to a registered pension plan are not a taxable benefit)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "companyCarListPrice", who := .adult, name := "Standby charge for an employer-provided automobile",
    statute := "ITA ss. 6 (1) (e), 6 (2) (2 % of the cost for each month available; operating cost benefit s. 6 (1) (k) not included); CPP Act s. 12",
    taxable := fun a _ => bp (num a "companyCarListPrice") 2400, acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "Employee stock option benefit",
    statute := "ITA s. 7 (1) (a) (benefit on exercise), s. 110 (1) (d) (one-half deduction when the price was not below fair market value), s. 7 (1.1) (CCPC shares)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.alias "stockOptionBenefit"] },
  { key := "farmIncome", who := .adult, name := "Farming income",
    statute := "ITA ss. 9, 28 (income from farming is business income; cash method), s. 31 (restricted farm loss); CPP Act s. 13",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },
  { key := "homeLoanInterest", who := .household, name := "Interest on a home mortgage",
    statute := "ITA s. 18 (1) (h) (personal or living expenses not deductible); s. 20 (1) (c) requires an income-earning purpose",
    taxable := fun h _ => num h "homeLoanInterest", acts := [] },
  { key := "investmentLoanInterest", who := .household, name := "Interest on money borrowed to earn income from property",
    statute := "ITA s. 20 (1) (c) (i) (deductible from income); deducted in computing income from every source (ITA s. 3; taxable capital gains at one half, s. 38 (a)); dividends not used as a base here (gross-up and dividend tax credit, ss. 82, 121)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest", "capitalGains*5000"] },
  { key := "tuitionPaid", who := .household, name := "Tuition tax credit",
    statute := inCite y26 "ITA ss. 117 (2) (a), 118.5 (1) (a), 118.81, 118.9, 248 (1) (14.5 % appropriate percentage for 2025; transfer to a parent capped at $5,000 per child)"
      "ITA ss. 117 (2) (a), 118.5 (1) (a), 118.81, 118.9, 248 (1) (14 % appropriate percentage from 2026; transfer to a parent capped at $5,000 per child)",
    taxable := fun h _ =>
      let nk := (arr h "children").length
      let base := if nk > 0 then min (pos (num h "tuitionPaid")) (5000 * nk) else pos (num h "tuitionPaid")
      bp base (if y26 then 1400 else 1450),
    acts := [.credit "Tuition tax credit" 10000 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "Income from property transferred to a minor attributed to the parent",
    statute := "ITA s. 74.1 (2) (income from property transferred or lent to a related minor is the transferor's), s. 74.5",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own income tax and contributions on employment income",
    statute := "ITA ss. 2, 5 (employment income taxed on the child); CPP Act s. 12 (1) (a) (under 18 exempt); EI Act s. 5 (2) (i) (non-arm's-length employment excluded)",
    taxable := fun c _ => if flag c "childEmployedByParent" && num c "age" < 18 then 0 else num c "childEarnings",
    acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "The child's own income tax on non-arm's-length employment",
    statute := "ITA ss. 2, 5; CPP Act s. 12 (1) (a); EI Act s. 5 (2) (i) (minor employed by parent: PIT only, no CPP or EI)",
    taxable := fun c _ => if flag c "childEmployedByParent" && num c "age" < 18 then num c "childEarnings" else 0,
    acts := [.ownPit "wages"] },
  { key := "childEarnings", who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "ITA ss. 9, 18 (1) (a), 67 (reasonable wages for services actually rendered)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .income] },
  { key := "employerHousingValue", who := .adult, name := "Board and lodging benefit",
    statute := "ITA s. 6 (1) (a) (value of board, lodging and other benefits included in employment income); CPP Act s. 12",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in a tax-free savings account (interest)",
    statute := "Income Tax Act s. 146.2 (6) (no tax is payable under Part I by a trust governed by a TFSA on its taxable income), s. 149 (1) (u.2)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "interest")), acts := [.add "interest" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in a tax-free savings account (dividends)",
    statute := "Income Tax Act s. 146.2 (6) (no tax is payable under Part I by a trust governed by a TFSA on its taxable income), s. 149 (1) (u.2)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome" - pos (num h "interest"))) (pos (num h "dividends")), acts := [.add "dividends" .income] },
  { key := "unusedContributionRoom", who := .adult, name := "Unused contribution room from preceding years",
    statute := "Income Tax Act s. 146.6 (1) (annual FHSA limit and FHSA carryforward definitions), (5) (deduction; annual limit and lifetime cap)",
    taxable := fun a _ => pos (num a "unusedContributionRoom"), acts := [.copy "fhsaCarryForward"] },
  { key := "taxFavouredAccountContribution", who := .adult, name := "Contribution to a first home savings account",
    statute := "Income Tax Act s. 146.6(1), (5) (FHSA deduction limited by current annual, carried and lifetime participation room)",
    taxable := fun a _ => pos (num a "taxFavouredAccountContribution"), acts := [.copy "fhsaContribution"] } ]

def rules25 : List Rule := caRules false
def rules26 : List Rule := caRules true

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Disposition to a person not dealing at arm's length",
    statute := "ITA s. 69 (1) (b) (proceeds deemed to be fair market value when the price is lower), s. 251 (related persons)",
    rw := connectedRw 10000 false },
  { key := "acquiredBy", name := "Cost of property received by gift, on death or from a spouse",
    statute := "ITA s. 69 (1) (c) (gift: acquired at fair market value), s. 70 (5) (death: fair market value), s. 73 (1) (spouse: rollover at the transferor's cost)",
    rw := basisRw true true false },
  { key := "donatedToCharity", name := "Gift of publicly listed securities to a registered charity",
    statute := "ITA s. 38 (a.1) (taxable capital gain nil), s. 118.1 (credit on the fair market value)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

end __NS__

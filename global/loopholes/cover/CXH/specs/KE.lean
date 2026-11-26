namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Kenya (Income Tax Act, Cap. 470; kenyalaw.org, kra.go.ke) -/

def keTot (a : Json) : Bool := flag a "simplifiedRegime" && num a "businessRevenue" ≥ 1000000 && num a "businessRevenue" ≤ 25000000

def rules25 : List Rule := [
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to a registered scheme above KES 30,000 a month",
    statute := "Income Tax Act s. 5 (2) (a) (benefits), s. 22A (contributions to registered pension schemes allowable up to KES 30,000 a month, Finance Act 2024)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - 360000), acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "Car benefit",
    statute := "Income Tax Act s. 5 (2) (a) and the Commissioner's prescribed rates (2 % a month of the initial cost of the vehicle, if higher than the prescribed rate)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 2400, acts := [.add "wages" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Housing benefit",
    statute := "Income Tax Act s. 5 (3) (housing: the higher of 15 % of total income and the fair market rent)",
    taxable := fun a _ => max (num a "employerHousingValue") (bp (num a "wages") 1500), acts := [.add "wages" .pit] },
  { key := "businessRevenue", who := .adult, name := "Income tax on business income",
    statute := "Income Tax Act s. 3 (2) (a), s. 15 (gains or profits from business)",
    taxable := fun a _ => if keTot a then 0 else pos (num a "businessRevenue" - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "businessRevenue", who := .adult, name := "Turnover tax",
    statute := "Income Tax Act s. 12C (1.5 % of gross turnover between KES 1 million and KES 25 million)",
    taxable := fun a _ => if keTot a then num a "businessRevenue" else 0, acts := [.flat "Turnover tax" 150] },
  { key := "homeLoanInterest", who := .household, name := "Mortgage interest deduction",
    statute := "Income Tax Act s. 15 (3) (b) (interest on a loan to buy or improve an owner-occupied residence, up to KES 360,000 a year)",
    taxable := fun h _ => min (num h "homeLoanInterest") 360000, acts := [.deduct] },
  { key := "childInvestmentIncome", who := .child, name := "Withholding tax on the child's interest",
    statute := "Income Tax Act s. 35 (1) (h), Third Schedule (15 % final withholding on interest)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "PAYE of the child",
    statute := "Income Tax Act s. 3 (2) (a) (ii), s. 37",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

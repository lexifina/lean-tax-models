namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Singapore (Income Tax Act 1947, 2020 Rev. Ed.; sso.agc.gov.sg) -/

def rules25 : List Rule := [
  { key := "retirementLumpSum", who := .adult, name := "Withdrawal from the Supplementary Retirement Scheme",
    statute := "Income Tax Act 1947 s. 10G (1), (3) (b) (withdrawals on or after the statutory retirement age: 50 % taxable)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.alias "srsWithdrawal"] },
  { key := "employerPensionContribution", who := .adult, name := "Employer CPF contributions",
    statute := "Income Tax Act 1947 s. 13 (1) (j) (sums standing to an individual's CPF account or withdrawn therefrom are exempt)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "employerHousingValue", who := .adult, name := "Benefit of accommodation provided by the employer",
    statute := "Income Tax Act 1947 s. 10 (1) (b), s. 10 (2) (cb) (rent paid by the employer, or the annual value of the place of residence provided, is employment income)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .pit] },
  { key := "employeeShareBenefit", who := .adult, name := "Gains from employee share options and awards",
    statute := "Income Tax Act 1947 s. 10 (6) (gains from the exercise of share options or vesting of shares obtained by reason of employment are employment income)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on interest",
    statute := "Income Tax Act 1947 s. 10 (1) (d), s. 13 (1) (zd) (interest from deposits with approved banks or licensed finance companies received by individuals is exempt)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Income Tax Act 1947 s. 10 (1) (b)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "taxFavouredAccountContribution", who := .adult, name := "Contribution to the Supplementary Retirement Scheme",
    statute := "Income Tax Act 1947 s. 39(2)(o); IRAS SRS contributions and tax relief (SGD 15300 citizen/PR, SGD 35700 foreigner annual cap)",
    taxable := fun a _ => pos (num a "taxFavouredAccountContribution"), acts := [.copy "srsContribution"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

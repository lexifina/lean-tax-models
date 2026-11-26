namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Thailand (Revenue Code; rd.go.th) -/

def thPct (a : Json) : Int := if str a "businessActivity" == "profession" then 3000 else 6000

def rules25 : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Severance pay above the exempt amount",
    statute := "Revenue Code s. 42 (17); Ministerial Regulation No. 126 clause 2 (51) as replaced by Ministerial Regulation No. 394 (2024, from 1 January 2023) (severance under the labour protection law exempt up to the last 400 days' wages, at most THB 600,000; not for retirement or the end of a fixed term)",
    taxable := fun a _ => pos (num a "terminationPayment" - min 600000 (num a "wages" * 400 / 365)), acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to a registered provident fund",
    statute := "Revenue Code s. 42 (17); Ministerial Regulation No. 126 clause 2 (provident fund contributions by the employer are not income of the employee when paid)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "businessRevenue", who := .adult, name := "Business income with presumptive or actual expenses",
    statute := "Revenue Code s. 40 (8), s. 40 (6), s. 42 bis; Royal Decree No. 11 (presumptive expenses: 60 % for most businesses, 30 % for liberal professions)",
    taxable := fun a _ => let r := num a "businessRevenue";
      if flag a "simplifiedRegime" then r - bp r (thPct a) else pos (r - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Deduction of housing loan interest",
    statute := "Revenue Code s. 47 (1) (Royal Decree/Ministerial Regulation: interest on a loan to buy a residence, up to THB 100,000); deducted after expenses from assessable income of every kind (s. 48 (1); rent of buildings s. 40 (5) with the 30 % standard expense)",
    taxable := fun h _ => min (num h "homeLoanInterest") 100000, acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome*7000", "incomes:rent*7000"] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own tax on interest",
    statute := "Revenue Code s. 56 (every person with assessable income), s. 40 (4) (a), s. 50 (2) (15 % withholding, final at election)",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income",
    statute := "Revenue Code s. 56, s. 40 (1)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := rules25
def disp25 : List DispRule := []
def disp26 : List DispRule := []

end __NS__

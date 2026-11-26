namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## United Kingdom (tax years 2025-26 and 2026-27; legislation.gov.uk) -/

def rules25 : List Rule := [
  { key := "businessRevenue", who := .adult, name := "Profits of the trade (trading allowance)",
    statute := "ITTOIA 2005 ss. 5, 25 (profits: receipts less allowable expenses); ss. 783A, 783AD-783AF, 783AH (trading allowance: receipts up to £1,000 exempt, or £1,000 deducted instead of expenses on election); SSCBA 1992 s. 15",
    taxable := fun a _ => let r := num a "businessRevenue"; if r ≤ 1000 then 0 else if flag a "simplifiedRegime" then r - 1000 else pos (r - num a "businessCosts"),
    acts := [.add "selfEmployment" .income] },
  { key := "terminationPayment", who := .adult, name := "Income tax on a termination payment above £30,000",
    statute := "ITEPA 2003 ss. 401, 403 (1)-(2) (the first £30,000 is exempt, the excess is employment income); SSCBA 1992 s. 10 (1A), s. 9 (2) as amended by NICs Act 2025 s. 1 (Class 1A NICs on the excess, 15 %)",
    taxable := fun a _ => pos (num a "terminationPayment" - 30000),
    acts := [.add "wages" .pit, .levy .sscEmployer .employer .social "Class 1A NICs on a termination award" 1500] },
  { key := "retirementLumpSum", who := .adult, name := "Income tax on a pension lump sum beyond the tax-free quarter",
    statute := "ITEPA 2003 ss. 637A, 637P (inserted by FA 2024 Sch. 9 para. 41) and FA 2004 Sch. 29 para. 1 (pension commencement lump sum up to a quarter, within the lump sum allowance of £268,275); ITEPA 2003 s. 579A (the rest is pension income)",
    taxable := fun a _ => let x := num a "retirementLumpSum"; pos (x - min (x / 4) 268275),
    acts := [.add "pension" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Employer pension contributions (annual allowance)",
    statute := "ITEPA 2003 s. 308 (employer contributions to a registered scheme are not earnings); FA 2004 ss. 227-228A, 228ZA (annual allowance charge on the excess over £60,000, tapered, with unused allowance carried forward)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [.alias "employerPlanContributions"] },
  { key := "companyCarListPrice", who := .adult, name := "Company car benefit",
    statute := "ITEPA 2003 ss. 114-148 (cash equivalent: list price times the appropriate percentage by CO2 emissions), ss. 149-153 (car fuel benefit); SSCBA 1992 s. 10 (Class 1A)",
    taxable := fun a _ => num a "companyCarListPrice", acts := [.alias "carListPrice"] },
  { key := "employeeShareBenefit", who := .adult, name := "Income tax and NICs on employment-related securities",
    statute := "ITEPA 2003 Part 7 (ss. 421B, 476-477: shares and options acquired by reason of employment give employment income; ss. 519, 524, 530 and Schs. 3-5: no charge on exercise of SAYE, CSOP and EMI options); SSCBA 1992 s. 4 (4) (a) and SSCR 2001 reg. 22 (readily convertible assets are earnings)",
    taxable := fun a _ => if flag a "employeeShareScheme" then 0 else num a "employeeShareBenefit",
    acts := [.add "wages" .income] },
  { key := "farmIncome", who := .adult, name := "Income tax and Class 4 NICs on farming profits",
    statute := "ITTOIA 2005 s. 9 (farming is the carrying on of a trade) and Part 2; SSCBA 1992 s. 15 (Class 4); ss. 221-225 farmers' averaging is an election, not applied",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child from a parent's settlement taxed on the parent",
    statute := "ITTOIA 2005 ss. 620, 629 (1), (3) (income over £100 a year arising to an unmarried minor child from a settlement made by a parent is the parent's income)",
    taxable := fun c _ => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > 100 then x else 0,
    acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "The child's own income tax on investment income not taxed on the parent",
    statute := "ITTOIA 2005 ss. 369, 629 (3) (an adult child, or a minor with settlement income up to £100, is taxed on their own return)",
    taxable := fun c _ => let x := num c "childInvestmentIncome"; if num c "age" < 18 && x > 100 then 0 else x,
    acts := [.ownPit "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own income tax and NICs on earnings",
    statute := "ITEPA 2003 ss. 6, 62 (earnings taxed on the employee); SSCBA 1992 s. 6 (Class 1 from age 16)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Wages paid to the child deducted from the parent's trading profits",
    statute := "ITTOIA 2005 s. 34 (expenses incurred wholly and exclusively for the trade: wages paid to a child for work done)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0,
    acts := [.sub "selfEmployment" .income] },
  { key := "employerHousingValue", who := .adult, name := "Living accommodation provided by the employer",
    statute := "ITEPA 2003 ss. 97, 102, 105 (cash equivalent: the annual value of the accommodation; s. 99 job-related accommodation exempt, not applied); SSCBA 1992 s. 10 (Class 1A, 15 %)",
    taxable := fun a _ => num a "employerHousingValue",
    acts := [.add "wages" .pit, .levy .sscEmployer .employer .social "Class 1A NICs on living accommodation" 1500] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in an individual savings account (interest)",
    statute := "ITTOIA 2005 s. 694 (1) (regulations may provide that income of an individual from investments under a plan is exempt from income tax); Individual Savings Account Regulations 1998 (S.I. 1998/1870) reg. 22 (1) (a) (i) (no tax chargeable on the account investor in respect of interest, dividends, distributions or gains in respect of account investments)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "interest")), acts := [.add "interest" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Income arising in an individual savings account (dividends)",
    statute := "ITTOIA 2005 s. 694 (1) (regulations may provide that income of an individual from investments under a plan is exempt from income tax); Individual Savings Account Regulations 1998 (S.I. 1998/1870) reg. 22 (1) (a) (i) (no tax chargeable on the account investor in respect of interest, dividends, distributions or gains in respect of account investments)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome" - pos (num h "interest"))) (pos (num h "dividends")), acts := [.add "dividends" .income] },
  { key := "unusedContributionRoom", who := .adult, name := "Unused contribution room from preceding years",
    statute := "Finance Act 2004 s. 228A (unused annual allowance from earlier years increases the current annual allowance, subject to its statutory carry-forward order)",
    taxable := fun a _ => pos (num a "unusedContributionRoom"), acts := [.copy "unusedAnnualAllowance"] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Disposal to a connected person at market value",
    statute := "TCGA 1992 ss. 17 (1), 18 (2) (a disposal to a connected person is not at arm's length: market value), 18 (3) (a loss only against gains on disposals to the same person)",
    rw := connectedRw 0 true },
  { key := "acquiredBy", name := "Cost of an asset received by gift or on death",
    statute := "TCGA 1992 s. 17 (1) (a gift is acquired at market value), s. 62 (1) (a) (assets passing on death are acquired at their market value then), s. 58 (spouses and civil partners: no gain, no loss, the transferor's cost)",
    rw := basisRw true true false },
  { key := "donatedToCharity", name := "Gift of an asset to a charity",
    statute := "TCGA 1992 s. 257 (2) (a gift to a charity is a disposal for no gain and no loss); ITA 2007 ss. 431-434 (qualifying investments given to a charity: their market value is deducted from income)",
    rw := charityRw true true } ]

def disp26 : List DispRule := disp25

/-! The value of a qualifying residential interest closely inherited by descendants. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Residence allowance on a qualifying inheritance",
    statute := "Inheritance Tax Act 1984 ss. 8D, 8E and 8K (closely inherited residential interest; GBP 175000 allowance, tapered by one pound per two pounds of estate value above GBP 2 million)",
    rw := fun g xs =>
      let estate := isum ((g.transfers.filter (fun t => t.kind == .inheritance)).map (fun t => pos t.value))
      let cap := pos (175000 - pos (estate - 2000000) / 2)
      let (ys, _) := xs.foldl (fun (acc, left) j =>
        let eligible := str j "kind" == "inheritance" &&
          (str j "relation" == "child" || str j "relation" == "grandchild")
        let cut := if eligible then min left (min (pos (num j "qualifyingHomeValue")) (pos (num j "value"))) else 0
        (acc ++ [if cut == 0 then j else setI j "value" (num j "value" - cut)], left - cut))
        (([] : List Json), cap)
      ys } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)

end __NS__

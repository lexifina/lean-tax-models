namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Australia (ITAA 1997, ITAA 1936, FBTAA 1986; legislation.gov.au) -/

/-- ITAA 1997 s. 83-170: tax-free part of a genuine redundancy (or early retirement scheme) payment: base amount plus
service amount for each completed year of service (indexed); the rest of the payment is an employment termination
payment (ETP) -/
def auEtp (a : Json) (grBase grPer : Int) : Int :=
  let t := pos (num a "terminationPayment")
  if flag a "genuineRedundancy" then pos (t - (grBase + grPer * pos (num a "serviceYears"))) else t
/-- the cap that limits the concessional rate: the ETP cap for an excluded ETP (a genuine redundancy payment above
its tax-free part, s. 82-10 (4)), else the smaller of the ETP cap and the whole-of-income cap of 180,000 AUD less
the other taxable income of the year -/
def auEtpCap (a : Json) (etpCap : Int) : Int :=
  if flag a "genuineRedundancy" then etpCap
  else min etpCap (pos (180000 - num a "wages" - num a "selfEmployment" - num a "pension"))

def auRules (lct grBase grPer etpCap : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "ETP taxable component within the cap (preservation age or over)",
    statute := "ITAA 1997 s. 82-130 (life benefit ETP), s. 82-10 (2) and (4) (taxable component taxed at no more than 15 % within the ETP cap at or above preservation age; 30 % below it), s. 83-170 (tax-free part of a genuine redundancy payment); Medicare levy 2 %",
    taxable := fun a _ => if num a "age" ≥ 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    acts := [.flat "Tax on employment termination payment (within cap)" 1700] },
  { key := "terminationPayment", who := .adult, name := "ETP taxable component within the cap (below preservation age)",
    statute := "ITAA 1997 s. 82-10 (3) (taxable component taxed at no more than 30 % within the ETP cap below preservation age); Medicare levy 2 %",
    taxable := fun a _ => if num a "age" < 60 then min (auEtp a grBase grPer) (auEtpCap a etpCap) else 0,
    acts := [.flat "Tax on employment termination payment (within cap)" 3200] },
  { key := "terminationPayment", who := .adult, name := "ETP taxable component above the cap",
    statute := "ITAA 1997 s. 82-10 (top marginal rate 45 % on the taxable component above the applicable cap: ETP cap 245,000 AUD in 2024-25 and 260,000 AUD in 2025-26, whole-of-income cap 180,000 AUD for non-excluded ETPs); Medicare levy 2 %",
    taxable := fun a _ => pos (auEtp a grBase grPer - auEtpCap a etpCap),
    acts := [.flat "Tax on employment termination payment (above cap)" 4700] },
  { key := "businessRevenue", who := .adult, name := "Business income",
    statute := "ITAA 1997 s. 6-5 (ordinary income), s. 8-1 (general deductions)",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .pit] },
  { key := "retirementLumpSum", who := .adult, name := "Superannuation lump sum before age 60",
    statute := "ITAA 1997 s. 301-10 (60 or over: not assessable), s. 301-35 (below preservation age, 60 from 1 July 2024: taxable component taxed at no more than 20 % plus Medicare levy 2 %)",
    taxable := fun a _ => if num a "age" < 60 then num a "retirementLumpSum" else 0,
    acts := [.flat "Tax on superannuation lump sum" 2200] },
  { key := "employerPensionContribution", who := .adult, name := "Contributions tax on concessional contributions",
    statute := "ITAA 1997 s. 295-160 (15 % in the fund); s. 291-20 (concessional cap 30,000 AUD)",
    taxable := fun a _ => min (num a "employerPensionContribution") 30000, acts := [.flat "Contributions tax (15 %)" 1500] },
  { key := "employerPensionContribution", who := .adult, name := "Excess concessional contributions",
    statute := "ITAA 1997 s. 291-15 (excess included in assessable income with a 15 % offset)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - 30000),
    acts := [.add "wages" .pit, .credit "Excess concessional contributions offset" 1500 (-1) false] },
  { key := "employerPensionContribution", who := .adult, name := "Division 293 tax",
    statute := "ITAA 1997 Div 293, s. 293-20 (15 % on concessional contributions above the 250,000 AUD threshold)",
    taxable := fun a _ => let x := min (num a "employerPensionContribution") 30000;
      min x (pos (num a "wages" + num a "selfEmployment" + x - 250000)), acts := [.flat "Division 293 tax" 1500] },
  { key := "companyCarListPrice", who := .adult, name := "Fringe benefits tax: car (statutory formula)",
    statute := "FBTAA 1986 s. 9 (20 % of the base value), s. 5B (type 1 gross-up 2.0802), s. 5 (47 %); s. 8A (zero or low emission cars below the luxury car tax threshold exempt)",
    taxable := fun a _ => let p := num a "companyCarListPrice";
      if str a "carFuelType" == "electric" && p ≤ lct then 0 else bp p 2000,
    acts := [.levy .pit .employer .central "Fringe benefits tax (car)" 9777] },
  { key := "employeeShareBenefit", who := .adult, name := "Discount on ESS interests",
    statute := "ITAA 1997 s. 83A-25 (discount included in assessable income), s. 83A-35 (1)-(2) (1,000 AUD reduction for taxed-upfront schemes when adjusted taxable income does not exceed 180,000 AUD)",
    taxable := fun a _ =>
      let x := num a "employeeShareBenefit"
      let ati := num a "wages" + num a "selfEmployment" + num a "pension" + x
      if flag a "employeeShareScheme" && ati ≤ 180000 then pos (x - 1000) else x,
    acts := [.add "wages" .pit] },
  { key := "farmIncome", who := .adult, name := "Primary production income",
    statute := "ITAA 1997 s. 6-5 (business income), Div 392 (averaging of primary producers' income, not applied)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Interest on a home loan",
    statute := "ITAA 1997 s. 8-1 (2) (b) (losses or outgoings of a private or domestic nature not deductible)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [] },
  { key := "investmentLoanInterest", who := .household, name := "Interest on money borrowed to earn assessable income",
    statute := "ITAA 1997 s. 8-1 (1) (deductible, also against other income); deducted from assessable income of every kind (s. 4-15: taxable income is assessable income less deductions; a net capital gain enters after the 50 % discount, s. 102-5); franked dividends not used as a base here (gross-up and offset, Div 207)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.deduct],
    against := ["wages", "selfEmployment", "pension", "rentalIncome", "incomes:rent", "interest", "incomes:interest", "capitalGains*5000"] },
  { key := "childInvestmentIncome", who := .child, name := "Unearned income of a minor",
    statute := "ITAA 1936 Div 6AA, s. 102AC (eligible income of a person under 18); Income Tax Rates Act 1986 Sch. 11",
    taxable := fun c _ => num c "childInvestmentIncome", acts := [.alias "unearnedIncome"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on employment income (excepted income)",
    statute := "ITAA 1936 s. 102AE (2) (a) (employment income of a minor taxed at ordinary rates)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Wages paid to the child deducted from the parent's business",
    statute := "ITAA 1997 s. 8-1, s. 26-35 (payments to related entities deductible only to the extent reasonable)",
    taxable := fun c _ => if flag c "childEmployedByParent" then num c "childEarnings" else 0, acts := [.sub "selfEmployment" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Fringe benefits tax: housing",
    statute := "FBTAA 1986 ss. 25-26 (taxable value: market rent), s. 5B (type 2 gross-up 1.8868), s. 5 (47 %)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.levy .pit .employer .central "Fringe benefits tax (housing)" 8868] } ]

/-- genuine redundancy tax-free amounts and ETP cap: 2024-25 12,524 AUD + 6,264 AUD a year, ETP cap 245,000 AUD; 2025-26
13,100 AUD + 6,552 AUD a year, ETP cap 260,000 AUD (indexed, ITAA 1997 s. 83-170 (3), s. 82-160) -/
def rules25 : List Rule := auRules 89332 12524 6264 245000
def rules26 : List Rule := auRules 91387 13100 6552 260000

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "CGT market value substitution",
    statute := "ITAA 1997 s. 116-30 (2) (b) (capital proceeds replaced by market value when the parties did not deal at arm's length)",
    rw := connectedRw 0 false },
  { key := "acquiredBy", name := "Cost base of a CGT asset received by gift, on death or from a spouse",
    statute := "ITAA 1997 s. 112-20 (gift: market value), s. 128-15 (4) (inherited post-CGT asset: the deceased's cost base)",
    rw := basisRw true false true },
  { key := "donatedToCharity", name := "Gift of property to a deductible gift recipient",
    statute := "ITAA 1997 s. 116-30 (CGT event at market value), s. 30-15 item 4 (deduction of the market value of property valued over 5,000 AUD)",
    rw := charityRw false true } ]

def disp26 : List DispRule := disp25

end __NS__

namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Ireland (Taxes Consolidation Act 1997; irishstatutebook.ie, revenue.ie) -/

/-- TCA 1997 s. 121 (2), Table A (business km up to 26,000): A1 0 g/km 15 % (from 2026), A up to 59 g/km 22.5 %, B 60-99
26.25 %, C 100-139 30 %, D 140-179 33.75 %, E 180+ 37.5 %. Temporary reductions of the original market value: 10,000 EUR for
categories A1-D in 2023-2026 (none for E); electric cars a further 35,000 EUR to 2025 and 20,000 EUR in 2026 (Revenue TDM
Part 05-01-01b paras. 4.1.3, 6.3.1, Finance Act 2025). -/
def ieCar (evRed : Int) (a1 : Bool) (a : Json) : Int :=
  let fuel := str a "carFuelType"
  let co2 := if has a "carCo2" then num a "carCo2" else (if fuel == "electric" || fuel == "hydrogen" then 0 else 140)
  let ev := fuel == "electric" || fuel == "hydrogen" || co2 == 0
  let red := if co2 ≥ 180 then 0 else 10000 + (if ev then evRed else 0)
  let omv := pos (num a "companyCarListPrice" - red)
  let r := if a1 && co2 == 0 then 1500 else if co2 < 60 then 2250 else if co2 < 100 then 2625 else if co2 < 140 then 3000
    else if co2 < 180 then 3375 else 3750
  pos (bp omv r - pos (num a "carEmployeeContribution"))

def ieRules (evRed : Int) (a1 : Bool) : List Rule := [
  { key := "assessmentUnit", who := .household, name := "Assessment of spouses as single persons",
    statute := "TCA 1997 s. 1016 (either spouse may elect to be assessed as a single person; each is then taxed on own income with the single person's credits and band), s. 1017 (joint assessment otherwise); the children are attached to the first adult",
    taxable := fun h _ => if str h "assessmentUnit" == "separate" && flag h "married" then 1 else 0,
    acts := [.separate] },
  { key := "farmIncome", who := .adult, name := "Profits of farming",
    statute := "TCA 1997 s. 655 (farming is a trade, taxed under Case I of Schedule D); s. 657 (income averaging, an election, not applied)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },
  { key := "businessRevenue", who := .adult, name := "Profits of a trade or profession (Case I/II)",
    statute := "TCA 1997 s. 18 (Schedule D Cases I and II), s. 81 (deductions); PRSI Class S, USC",
    taxable := fun a _ => let r := num a "businessRevenue"; pos (r - num a "businessCosts"), acts := [.add "selfEmployment" .income] },
  { key := "terminationPayment", who := .adult, name := "Termination payment above the basic exemption",
    statute := "TCA 1997 s. 123, s. 201 (5) (basic exemption 10,160 EUR plus 765 EUR for each complete year of service); exempt from PRSI",
    taxable := fun a _ => pos (num a "terminationPayment" - (10160 + 765 * num a "serviceYears")), acts := [.add "wages" .pit] },
  { key := "retirementLumpSum", who := .adult, name := "Retirement lump sum between 200,000 and 500,000 EUR",
    statute := "TCA 1997 s. 790AA (first 200,000 EUR tax-free; the next 300,000 EUR at the standard rate of 20 %)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.scale "Tax on retirement lump sum" [(0, 0), (200000, 2000), (500000, 0)] 10000] },
  { key := "retirementLumpSum", who := .adult, name := "Retirement lump sum above 500,000 EUR",
    statute := "TCA 1997 s. 790AA (the excess over 500,000 EUR is taxed as income at the marginal rate)",
    taxable := fun a _ => pos (num a "retirementLumpSum" - 500000), acts := [.add "pension" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to an approved scheme",
    statute := "TCA 1997 s. 118 (5) (no benefit-in-kind charge on employer contributions to approved schemes); SSA 2005 s. 2 (no PRSI)",
    taxable := fun a _ => num a "employerPensionContribution", acts := [] },
  { key := "companyCarListPrice", who := .adult, name := "Benefit in kind: company car",
    statute := "TCA 1997 s. 121 (2)-(3) (original market value less the temporary reductions, 10,000 EUR for categories A1-D and for electric cars a further 35,000 EUR to 2025 and 20,000 EUR in 2026, times the percentage of the CO2 category; category A1 15 % from 2026); Revenue TDM Part 05-01-01b paras. 4.1.3, 4.1.4, 6.3.1; USC and PRSI on the benefit",
    taxable := fun a _ => ieCar evRed a1 a, acts := [.add "wages" .income] },
  { key := "employeeShareBenefit", who := .adult, name := "Gains from employee share options and awards",
    statute := "TCA 1997 s. 128 (gain on exercise of a share option is income), s. 112 (awards of shares are emoluments); s. 128F (KEEP options exempt on exercise)",
    taxable := fun a _ => if flag a "employeeShareScheme" then 0 else num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "tuitionPaid", who := .household, name := "Tax credit for third-level tuition fees",
    statute := "TCA 1997 s. 473A (20 % of qualifying fees capped at 7,000 EUR per individual per course, less one 3,000 EUR disregard per full-time claim; one course represented)",
    taxable := fun h _ => pos (min (num h "tuitionPaid") 7000 - 3000), acts := [.credit "Tuition fees credit" 2000 (-1) false] },
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child under a parent's settlement",
    statute := "TCA 1997 ss. 794, 795 (income paid to or for an unmarried minor child under a settlement made by the parent is the parent's income)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own income tax, USC and PRSI",
    statute := "TCA 1997 s. 112 (emoluments taxed on the employee); SSA 2005",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Benefit in kind: accommodation",
    statute := "TCA 1997 ss. 118, 119 (annual value of accommodation provided by the employer is a perquisite)",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] } ]

def rules25 : List Rule := ieRules 35000 false
def rules26 : List Rule := ieRules 20000 true

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Disposal to a connected person",
    statute := "TCA 1997 s. 549 (2) (otherwise than by a bargain at arm's length: market value, s. 547 (4)), s. 549 (3) (a loss only against gains on disposals to the same person)",
    rw := connectedRw 0 true },
  { key := "acquiredBy", name := "Cost of an asset received by gift, on death or from a spouse",
    statute := "TCA 1997 s. 547 (1) (a) (gift: market value), s. 573 (2) (death: market value), s. 1028 (5) (spouses: no gain, no loss)",
    rw := basisRw true true false },
  { key := "donatedToCharity", name := "Gift of an asset to a charity",
    statute := "TCA 1997 s. 611 (no gain and no loss on a gift to a charity); s. 848A (relief by grossing up goes to the charity, not the donor)",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
#guard ieCar 35000 false (Json.mkObj [("companyCarListPrice", toJson (50000 : Int)), ("carCo2", toJson (120 : Int))]) == 12000
-- TDM para. 6.3.1 example: electric car, 2026, OMV 55,000: (55,000 - 10,000 - 20,000) x 15 % = 3,750
#guard ieCar 20000 true (Json.mkObj [("companyCarListPrice", toJson (55000 : Int)), ("carFuelType", Json.str "electric")]) == 3750
#guard ieCar 20000 true (Json.mkObj [("companyCarListPrice", toJson (50000 : Int)), ("carCo2", toJson (190 : Int))]) == 18750

/-! The positive value is a dwelling interest satisfying CATCA s. 86 occupancy, ownership and continued-use conditions. -/
def transfer25 : List TransferRule := [
  { key := "qualifyingHomeValue", name := "Qualifying dwelling value",
    statute := "CATCA 2003 s. 86(2)-(4A), Revenue Notes for Guidance Part 9 (2025), https://www.revenue.ie/en/tax-professionals/documents/notes-for-guidance/cat/2025/part09.pdf (qualifying inherited dwelling exempt; prior occupation, other-home and continued-use conditions)",
    rw := fun _ xs => xs.map (fun j =>
      let cut := if str j "kind" == "inheritance" then min (pos (num j "qualifyingHomeValue")) (pos (num j "value")) else 0
      let j' := if cut == 0 then j else setI j "value" (num j "value" - cut)
      if cut > 0 && has j "assessed" then setI j' "assessed" (pos (num j "assessed" - cut)) else j') } ]

def transfer26 : List TransferRule := transfer25

def dated (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := wrapTransfer transfer25 (wrap rules25 disp25 m)
def outer (d : DatedModel) : DatedModel :=
  wrapTransferDated transfer25 transfer26 (outerDated rules25 rules26 disp25 disp26 d)

end __NS__

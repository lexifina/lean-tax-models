namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## South Africa (Income Tax Act 58 of 1962; sars.gov.za, treasury.gov.za) -/

/-- Second Schedule para. 5-6: retirement fund lump sum benefits and severance benefits table. -/
def zaLump : List (Int × Int) := [(0, 0), (550000, 1800), (770000, 2700), (1155000, 3600)]

def zaRules (cap11F : Int) : List Rule := [
  { key := "terminationPayment", who := .adult, name := "Tax on a severance benefit (lump sum table)",
    statute := "Income Tax Act s. 1 (1) severance benefit, para. (d) of gross income; Second Schedule paras. 5-6 (0 % to R550,000, 18 % to R770,000, 27 % to R1,155,000, 36 % above)",
    taxable := fun a _ => num a "terminationPayment", acts := [.scale "Tax on severance benefit" zaLump 10000] },
  { key := "retirementLumpSum", who := .adult, name := "Tax on a retirement fund lump sum benefit",
    statute := "Income Tax Act Second Schedule paras. 2, 5 (retirement fund lump sum benefits table)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.scale "Tax on retirement lump sum" zaLump 10000] },
  { key := "employerPensionContribution", who := .adult, name := "Employer retirement fund contributions above the deduction limit",
    statute := "Income Tax Act Seventh Schedule para. 12D (employer contributions are a fringe benefit), s. 11F (deduction up to 27.5 % of remuneration, at most R350,000; R430,000 from the 2027 year of assessment)",
    taxable := fun a _ => let x := num a "employerPensionContribution";
      pos (x - min cap11F (bp (num a "wages" + x) 2750)), acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "Fringe benefit: right of use of a motor vehicle",
    statute := "Income Tax Act Seventh Schedule para. 7 (4) (3.5 % of the determined value for each month; 3.25 % with maintenance plan not applied)",
    taxable := fun a _ => bp (num a "companyCarListPrice") 4200, acts := [.add "wages" .pit] },
  { key := "employeeShareBenefit", who := .adult, name := "Gain on vesting of an equity instrument",
    statute := "Income Tax Act s. 8C (gain on vesting of an equity instrument acquired by virtue of employment is income)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "farmIncome", who := .adult, name := "Farming income",
    statute := "Income Tax Act s. 26 and First Schedule (farming operations: taxable income from farming)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child from a parent's donation",
    statute := "Income Tax Act s. 7 (3) (income received by a minor child by reason of a donation, settlement or other disposition by the parent is the parent's income)",
    taxable := fun c _ => if num c "age" < 18 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Normal tax of an adult child on investment income",
    statute := "Income Tax Act s. 5 (an adult child is taxed on their own taxable income)",
    taxable := fun c _ => if num c "age" < 18 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "The child's own tax on remuneration",
    statute := "Income Tax Act s. 5 (normal tax on the child's own taxable income)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

/-- s. 11F cap: R350 000 to the 2026 year of assessment (key 2025), R430 000 from 1 March 2026 (key 2026; National Treasury Budget 2026). -/
def rules25 : List Rule := zaRules 350000
def rules26 : List Rule := zaRules 430000

def disp25 : List DispRule := [
  { key := "buyerConnected", name := "Disposal to a connected person",
    statute := "Income Tax Act Eighth Schedule para. 38 (1) (non-arm's length disposal to a connected person: market value), para. 39 (loss on disposal to a connected person ring-fenced)",
    rw := connectedRw 0 true },
  { key := "acquiredBy", name := "Base cost of an asset received by donation, inheritance or from a spouse",
    statute := "Income Tax Act Eighth Schedule para. 38 (1) (donation: market value), s. 9HA (1) and s. 25 (2) (a) (heir: market value at death), s. 9HB (1) (b) (spouse: roll-over at the transferor's base cost)",
    rw := basisRw true true false },
  { key := "donatedToCharity", name := "Donation of an asset to a public benefit organisation",
    statute := "Income Tax Act Eighth Schedule para. 62 (capital gain disregarded), s. 18A (deduction up to 10 % of taxable income)",
    rw := charityRw2 true 2 } ]

def disp26 : List DispRule := disp25

-- statutory values checked against the printed tables
#guard bandTax zaLump 800000 == 47700

end __NS__

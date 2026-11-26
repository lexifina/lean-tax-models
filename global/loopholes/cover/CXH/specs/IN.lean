namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## India (key 2025 = FY 2025-26: Income-tax Act, 1961; key 2026 = tax year 2026-27: Income-tax Act, 2025
(Act No. 30 of 2025, Gazette of India Extraordinary Part II s. 1, 21 August 2025; in force 1 April 2026, s. 536 repeals
the 1961 Act); incometaxindia.gov.in, egazette.gov.in) -/

/-- The provision of the year: the 1961 Act for key 2025, the 2025 Act for key 2026. -/
def inCite (y26 : Bool) (a b : String) : String := if y26 then b else a

def inRules (y26 : Bool) : List Rule := [
  { key := "tuitionPaid", who := .household, name := "Tuition fees for children",
    statute := inCite y26 "Income-tax Act s. 80C (2) (xvii) (tuition fees for two children within Rs 1.5 lakh) not allowed under the default regime of s. 115BAC (2)"
      "Income-tax Act, 2025 s. 123 with Schedule XV para 1 (q) (tuition fees for two children, within ₹ 150000) not allowed under the new tax regime of s. 202 (2) (a) (xii) (no deduction under Chapter VIII other than ss. 124 (1), (2), 125 (2), 146)",
    taxable := fun h _ => num h "tuitionPaid", acts := [] },
  { key := "retirementLumpSum", who := .adult, name := "Lump sum from the National Pension System beyond the exempt 60 %",
    statute := inCite y26 "Income-tax Act s. 10 (12A) (60 % of the amount payable on closure or opting out of the NPS is exempt), s. 80CCD (3), s. 56 (1)"
      "Income-tax Act, 2025 s. 11 with Schedule II Sl. No. 6 (payment from the National Pension System Trust on closure or opting out, not exceeding 60 % of the amount payable, not included in total income), s. 124 (6) (a), s. 92 (1)",
    taxable := fun a _ => bp (num a "retirementLumpSum") 4000, acts := [.add "selfEmployment" .pit] },
  { key := "terminationPayment", who := .adult, name := "Gratuity beyond the exempt amount",
    statute := inCite y26 "Income-tax Act s. 10 (10) (iii) (gratuity exempt up to the least of 15 days' salary for each year of service at 26 working days a month and Rs 20 lakh), s. 17 (1) (iii)"
      "Income-tax Act, 2025 s. 16 (c) (gratuity is salary), s. 19 (1) Table Sl. No. 5 (gratuity under the Payment of Gratuity Act, 1972: the amount computed under its s. 4 (2)-(3), 15 days' wages for each year of service at 26 working days, within the notified ₹ 2000000) and Sl. No. 6 (any other gratuity)",
    taxable := fun a _ => let x := num a "terminationPayment";
      pos (x - min 2000000 (num a "wages" / 12 * 15 * num a "serviceYears" / 26)),
    acts := [.add "wages" .pit] },
  { key := "employerPensionContribution", who := .adult, name := "Employer contributions to provident fund, NPS and superannuation above Rs 7.5 lakh",
    statute := inCite y26 "Income-tax Act s. 17 (2) (vii) (the aggregate employer contribution above Rs 7,50,000 in a year is a perquisite)"
      "Income-tax Act, 2025 s. 17 (1) (h) (the aggregate employer contribution to a recognised provident fund, the scheme of s. 124 (1) and an approved superannuation fund in excess of ₹ 750000 in a tax year is a perquisite)",
    taxable := fun a _ => pos (num a "employerPensionContribution" - 750000), acts := [.add "wages" .pit] },
  { key := "companyCarListPrice", who := .adult, name := "Motor car provided by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (iii); Income-tax Rules, 1962 rule 3 (2), Table II Sl. No. (1) (c) (i) (car used partly for official and partly for private purposes, expenses met by the employer: Rs 1,800 a month up to 1.6 litres, Rs 2,400 above)"
      "Income-tax Act, 2025 s. 17 (1) (c); Income-tax Rules, 2026 rule 15 (3) (a), Table II Sl. No. (1) (c) (i) (from 1 April 2026: ₹ 5,000 a month up to 1.6 litres or electric vehicle, ₹ 7,000 above)",
    taxable := fun a _ =>
      if y26 then
        if str a "carFuelType" == "electric" || num a "companyCarEngineCc" ≤ 1600 then 60000 else 84000
      else
        if num a "companyCarEngineCc" > 1600 then 28800 else 21600,
    acts := [.add "wages" .pit] },
  { key := "employeeShareBenefit", who := .adult, name := "Specified security allotted by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (vi) (fair market value on exercise less the amount paid)"
      "Income-tax Act, 2025 s. 17 (1) (d) (value of any specified security or sweat equity shares allotted or transferred by the employer, free or at concessional rate)",
    taxable := fun a _ => num a "employeeShareBenefit", acts := [.add "wages" .pit] },
  { key := "farmIncome", who := .adult, name := "Agricultural income (exempt; rate integration)",
    statute := inCite y26 "Income-tax Act s. 10 (1) (agricultural income exempt), s. 2 (1A); Finance Act s. 2 (agricultural income counted for the rate)"
      "Income-tax Act, 2025 s. 11 with Schedule II Sl. No. 1 (agricultural income not included in total income), s. 2 (5) (definition); Finance Act s. 2 (net agricultural income counted for the rate)",
    taxable := fun a _ => num a "farmIncome", acts := [.alias "agriculturalIncome"] },
  { key := "businessRevenue", who := .adult, name := "Business income (presumptive or actual)",
    statute := inCite y26 "Income-tax Act s. 44AD (8 % of turnover up to Rs 2 crore), s. 44ADA (50 % of gross receipts of a profession up to Rs 50 lakh); ss. 28-37 otherwise"
      "Income-tax Act, 2025 s. 58 Table Sl. No. 1 (eligible business: 8 % of turnover, 6 % of receipts by banking or online modes, up to two crore rupees), Sl. No. 3 (specified profession: 50 % of gross receipts up to fifty lakh rupees); ss. 26-54 otherwise",
    taxable := fun a _ =>
      let r := num a "businessRevenue"
      let prof := str a "businessActivity" == "profession"
      if flag a "simplifiedRegime" && prof && r ≤ 5000000 then bp r 5000
      else if flag a "simplifiedRegime" && !prof && r ≤ 20000000 then bp r 800
      else pos (r - num a "businessCosts"),
    acts := [.add "selfEmployment" .pit] },
  { key := "homeLoanInterest", who := .household, name := "Interest on a loan for a self-occupied house",
    statute := inCite y26 "Income-tax Act s. 24 (b) (Rs 2,00,000 for a self-occupied house) not allowed under the default regime of s. 115BAC (2)"
      "Income-tax Act, 2025 s. 22 (1) (b), (2) (a) (interest on borrowed capital for a property of s. 21 (6), within ₹ 200000) not allowed under the new tax regime of s. 202 (2) (a) (v)",
    taxable := fun h _ => num h "homeLoanInterest", acts := [] },
  { key := "childInvestmentIncome", who := .child, name := "Income of a minor child included with the parent",
    statute := inCite y26 "Income-tax Act s. 64 (1A) (income of a minor child clubbed with the parent's income); s. 10 (32) Rs 1,500 exemption disallowed under the default regime of s. 115BAC (2) (i)"
      "Income-tax Act, 2025 s. 99 (1) (c), (5) (b) (income of a minor child included in the parent's total income); Schedule III Sl. No. 17 ₹ 1,500 exclusion disallowed under the default regime of s. 202 (2) (a) (i)",
    taxable := fun c _ => if num c "age" < 18 then pos (num c "childInvestmentIncome") else 0, acts := [.add "interest" .pit] },
  { key := "childEarnings", who := .child, name := "The child's own income from work",
    statute := inCite y26 "Income-tax Act s. 64 (1A) proviso (income from manual work or from skill, talent or specialised knowledge is not clubbed)"
      "Income-tax Act, 2025 s. 99 (1) (c) (i)-(ii) (income on account of work done by the child, or from activities applying the child's skill, talent, specialised knowledge or experience, is not included)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] },
  { key := "employerHousingValue", who := .adult, name := "Accommodation provided by the employer (perquisite)",
    statute := inCite y26 "Income-tax Act s. 17 (2) (i)-(ii); Income-tax Rules, 1962 rule 3 (1), Table I Sl. No. (2) (10 % of salary in cities over 40 lakh population, or the lease rental paid by the employer if lower)"
      "Income-tax Act, 2025 s. 17 (1) (a)-(b); Income-tax Rules, 2026 rule 15 (2) (a), Table I Sl. No. (2) (10 % of salary in cities over 40 lakh population, or the lease rental paid by the employer if lower)",
    taxable := fun a _ => min (num a "employerHousingValue") (bp (num a "wages") 1000), acts := [.add "wages" .pit] } ]

def rules25 : List Rule := inRules false
def rules26 : List Rule := inRules true

def inDisp (y26 : Bool) : List DispRule := [
  { key := "acquiredBy", name := "Cost of a capital asset received by gift or inheritance",
    statute := inCite y26 "Income-tax Act s. 49 (1) (ii)-(iii) (cost to the previous owner), s. 2 (42A) Explanation 1 (b) (holding period includes the previous owner's)"
      "Income-tax Act, 2025 s. 73 (1) Table Sl. No. 1 (asset received under a gift or will, or by succession, inheritance or devolution: the previous owner's cost), s. 2 (101) (c) (B) (I) (holding period includes the previous owner's)",
    rw := basisRw false false false } ]

def disp25 : List DispRule := inDisp false
def disp26 : List DispRule := inDisp true

end __NS__

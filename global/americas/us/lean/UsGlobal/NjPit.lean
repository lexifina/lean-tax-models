import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts

/-!
# New Jersey gross income tax (residents), tax years 2025 and 2026

N.J.S. 54A (New Jersey Statutes official text; record of 2021-09-22 to 2026-10-25). Called from
`UsGlobal.States.statePit` for household `usState` "NJ".

Optional household keys (absent: no effect):
| key | provision |
|---|---|
| `filingStatus` "MFS" | 54A:2-1 b., 2-4 c. |
| `contrib403b` (403(b), 457, other non-401(k) deferrals left out of the wages given) | 54A:5-1 a. (only 401(k) deferrals stay out, 54A:6-21) |
| `blind`, `disabled`, `spouseBlind`, `veteran`, `spouseVeteran` (joint, NJ-1040 line 9) | 54A:3-1 (b) 5.-7. |
| `njCollegeStudents` (dependants meeting the line 12 tests) | 54A:3-1 (b) ($1,000 each) |
| `njbestContrib`, `njclassPaid`, `njTuitionPaid` | 54A:3-10 to 3-12 (gross income to $200,000; $10,000, $2,500, $10,000) |
| `medicalExpenses` | 54A:3-3 (a) (over 2 % of gross income) |
| `propertyTaxPaid` | 54A:3A-17 a. (deduction to $15,000) or 54A:3A-20 a. ($50 credit instead, refundable), whichever is worth more |
| `otherStateTaxPaid`, `otherStateIncome` | 54A:4-1 (a), (b) |
| `childCareExpenses` | 54A:4-17 (refundable share of the IRC § 21 credit by NJ taxable income, to $150,000) |
Social Security benefits and United States military pensions and survivor's benefits are not gross income (54A:6-2;
NJ-1040 instructions 2025, list of exempt income); keys `militaryPension`,
`militaryRetirement` (household or adult) mark the part of the pensions given that is military and is left out.
-/

namespace UsGlobal.NjPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw

/-- 54A:2-1 a. (7) (joint, head of household, surviving spouse) and b. (7) (single, separate), taxable years from 2020:
rows (over, tax at that point in cents, rate in thousandths of a per cent). Result in cents. -/
def njTaxCents (joint : Bool) (ti : Int) : Int :=
  let rows : List (Int × Int × Int) :=
    if joint then [(0, 0, 1400), (20000, 28000, 1750), (50000, 80500, 2450), (70000, 129550, 3500), (80000, 164500, 5525),
      (150000, 551250, 6370), (500000, 2780750, 8970), (1000000, 7265750, 10750)]
    else [(0, 0, 1400), (20000, 28000, 1750), (35000, 54250, 3500), (40000, 71750, 5525), (75000, 265125, 6370),
      (500000, 2972375, 8970), (1000000, 7457375, 10750)]
  let x := pos ti
  let r := (rows.filter (fun (lo, _, _) => lo ≤ x)).getLastD (0, 0, 0)
  r.2.1 + divR .down ((x - r.1) * r.2.2) 1000

def njTax (joint : Bool) (ti : Int) : Int := divR .down (njTaxCents joint ti) 100

/-- IRC § 21 (a) (2), (c) as applicable for the year (2026: Pub. L. 119-21 § 70405 (b)): the federal credit allowed. -/
def fedCareCredit (y : Nat) (married : Bool) (agi expenses : Int) (nQual : Nat) (lowEarn : Int) : Int :=
  let s1 := (pos (agi - 15000) + 1999) / 2000
  let pct : Int :=
    if y ≥ 2026 then
      let p1 := max 35 (50 - s1)
      let thr : Int := if married then 150000 else 75000
      let w : Int := if married then 4000 else 2000
      max 20 (p1 - (pos (agi - thr) + w - 1) / w)
    else max 20 (35 - s1)
  let cap : Int := if nQual ≥ 2 then 6000 else if nQual == 1 then 3000 else 0
  divR .down (min (pos expenses) (min cap lowEarn) * pct) 100

/-- Federal earned income credit of the input (IRC § 32, the federal model), as in `UsGlobal.NyPit.fedEitc?`. -/
def fedEitc? (g : CanonGlobal) (raw : Json) : Option Int :=
  let a := routedAdd g
  let adj := fun (i d c r : Int) => (i + a.interest, d + a.dividends, c + a.capitalGains, r + a.rentalIncome)
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let (i, d, cg, r) := adj c.interest c.dividends c.capitalGains c.rentalIncome
      some (Compare26.Us.compute { c with interest := i, dividends := d, capitalGains := cg, rentalIncome := r }).eitc
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let (i, d, cg, r) := adj c.interest c.dividends c.capitalGains c.rentalIncome
      some (Compare.Us.compute { c with interest := i, dividends := d, capitalGains := cg, rentalIncome := r }).eitc
  else none

/-- The federal EIC the filer would have with every adult's age set into the federal range (25 to 64): used for the
NJEITC of filers without a qualifying child who meet every federal requirement but the age (NJ-1040 line 58). -/
def fedEitcAgeMet? (g : CanonGlobal) (raw : Json) : Option Int :=
  let a := routedAdd g
  let fix := fun (ad : Compare26.Adult) => if ad.age < 25 || ad.age > 64 then { ad with age := 30 } else ad
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        adults := c.adults.map fix
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      some (Compare26.Us.compute c).eitc
  else none

def charges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  let mfs : Bool := strField h "filingStatus" == "MFS" || (hh.married && hh.adults.length < 2)
  let married : Bool := hh.married && !mfs
  let hoh : Bool := !married && !mfs && !hh.children.isEmpty
  let joint : Bool := married || hoh
  let filers := if married then hh.adults.take 2 else hh.adults.take 1
  let inc (p : IncomeKind → Bool) : Int := isum ((g.incomes.filter (fun i => p i.kind)).map (·.amount))
  -- 54A:5-1: categories; a net loss in one category is not set against another
  let wages : Int := isum (hh.adults.map (·.wages)) + pos (intField h "contrib403b") + inc (fun k => k == IncomeKind.wages)
  let profits : Int := isum (hh.adults.map (fun a => pos a.selfEmployment)) + pos (inc (fun k => k == IncomeKind.selfEmployment || k == IncomeKind.services))
  let gains : Int := pos hh.capitalGains
  let rents : Int := pos (hh.rentalIncome + inc (fun k => k == IncomeKind.rent || k == IncomeKind.royalty))
  let intDiv : Int := pos (hh.interest + inc (fun k => k == IncomeKind.interest)) + pos (hh.dividends + inc (fun k => k == IncomeKind.dividend))
  -- 54A:5-1 (j): pensions, annuities and IRA withdrawals (NJ-1040 instructions 2025 line 20a), adults[] `iraDistributions` (usbaws7)
  let iraOf := fun (i : Nat) => match h.getObjValD "adults" with
    | .arr a => (match a.toList.drop i with | x :: _ => pos (intField x "iraDistributions") | [] => 0) | _ => 0
  let nAd : Nat := hh.adults.length
  let iraAll : Int := isum ((List.range nAd).map iraOf)
  let pensions : Int := isum (hh.adults.map (·.pension)) + iraAll + pos (intField h "retirementIncome") + pos (inc (fun k => k == IncomeKind.pension))
  -- United States military pensions and survivor's benefit payments are exempt (NJ-1040 instructions 2025, exempt
  -- income list): keys `militaryPension` / `militaryRetirement` (household or adult), within the pensions given
  let milKey := fun (k : String) => pos (intField h k) + (match h.getObjValD "adults" with
    | .arr a => isum (a.toList.map (fun x => pos (intField x k))) | _ => 0)
  let milPen : Int := min (milKey "militaryPension" + milKey "militaryRetirement") (pos pensions)
  let pensions := pensions - milPen
  let gross0 : Int := pos wages + profits + gains + rents + intDiv + pos pensions
  -- 54A:6-10 b. (1), (2): pension exclusion at 62 or over (or disabled), by gross income
  let elig : Int := isum ((filers.filter (fun a => a.age ≥ 62 || boolField h "disabled")).map (fun a => pos a.pension))
    + isum (((List.range filers.length).zip filers).map (fun (i, a) => if a.age ≥ 62 || boolField h "disabled" then iraOf i else 0))
    + (if filers.any (fun a => a.age ≥ 62) then pos (intField h "retirementIncome") else 0)
  let pensionExcl : Int :=
    if gross0 ≤ 100000 then min elig (if married then 100000 else if mfs then 50000 else 75000)
    else if gross0 ≤ 125000 then divR .down (elig * (if married then 5000 else if mfs then 2500 else 3750)) 10000
    else if gross0 ≤ 150000 then divR .down (elig * (if married then 2500 else if mfs then 1250 else 1875)) 10000
    else 0
  let gross := gross0 - pensionExcl
  -- 54A:2-4: no tax at or below $10,000 (single, separate) or $20,000 (joint, head of household)
  let exempt : Bool := gross ≤ (if joint then 20000 else 10000)
  -- 54A:3-1 (a), (b)
  let nSen : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (if boolField h "blind" || boolField h "disabled" then 1 else 0) + (if married && boolField h "spouseBlind" then 1 else 0)
  let exemptions : Int := 1000 + (if married then 1000 else 0) + 1500 * hh.children.length + 1000 * nSen + 1000 * nBlind
    + (if boolField h "veteran" then 6000 else 0) + (if married && boolField h "spouseVeteran" then 6000 else 0)
    -- NJ-1040 instructions 2025 line 12: "an additional $1,000 exemption for each dependent student" (under 22,
    -- full time, part of five months at an accredited school, half the costs paid): key `njCollegeStudents` (number)
    + 1000 * min (pos (intField h "njCollegeStudents")) hh.children.length
  let medical : Int := pos (pos (intField h "medicalExpenses") - divR .down (gross * 2) 100)
  let ptPaid : Int := pos (intField h "propertyTaxPaid")
  -- NJ-1040 instructions 2025 lines 37a-37c: "If your gross income was $200,000 or less": NJBEST contributions to
  -- $10,000, NJCLASS principal and interest to $2,500, New Jersey tuition to $10,000 (keys `njbestContrib`,
  -- `njclassPaid`, `njTuitionPaid`; 2026 carried from the 2025 form)
  let college : Int := if gross > 200000 then 0 else
    min (pos (intField h "njbestContrib")) 10000 + min (pos (intField h "njclassPaid")) 2500 + min (pos (intField h "njTuitionPaid")) 10000
  let tiNoPt := pos (gross - exemptions - medical - college)
  let tiPt := pos (tiNoPt - min ptPaid 15000)
  let taxNoPt := if exempt then 0 else njTax joint tiNoPt
  let taxPt := if exempt then 0 else njTax joint tiPt
  -- 54A:3A-20 a.: the $50 credit may be taken instead of the deduction
  let useCredit : Bool := ptPaid > 0 && taxNoPt - taxPt < 50
  let ti := if ptPaid > 0 && !useCredit then tiPt else tiNoPt
  let tax := if useCredit then taxNoPt else taxPt
  let ptCredit : Int := if useCredit then (if mfs then 25 else 50) else 0
  -- 54A:4-1 (b)
  let osInc := min (pos (intField h "otherStateIncome" gross)) (pos gross)
  let osCr : Int := if gross ≤ 0 then 0 else min (pos (intField h "otherStateTaxPaid")) (divR .down (tax * osInc) gross)
  -- 54A:4-17
  let nQual : Nat := (hh.children.filter (fun c => c.age < 13)).length
  let earns : List Int := filers.map (fun a => pos (a.wages + a.selfEmployment))
  let lowEarn : Int := earns.foldl min (earns.headD 0)
  let fedCare := fedCareCredit y married (gross0 - pos (intField h "contrib403b")) (intField h "childCareExpenses") nQual lowEarn
  let careShare : Int := if ti ≤ 30000 then 50 else if ti ≤ 60000 then 40 else if ti ≤ 90000 then 30
    else if ti ≤ 120000 then 20 else if ti ≤ 150000 then 10 else 0
  let careCr : Int := if mfs then 0 else divR .down (fedCare * careShare) 100
  -- NJ-1040 instructions 2025 (nj.gov/treasury/taxation/pdf/current/1040i.pdf, sha256 948d2553c5c6a54c), line 58:
  -- "The NJEITC is 40% of the federal EIC." Line 65: "If your taxable income is $80,000 or less, you are eligible for a
  -- credit for each dependent who is age 5 or younger on the last day of the tax year" ($1,000 to $30,000, $800 to
  -- $40,000, $600 to $50,000, $400 to $60,000, $200 to $80,000; not for married filing separately). Both lines are
  -- payments (line 66), so refundable. 2026: the same figures (carried from the 2025 form; 2026 form not read).
  let fedE : Int := if mfs then 0 else pos ((fedEitc? g g.raw).getD 0)
  -- line 58: no qualifying child, at least 18, all federal requirements met except the age: "enter $260"
  -- (2025 figure; 2026 carried from the 2025 form)
  let ageOnly : Bool := !mfs && !boolField h "claimedAsDependent" && fedE == 0 && hh.children.isEmpty && filers.all (fun a => a.age ≥ 18)
    && filers.any (fun a => a.age < 25 || a.age > 64) && pos ((fedEitcAgeMet? g g.raw).getD 0) > 0
  let njEitc : Int := if ageOnly then 260 else divR .down (fedE * 40) 100
  let nYoung : Int := (hh.children.filter (fun c => c.age ≤ 5)).length
  let ctcPer : Int := if ti ≤ 30000 then 1000 else if ti ≤ 40000 then 800 else if ti ≤ 50000 then 600
    else if ti ≤ 60000 then 400 else if ti ≤ 80000 then 200 else 0
  let njCtc : Int := if mfs || y < 2025 then 0 else nYoung * ctcPer
  -- NJ-1040NR instructions 2025 (nj.gov/treasury/taxation/pdf/current/1040nri.pdf, sha256 53c2f31419964229), nonresident:
  -- column A "income from everywhere", column B "income from New Jersey sources"; line 41 "Divide the amount on line 29,
  -- column B by the amount on line 29, column A. Carry your result to four decimal places"; line 42 "Multiply the amount
  -- on line 40 by the income percentage". Lines 30-38 carry no property tax deduction; lines 43-45 (sheltered workshop,
  -- Gold Star counseling, organ donor employer) are the only credits, not modelled. Filing threshold on line 29, column A.
  -- Keys `njSourceIncome` / `njSourceWages`; absent: wages and self-employment income are read as New Jersey source.
  -- 2026: carried from the 2025 form. Part-year residents not modelled.
  let a0 := (match h.getObjValD "adults" with | Json.arr xs => xs.toList | _ => []).head?.getD Json.null
  let resident : Bool := boolField h "njResident" (boolField h "resident" true) && !boolField h "nonresident"
    && (a0.getObjValD "resident") != Json.bool false && (a0.getObjValD "taxResident") != Json.bool false
  let srcDefault : Int := isum (hh.adults.map (fun a => a.wages + a.selfEmployment))
  let src : Int := pos (intField h "njSourceIncome" (intField h "njSourceWages" srcDefault))
  let pct : Int := if gross ≤ 0 then 0 else divR .halfUp (src * 10000) gross
  let nrTax : Int := if exempt then 0 else divR .down (njTax joint tiNoPt * pct) 10000
  if !resident then
  [charge .pit "New Jersey gross income tax (nonresident)" gross (fun _ => tiNoPt) (fun _ => nrTax) (level := .state)
    (statute := "NJ-1040NR instructions 2025 lines 39-42 (statute text of 54A:5-8 not held) (tax on taxable income from everywhere times the income percentage, New Jersey-source gross income over gross income, four decimals); 54A:2-1 rates; 54A:2-4 threshold on income from everywhere; resident credits not allowed; not modelled: part-year residents, lines 43-45 credits")]
  else
  [charge .pit "New Jersey gross income tax" gross (fun _ => ti) (fun _ => tax)
    (credit := min tax osCr + ptCredit + careCr + njEitc + njCtc) (refundable := true) (level := .state)
    (statute := s!"N.J.S. 54A:2-1 {if joint then "a." else "b."} (7) (1.4 %-10.75 %), 54A:2-4 (no tax at or below the threshold), 54A:3-1 (exemptions $1,000, dependants $1,500, 65+ and blind/disabled $1,000, veteran $6,000), 54A:3-3 (medical over 2 %), 54A:3A-17, 3A-20 (property tax deduction or $50 credit), 54A:4-1 (other states), 54A:4-17 (child care), 54A:5-1 (categories, no cross-category loss), 54A:6-2 (Social Security), 54A:6-10 b. (pension exclusion), 54A:6-21 (401(k) only), 54A:3-10 to 3-12 (college deductions), 54A:3-1 (b) college-student exemption. NJEITC 40 % of federal EIC (NJ-1040 line 58), child tax credit by taxable income to $80,000 (line 65); NJEITC $260 for filers without a qualifying child who fail only the federal age test; not modelled: separated married filing separately, other exemptions added after the 2021 text")]

/-- New Jersey sales tax (N.J.S. 54:32B) on purchases[] with `salesTaxState` "NJ": 54:32B-3 6.625 % from 2018;
54:32B-8.2 food and food ingredients sold for consumption off the premises exempt, but not candy or soft drinks
(`category` "food", "candy", "softDrink"); 54:32B-8.4 a. clothing and footwear exempt, but not fur clothing, accessories,
sport or protective equipment (`category` "clothing" exempt; "fur", "accessory" taxed). Other exemptions, the use tax,
reduced zone rates and services are not modelled here. -/
def salesCharges (g : CanonGlobal) : List Charge :=
  let ps : List Json := match g.raw.getObjValD "purchases" with | .arr a => a.toList | _ => []
  ps.zipIdx.filterMap fun (p, i) =>
    if strField p "salesTaxState" != "NJ" then none else
    let cat := strField p "category"
    let price := pos (intField p "price")
    let base : Int := if cat == "food" || cat == "clothing" then 0 else price
    some (charge .salesTax "New Jersey sales tax" base id (fun b => divR .halfUp (b * 6625) 100000) (event := s!"purchase {i + 1}") (level := .state)
      (statute := s!"N.J.S. 54:32B-3 (6.625 % from 2018), 54:32B-8.2 (food; candy and soft drinks taxed), 54:32B-8.4 (clothing; fur and accessories taxed); category {cat}"))

end UsGlobal.NjPit

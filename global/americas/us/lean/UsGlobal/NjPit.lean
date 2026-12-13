import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  let mfs : Bool := TaxKernel.K.«filingStatus».str h == "MFS" || (hh.married && hh.adults.length < 2)
  let married : Bool := hh.married && !mfs
  let hoh : Bool := !married && !mfs && !hh.children.isEmpty
  let joint : Bool := married || hoh
  let filers := if married then hh.adults.take 2 else hh.adults.take 1
  let inc (p : IncomeKind → Bool) : Int := isum ((g.incomes.filter (fun i => p i.kind)).map (·.amount))
  -- 54A:5-1: categories; a net loss in one category is not set against another
  let wages : Int := isum (hh.adults.map (·.wages)) + pos (TaxKernel.K.«contrib403b».int h) + inc (fun k => k == IncomeKind.wages)
  let profits : Int := isum (hh.adults.map (fun a => pos a.selfEmployment)) + pos (inc (fun k => k == IncomeKind.selfEmployment || k == IncomeKind.services))
  let gains : Int := pos hh.capitalGains
  let rents : Int := pos (hh.rentalIncome + inc (fun k => k == IncomeKind.rent || k == IncomeKind.royalty))
  let intDiv : Int := pos (hh.interest + inc (fun k => k == IncomeKind.interest)) + pos (hh.dividends + inc (fun k => k == IncomeKind.dividend))
  -- 54A:5-1 (j): pensions, annuities and IRA withdrawals (NJ-1040 instructions 2025 line 20a), adults[] `iraDistributions` (usbaws7)
  let iraOf := fun (i : Nat) => match h.getObjValD TaxKernel.K.«adults».name with
    | .arr a => (match a.toList.drop i with | x :: _ => pos (TaxKernel.K.«iraDistributions».int x) | [] => 0) | _ => 0
  let nAd : Nat := hh.adults.length
  let iraAll : Int := isum ((List.range nAd).map iraOf)
  let pensions : Int := isum (hh.adults.map (·.pension)) + iraAll + pos (TaxKernel.K.«retirementIncome».int h) + pos (inc (fun k => k == IncomeKind.pension))
  -- United States military pensions and survivor's benefit payments are exempt (NJ-1040 instructions 2025, exempt
  -- income list): keys `militaryPension` / `militaryRetirement` (household or adult), within the pensions given
  let milKey := fun (k : String) => pos (intField h k) + (match h.getObjValD TaxKernel.K.«adults».name with
    | .arr a => isum (a.toList.map (fun x => pos (intField x k))) | _ => 0)
  let milPen : Int := min (milKey "militaryPension" + milKey "militaryRetirement") (pos pensions)
  let pensions := pensions - milPen
  let gross0 : Int := pos wages + profits + gains + rents + intDiv + pos pensions
  -- 54A:6-10 b. (1), (2): pension exclusion at 62 or over (or disabled), by gross income
  let elig : Int := isum ((filers.filter (fun a => a.age ≥ 62 || TaxKernel.K.«disabled».bool h)).map (fun a => pos a.pension))
    + isum (((List.range filers.length).zip filers).map (fun (i, a) => if a.age ≥ 62 || TaxKernel.K.«disabled».bool h then iraOf i else 0))
    + (if filers.any (fun a => a.age ≥ 62) then pos (TaxKernel.K.«retirementIncome».int h) else 0)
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
  let nBlind : Int := (if TaxKernel.K.«blind».bool h || TaxKernel.K.«disabled».bool h then 1 else 0) + (if married && TaxKernel.K.«spouseBlind».bool h then 1 else 0)
  let exemptions : Int := 1000 + (if married then 1000 else 0) + 1500 * hh.children.length + 1000 * nSen + 1000 * nBlind
    + (if TaxKernel.K.«veteran».bool h then 6000 else 0) + (if married && TaxKernel.K.«spouseVeteran».bool h then 6000 else 0)
    -- NJ-1040 instructions 2025 line 12: "an additional $1,000 exemption for each dependent student" (under 22,
    -- full time, part of five months at an accredited school, half the costs paid): key `njCollegeStudents` (number)
    + 1000 * min (pos (TaxKernel.K.«njCollegeStudents».int h)) hh.children.length
  let medical : Int := pos (pos (TaxKernel.K.«medicalExpenses».int h) - divR .down (gross * 2) 100)
  let ptPaid : Int := pos (TaxKernel.K.«propertyTaxPaid».int h)
  -- NJ-1040 instructions 2025 lines 37a-37c: "If your gross income was $200,000 or less": NJBEST contributions to
  -- $10,000, NJCLASS principal and interest to $2,500, New Jersey tuition to $10,000 (keys `njbestContrib`,
  -- `njclassPaid`, `njTuitionPaid`; 2026 carried from the 2025 form)
  let college : Int := if gross > 200000 then 0 else
    min (pos (TaxKernel.K.«njbestContrib».int h)) 10000 + min (pos (TaxKernel.K.«njclassPaid».int h)) 2500 + min (pos (TaxKernel.K.«njTuitionPaid».int h)) 10000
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
  let osInc := min (pos (TaxKernel.K.«otherStateIncome».int h gross)) (pos gross)
  let osCr : Int := if gross ≤ 0 then 0 else min (pos (TaxKernel.K.«otherStateTaxPaid».int h)) (divR .down (tax * osInc) gross)
  -- 54A:4-17
  let nQual : Nat := (hh.children.filter (fun c => c.age < 13)).length
  let earns : List Int := filers.map (fun a => pos (a.wages + a.selfEmployment))
  let lowEarn : Int := earns.foldl min (earns.headD 0)
  let fedCare := fedCareCredit y married (gross0 - pos (TaxKernel.K.«contrib403b».int h)) (TaxKernel.K.«childCareExpenses».int h) nQual lowEarn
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
  let ageOnly : Bool := !mfs && !TaxKernel.K.«claimedAsDependent».bool h && fedE == 0 && hh.children.isEmpty && filers.all (fun a => a.age ≥ 18)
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
  let a0 := (match h.getObjValD TaxKernel.K.«adults».name with | Json.arr xs => xs.toList | _ => []).head?.getD Json.null
  let resident : Bool := TaxKernel.K.«njResident».bool h (TaxKernel.K.«resident».bool h true) && !TaxKernel.K.«nonresident».bool h
    && (a0.getObjValD TaxKernel.K.«resident».name) != Json.bool false && (a0.getObjValD TaxKernel.K.«taxResident».name) != Json.bool false
  let srcDefault : Int := isum (hh.adults.map (fun a => a.wages + a.selfEmployment))
  let src : Int := pos (TaxKernel.K.«njSourceIncome».int h (TaxKernel.K.«njSourceWages».int h srcDefault))
  let pct : Int := if gross ≤ 0 then 0 else divR .halfUp (src * 10000) gross
  let nrTax : Int := if exempt then 0 else divR .down (njTax joint tiNoPt * pct) 10000
  -- N.J.S.A. 54A:11-3 (NJ Health Insurance Market Preservation Act; NJ-1040 2025 instructions Worksheet L,
  -- nj.gov/treasury/taxation/pdf/current/1040i.pdf; 2026 bronze-plan monthly premium $409/person up to 5
  -- persons = $4,908-$24,540/yr from nj.gov/treasury/taxation/estimate-calc-2026.shtml):
  -- Shared Responsibility Payment for residents lacking minimum essential coverage (key `uninsuredMonths`, 2026+).
  -- Exempt at or below NJ filing threshold ($10,000 single/MFS, $20,000 MFJ/HoH/QW); otherwise lesser of
  -- state bronze-plan cap or greater of 2.5% of excess income over threshold or flat rate ($695/adult,
  -- $347.50/child, capped at $2,085/yr), prorated by uninsuredMonths/12.
  let uninsMos : Int := min 12 (pos (TaxKernel.K.«uninsuredMonths».int h))
  let srpCharges : List Charge :=
    if !resident || y < 2026 || uninsMos ≤ 0 then [] else
    let srpThr : Int := if joint then 20000 else 10000
    let srpInc : Int := if gross > 0 then gross else pos (TaxKernel.K.«wages».int h) + pos (TaxKernel.K.«income».int h)
    let srpExcess : Int := pos (srpInc - srpThr)
    let srpDue : Int :=
      if srpInc ≤ srpThr then 0 else
      let incAmt : Int := divR .halfUp (srpExcess * 25 * uninsMos) (1000 * 12)
      let nAdSrp : Int := max 1 filers.length
      let nChSrp : Int := hh.children.length
      let flatYrCents : Int := min 208500 (69500 * nAdSrp + 34750 * nChSrp)
      let flatAmt : Int := divR .halfUp (flatYrCents * uninsMos) (100 * 12)
      let hhSz : Int := min 5 (nAdSrp + nChSrp)
      let bronzeCap : Int := 409 * hhSz * uninsMos
      min bronzeCap (max incAmt flatAmt)
    [charge .other "New Jersey health insurance shared responsibility payment" srpInc (fun _ => srpExcess) (fun _ => srpDue)
      (level := .state)
      (statute := "N.J.S.A. 54A:11-3 (greater of 2.5% excess income over NJ filing threshold or $695/adult, $347.50/child max $2,085, capped at 2026 NJ bronze plan $409/mo per person up to 5)")]

  if !resident then
  [charge .pit "New Jersey gross income tax (nonresident)" gross (fun _ => tiNoPt) (fun _ => nrTax) (level := .state)
    (statute := "NJ-1040NR instructions 2025 lines 39-42 (statute text of 54A:5-8 not held) (tax on taxable income from everywhere times the income percentage, New Jersey-source gross income over gross income, four decimals); 54A:2-1 rates; 54A:2-4 threshold on income from everywhere; resident credits not allowed; not modelled: part-year residents, lines 43-45 credits")]
  else
  [charge .pit "New Jersey gross income tax" gross (fun _ => ti) (fun _ => tax)
    (credit := min tax osCr + ptCredit + careCr + njEitc + njCtc) (refundable := true) (level := .state)
    (statute := s!"N.J.S. 54A:2-1 {if joint then "a." else "b."} (7) (1.4 %-10.75 %), 54A:2-4 (no tax at or below the threshold), 54A:3-1 (exemptions $1,000, dependants $1,500, 65+ and blind/disabled $1,000, veteran $6,000), 54A:3-3 (medical over 2 %), 54A:3A-17, 3A-20 (property tax deduction or $50 credit), 54A:4-1 (other states), 54A:4-17 (child care), 54A:5-1 (categories, no cross-category loss), 54A:6-2 (Social Security), 54A:6-10 b. (pension exclusion), 54A:6-21 (401(k) only), 54A:3-10 to 3-12 (college deductions), 54A:3-1 (b) college-student exemption. NJEITC 40 % of federal EIC (NJ-1040 line 58), child tax credit by taxable income to $80,000 (line 65); NJEITC $260 for filers without a qualifying child who fail only the federal age test; not modelled: separated married filing separately, other exemptions added after the 2021 text")] ++ srpCharges

/-- New Jersey sales tax (N.J.S. 54:32B) on purchases[] with `salesTaxState` "NJ": 54:32B-3 6.625 % from 2018;
54:32B-8.2 food and food ingredients sold for consumption off the premises exempt, but not candy or soft drinks
(`category` "food", "candy", "softDrink"); 54:32B-8.4 a. clothing and footwear exempt, but not fur clothing, accessories,
sport or protective equipment (`category` "clothing" exempt; "fur", "accessory" taxed). Other exemptions, the use tax,
reduced zone rates and services are not modelled here. -/

private def njSrcs (g : CanonGlobal) : List Json :=
  [g.household.raw, g.raw.getObjValD TaxKernel.K.«company».name, g.raw]

private def njHasKey (g : CanonGlobal) (k : String) : Bool :=
  (njSrcs g).any (fun o => o.getObjValD k != Json.null)

private def njInt (g : CanonGlobal) (k : String) (d : Int := 0) : Int :=
  match (njSrcs g).find? (fun o => o.getObjValD k != Json.null) with
  | some o => intField o k d
  | none => d

private def njStr (g : CanonGlobal) (k : String) (d : String := "") : String :=
  match (njSrcs g).find? (fun o => o.getObjValD k != Json.null) with
  | some o => strField o k d
  | none => d

private def njBool (g : CanonGlobal) (k : String) (d : Bool := false) : Bool :=
  match (njSrcs g).find? (fun o => o.getObjValD k != Json.null) with
  | some o => boolField o k d
  | none => d

/-- Read a tax rate JSON number (fraction like 0.04 or percent like 4 or 6.625) as parts per 100,000. -/
private def njRateIn100k (g : CanonGlobal) (k : String) : Int :=
  match (njSrcs g).find? (fun o => o.getObjValD k != Json.null) with
  | some o =>
    match o.getObjValD k with
    | .num n =>
      let m : Int := n.mantissa
      let denom : Int := (10 : Int) ^ n.exponent
      if m ≤ 0 then 0
      else if m < denom then divR .halfUp (m * 100000) denom
      else divR .halfUp (m * 1000) denom
    | _ => 0
  | none => 0

/-- Dedicated-key New Jersey rules (tax year 2026; ZEV schedule 2025-2026) invoked via `salesCharges`.
Each charge activates only when its dedicated input key is present, leaving all other inputs unchanged. -/
def extraCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  let st := njStr g "usState"
  let isNj := st == "NJ"
  -- N.J.S.A. 54A:8-9 (Form GIT/REP-1, nj.gov/treasury/taxation/pdf/other_forms/tgi-ee/gitrep1.pdf):
  -- Nonresident sale of NJ real property: estimated tax payment at closing equal to greater of 10.75% of gain
  -- or 2% of consideration (exempt if total consideration <= $1,000).
  let gitRep : List Charge :=
    if y ≥ 2026 && njStr g "propertyState" == "NJ" && njHasKey g "salePrice" && (!isNj || njBool g "nonresident") then
      let price := pos (njInt g "salePrice")
      let gain := pos (njInt g "capitalGain" (njInt g "gain"))
      let est : Int :=
        if price ≤ 1000 then 0
        else max (divR .halfUp (gain * 1075) 10000) (divR .halfUp (price * 2) 100)
      [charge .pit "New Jersey nonresident real property estimated tax (GIT/REP)" price (fun _ => gain) (fun _ => est)
        (level := .state)
        (statute := "N.J.S.A. 54A:8-9 (Form GIT/REP-1: greater of 10.75% of gain or 2% of consideration; exempt <= $1,000)")]
    else []
  -- N.J.S.A. 54:32B-6; 54:32B-11(6) (NJ Sales Tax Guide S&U-4, nj.gov/treasury/taxation/pdf/pubs/sales/su4.pdf):
  -- Statewide Use Tax at 6.625% on out-of-state taxable purchases used in NJ, less credit for sales tax paid
  -- to another state (net rate = max(0, 6.625% - otherStateTaxRate)).
  let useTax : List Charge :=
    if y ≥ 2026 && isNj && njHasKey g TaxKernel.K.«outOfStatePurchases».name then
      let amt := pos (njInt g TaxKernel.K.«outOfStatePurchases».name)
      let otherR := njRateIn100k g "otherStateTaxRate"
      let netR := pos (6625 - otherR)
      [charge .salesTax "New Jersey use tax" amt id (fun b => divR .halfUp (b * netR) 100000)
        (level := .state)
        (statute := "N.J.S.A. 54:32B-6, 54:32B-11(6) (6.625% use tax less credit for sales tax paid to another state)")]
    else []
  -- N.J.S.A. 52:27H-80, 54:32B-8.45 (UEZ & Salem County 3.3125% half-rate);
  -- N.J.S.A. 54:32B-8.1, 54:32B-8.44 (exempt Rx/OTC drugs, feminine hygiene, diapers, household disposable paper);
  -- N.J.S.A. 54:32B-8.32 (P.L. 2024, c. 64, eff. Jan 1, 2025: exempt investment metal bullion and investment coins >= $1,000 FMV).
  let retailTax : List Charge :=
    if y ≥ 2026 && isNj && njHasKey g "retailPurchase" then
      let amt := pos (njInt g "retailPurchase")
      let item := (njStr g "itemType").toLower
      let zone := (njStr g "zone").toLower
      let exemptItem : Bool :=
        item == "otcdrugs" || item == "prescriptiondrugs" || item == "rxdrugs"
        || item == "femininehygiene" || item == "diapers"
        || item == "householdpaper" || item == "disposablepaper"
        || item == "investmentbullion" || item == "metalbullion"
        || ((item == "investmentcoin" || item == "investmentcoins") && amt ≥ 1000)
      let halfZone : Bool := zone == "uez" || zone == "salem" || zone == "salemcounty"
      let rate1M : Int := if exemptItem then 0 else if halfZone then 33125 else 66250
      let base : Int := if exemptItem then 0 else amt
      [charge .salesTax "New Jersey retail sales tax" base id (fun b => divR .halfUp (b * rate1M) 1000000)
        (level := .state)
        (statute := "N.J.S.A. 52:27H-80, 54:32B-8.45 (3.3125% UEZ/Salem half-rate); 54:32B-8.1, 54:32B-8.44 (OTC/Rx drugs, feminine hygiene, diapers, household paper exempt); 54:32B-8.32 / P.L. 2024, c. 64 (investment bullion and coins >= $1,000 exempt)")]
    else []
  -- N.J.S.A. 54:32B-8.55 (P.L. 2024, c. 19; nj.gov/treasury/taxation/zevnotice.shtml):
  -- Zero Emission Vehicle exemption repealed: 0% before 2024-10-01, 3.3125% 2024-10-01 to 2025-06-30, 6.625% from 2025-07-01 onward and all 2026.
  let zevTax : List Charge :=
    if y ≥ 2025 && isNj && njHasKey g "vehicleType" && njHasKey g "purchasePrice" then
      let vtype := (njStr g "vehicleType").toUpper
      let price := pos (njInt g "purchasePrice")
      let pdate := njStr g "purchaseDate"
      let rate1M : Int :=
        if vtype == "ZEV" then
          if pdate != "" then
            if pdate < "2024-10-01" then 0
            else if pdate < "2025-07-01" then 33125
            else 66250
          else 66250
        else 66250
      [charge .salesTax "New Jersey vehicle sales tax" price id (fun b => divR .halfUp (b * rate1M) 1000000)
        (level := .state)
        (statute := "N.J.S.A. 54:32B-8.55 (P.L. 2024, c. 19: ZEV sales tax 3.3125% Oct 2024-Jun 2025, 6.625% Jul 2025 onward and 2026)")]
    else []
  -- N.J.S.A. 54:32B-8.56 (Technical Bulletin TB-51R, nj.gov/treasury/taxation/pdf/pubs/tb/tb51r.pdf):
  -- Prewritten software taxable at 6.625%, except electronically delivered software used directly and exclusively in business.
  let softTax : List Charge :=
    if y ≥ 2026 && isNj && njHasKey g "softwarePurchase" then
      let amt := pos (njInt g "softwarePurchase")
      let exemptSoft : Bool := njBool g "electronicDelivery" false && njBool g "businessUse" false
      let base : Int := if exemptSoft then 0 else amt
      [charge .salesTax "New Jersey software sales tax" base id (fun b => divR .halfUp (b * 6625) 100000)
        (level := .state)
        (statute := "N.J.S.A. 54:32B-8.56 (TB-51R: prewritten software 6.625%; electronically delivered business-use software exempt)")]
    else []
  -- N.J.S.A. 54:32B-3(b) (S&U-4 and S&U-3): enumerated services taxable at 6.625%; real property capital improvements exempt.
  let svcTax : List Charge :=
    if y ≥ 2026 && isNj && njHasKey g "serviceAmount" && njHasKey g "serviceType" then
      let amt := pos (njInt g "serviceAmount")
      let stype := (njStr g "serviceType").toLower
      let taxable : Bool :=
        stype == "landscaping" || stype == "repairs" || stype == "repair"
        || stype == "telecom" || stype == "telecommunications"
        || stype == "parking" || stype == "storage"
        || stype == "security" || stype == "alarmmonitoring" || stype == "investigation"
      let base : Int := if taxable then amt else 0
      [charge .salesTax "New Jersey service sales tax" base id (fun b => divR .halfUp (b * 6625) 100000)
        (level := .state)
        (statute := "N.J.S.A. 54:32B-3(b) (S&U-4, S&U-3: enumerated services taxable at 6.625%; capital improvements exempt)")]
    else []
  -- N.J.S.A. 54:32B-3.5 (nj.gov/treasury/taxation/remotesellers.shtml):
  -- Remote seller economic nexus: NJ gross revenue > $100,000 or >= 200 separate transactions; marketplace facilitators collect on all marketplace sales.
  let remoteTax : List Charge :=
    if y ≥ 2026 && isNj && (njBool g "remoteSeller" false || njBool g "marketplaceFacilitator" false) && njHasKey g "njGrossSales" then
      let sales := pos (njInt g "njGrossSales")
      let txns := pos (njInt g "njTransactions")
      let hasNexus : Bool := njBool g "marketplaceFacilitator" false || sales > 100000 || txns ≥ 200
      let base : Int := if hasNexus then sales else 0
      [charge .salesTax "New Jersey remote seller sales tax" base id (fun b => divR .halfUp (b * 6625) 100000)
        (level := .state)
        (statute := "N.J.S.A. 54:32B-3.5 (remote seller nexus: NJ gross revenue > $100,000 or >= 200 transactions; marketplace facilitators)")]
    else []
  gitRep ++ useTax ++ retailTax ++ zevTax ++ softTax ++ svcTax ++ remoteTax

def salesCharges (g : CanonGlobal) : List Charge :=
  let ps : List Json := match g.raw.getObjValD TaxKernel.K.«purchases».name with | .arr a => a.toList | _ => []
  let pCharges := ps.zipIdx.filterMap fun (p, i) =>
    if TaxKernel.K.«salesTaxState».str p != "NJ" then none else
    let cat := TaxKernel.K.«category».str p
    let price := pos (TaxKernel.K.«price».int p)
    let base : Int := if cat == "food" || cat == "clothing" then 0 else price
    some (charge .salesTax "New Jersey sales tax" base id (fun b => divR .halfUp (b * 6625) 100000) (event := s!"purchase {i + 1}") (level := .state)
      (statute := s!"N.J.S. 54:32B-3 (6.625 % from 2018), 54:32B-8.2 (food; candy and soft drinks taxed), 54:32B-8.4 (clothing; fur and accessories taxed); category {cat}"))
  pCharges ++ extraCharges g

end UsGlobal.NjPit

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored N.J.S.A. 54A:2-1 rows (UsGlobal/Anchors.lean); not the model's output)
/- N.J.S.A. 54A:2-1 b. (single, separate): 1.4 % to $20,000; 1.75 % to $35,000; 3.5 % to $40,000; 5.525 % to $75,000;
   6.37 % to $500,000; 8.97 % to $1,000,000; 10.75 % above. 20,000 -> 280; 42,000 -> 280 + 262.50 + 175 + 110.50 = 828.
   a. (joint, head of household, surviving spouse): 1.4 % to $20,000; 1.75 % to $50,000; 2.45 % to $70,000; 3.5 % to
   $80,000; 5.525 % to $150,000; ... 50,000 -> 280 + 525 = 805; 80,000 -> 805 + 490 + 350 = 1,645;
   100,000 -> 1,645 + 5.525 % x 20,000 = 1,645 + 1,105 = 2,750. -/
-- provenance: statute (N.J.S.A. 54A:2-1 a. (7), b. (7), via anchors anchor_UsGlobal_njTaxCents_nj_a / anchor_UsGlobal_njTaxCents_nj_b)
#guard [UsGlobal.NjPit.njTax false 20000, UsGlobal.NjPit.njTax false 42000] == [280, 828]
#guard [UsGlobal.NjPit.njTax true 50000, UsGlobal.NjPit.njTax true 80000, UsGlobal.NjPit.njTax true 100000] == [805, 1645, 2750]
-- B7 statute tests: end

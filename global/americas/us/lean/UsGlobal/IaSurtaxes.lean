import UsGlobal.Pit
import UsGlobal.StateParams26
/-!
# Iowa 2026 individual income tax refinements, local surtaxes, composite/PTET, and household sales tax

Official text read (legis.iowa.gov Iowa Code 2026, fetched with lawget / held official PDFs):
- §§ 257.21, 257.29, 298.2, 298.14: school district income surtaxes on state individual income tax after nonrefundable
  credits (Form IA 1040 line 18); "cumulative total of the percents of surtax ... shall not exceed twenty percent".
- §§ 422D.1, 422D.2: county emergency medical services income surtax "of up to one percent, on the state individual
  income tax"; cumulative total of school + EMS surtaxes "shall not exceed twenty percent".
- § 422.5(1)(a): 3.8 % flat individual income tax rate (tax years beginning on or after Jan 1, 2025).
- § 422.5(2)(a)-(b), (3)(a)-(c): low-income exclusion ($9,000 single / $13,500 MFJ/HOH/QSS under age 65; $24,000 /
  $32,000 age 65+) and 4.3 % alternate tax for MFJ/HOH/QSS (not available if NOL carryforward elected), plus
  tax-reduction floor so tax cannot reduce net income below the threshold.
- § 422.5(6): foreclosure/forfeiture distressed-sale gain tax cap equal to taxpayer's net worth immediately before
  the transaction (including transfers within 120 days).
- § 422.5(7)(a)-(b): 25 % of separate federal tax on IRC § 402(e) lump-sum distributions; exempt for retirement
  distributions to individuals age 55+, disabled, or surviving spouse.
- § 422.5(11): federal filing status conformity (including head of household and qualifying surviving spouse).
- § 422.9: federal taxable income base (incorporating federal itemized deductions) and pre-2023 Iowa NOL carryovers.
- § 422.16B: mandatory composite return for nonresident pass-through members at maximum § 422.5 rate (3.8 %).
- § 422.16C: elective pass-through entity tax (PTET) at maximum § 422.5 rate (3.8 %), with refundable owner credit
  equal to (1 - 3.8 %) = 96.2 % of Iowa PTET paid on the owner's behalf (§ 422.16C(5)(a)).
- §§ 423.2(1), 423.3(47),(57),(60),(68), 423.14(1)(b): 6 % retail sales tax, statutory exemptions (food/groceries,
  prescription drugs, manufacturing machinery, clothing <$100 during holiday), and third-decimal rounding.
-/
namespace UsGlobal.IaSurtaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- § 422.5(1)(a) 3.8 %, (2)(a) single 9,000 floor, § 422.12(2)(a)(1) 40 credit; federal standard deduction 15,750
(2025) / 16,100 (2026) as in UsGlobal/States.lean iaCharges. -/
def iaSingleTax (year agi : Int) : Int :=
  let ded : Int := if year == 2026 then 16100 else 15750
  let taxable := pos (agi - ded)
  let grossTax := if agi <= 9000 then 0 else min (divR .down (taxable * 380) 10000) (agi - 9000)
  pos (grossTax - min grossTax 40)

def isPtetHh (h : Json) : Bool :=
  boolField h "ptetElection" &&
    let e := (strField h "entity").toLower
    e == "partnership" || e == "s_corp" || e == "scorp" || e == "pass_through" || e == "pte"
      || has h "iowaIncome" || has h "iaPtetIncome"

structure IaRes where
  filing : String
  fedAgi : Int
  stAgi : Int
  taxable : Int
  gross : Int
  exCr : Int
  taxLeft : Int
  credit : Int
  iaNet : Int
  altApplied : Bool
  deriving Inhabited

/-- Iowa 2026 resident individual income tax computation (Iowa Code §§ 422.5, 422.7, 422.9, 422.12, 422.16C). -/
def iaCompute26 (g : CanonGlobal) : Option IaRes := do
  if g.year != 2026 || g.entity != .household then none
  let h := hr g
  if strField h "usState" != "IA" || !boolField h "resident" true then none
  if isPtetHh h then none
  let r ← StateEngine26.engineCompute StateParams26.pIA g
  let f ← StateEngine26.fed26? g g.raw
  let fsRaw := (strField h "filingStatus").toLower
  let isHoh := !g.household.married && (r.filing == "hoh" || boolField h "headOfHousehold"
    || fsRaw == "hoh" || fsRaw == "head_of_household")
  let isQss := !g.household.married && (boolField h "survivingSpouse" || boolField h "qualifyingSurvivingSpouse"
    || fsRaw == "qss" || fsRaw == "surviving_spouse" || fsRaw == "qualifying_surviving_spouse")
  let effFiling := if g.household.married then r.filing else if isQss then "qss" else if isHoh then "hoh" else r.filing
  -- 2026 federal standard deduction delta when headOfHousehold/survivingSpouse flag is set without children
  let hohDelta : Int := if r.filing != "single" then 0 else if isQss then 16100 else if isHoh then 8050 else 0
  let exTot' : Int := r.exemptions + (if r.filing == "single" && (isHoh || isQss) then 40 else 0)
  let fcGain := pos (intField h "foreclosureGain")
  let pre23Nol := pos (intField h "iaPre2023NolCarryover")
  let hasItem := has h "itemizedDeductions"
  let iaMods := r.stAgi - f.ti
  let adjStAgi :=
    if hohDelta == 0 && !hasItem && fcGain == 0 && pre23Nol == 0 then r.stAgi
    else
      let effStd := f.std + hohDelta
      let effItem := if hasItem then max f.itemized (pos (intField h "itemizedDeductions")) else f.itemized
      let effFedTi := pos (f.agi + fcGain - max effStd effItem)
      effFedTi + iaMods - pre23Nol
  let taxable := pos adjStAgi
  let regGross := divR .halfUp (taxable * 380) 10000
  -- § 422.5(2)-(3): low-income exclusion and 4.3% alternate tax on Iowa net income
  let iaNet := pos (f.agi + iaMods + fcGain - pre23Nol)
  let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
  let any65 := filers.any (fun a => a.age >= 65)
  let isJointOrHoh := effFiling == "mfj" || effFiling == "hoh" || effFiling == "qss"
  let thr : Int := if any65 then (if isJointOrHoh then 32000 else 24000) else (if isJointOrHoh then 13500 else 9000)
  let (gross0, altApplied) :=
    if iaNet <= thr then (0, false)
    else if isJointOrHoh && pre23Nol == 0 && !boolField h "nolElection" then
      let altTax := divR .halfUp ((iaNet - thr) * 430) 10000
      let gCap := min regGross (min altTax (iaNet - thr))
      (gCap, gCap < regGross)
    else
      (min regGross (iaNet - thr), false)
  let ex0 := min gross0 exTot'
  let taxLeft0 := pos (gross0 - ex0)
  -- § 422.5(6): distressed sale / foreclosure gain cap at net worth before transaction
  let nwCap := pos (intField h "netWorthBefore") + pos (intField h "assetsTransferred120Days")
  let (taxLeft, gross) :=
    if fcGain > 0 && has h "netWorthBefore" && taxLeft0 > nwCap then (nwCap, nwCap + ex0)
    else (taxLeft0, gross0)
  -- Refundable credits from StateEngine26 (EITC/CDCC) + § 422.16C(5)(a) PTET owner credit (96.2% in 2026)
  let ptetPaid := pos (intField h "iaPtetTaxPaid") + pos (intField h "iaPtetCredit")
  let ptetOwnerCr := if ptetPaid > 0 then divR .halfUp (ptetPaid * 9620) 10000 else 0
  let refCr := pos (r.credit - r.exCr) + ptetOwnerCr
  some {
    filing := effFiling, fedAgi := f.agi, stAgi := adjStAgi, taxable := taxable,
    gross := gross, exCr := ex0, taxLeft := taxLeft, credit := ex0 + refCr,
    iaNet := iaNet, altApplied := altApplied
  }

def pit26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := hr g
  if strField h "usState" != "IA" then [] else
  let mainPit :=
    match iaCompute26 g with
    | none => []
    | some r =>
      match StateEngine26.partYearSource StateParams26.pIA g with
      | some src =>
        if r.stAgi <= 0 then [] else
        let s := min src r.stAgi
        let tax := divR .halfUp (pos r.taxLeft * s) r.stAgi
        [charge .pit "Iowa income tax (part-year resident)" s (fun _ => r.taxable) (fun _ => tax) (level := .state)
          (statute := s!"Iowa Code §§ 422.5, 422.7, 422.12 (2026); part-year ratio_after_credits: full-year taxLeft {r.taxLeft} * {s} / {r.stAgi}")]
      | none =>
        [charge .pit "Iowa income tax" r.stAgi (fun _ => r.taxable) (fun _ => r.gross)
          (credit := r.credit) (refundable := true) (level := .state)
          (statute := s!"Iowa Code §§ 422.5(1)-(3),(6),(11), 422.7, 422.9, 422.12, 422.16C(5) (2026): {r.filing}, fedAgi {r.fedAgi}, iaNet {r.iaNet}, taxable {r.taxable}, gross {r.gross}, alt {r.altApplied}, credit {r.credit}")]
  -- § 422.5(7)(a)-(b): 25% of separate federal tax on IRC 402(e) lump-sum distribution
  let adultsArr := arr (h.getObjValD "adults")
  let lump := pos (intField h "lumpSumDistFedTax") + isum (adultsArr.map (fun a => pos (intField a "lumpSumDistFedTax")))
  let lumpCharge :=
    if lump <= 0 || isPtetHh h then [] else
    let filers := if g.household.married then g.household.adults.take 2 else g.household.adults.take 1
    let any55 := filers.any (fun a => a.age >= 55) || intField h "age" >= 55
    let isDis := boolField h "disabled" false || adultsArr.any (fun a => boolField a "disabled" false)
    let fsRaw := (strField h "filingStatus").toLower
    let isSurv := boolField h "survivingSpouse" false || boolField h "qualifyingSurvivingSpouse" false
      || fsRaw == "qss" || fsRaw == "surviving_spouse" || fsRaw == "qualifying_surviving_spouse"
    let exempt := !boolField h "lumpSumNonRetirement" false && (any55 || isDis || isSurv)
    let due := if exempt then 0 else divR .halfUp (lump * 2500) 10000
    [charge .pit "Iowa lump-sum distribution tax" lump (fun b => if exempt then 0 else b) (fun _ => due) (level := .state)
      (statute := "Iowa Code § 422.5(7)(a)-(b) (2026): 25 % of separate federal tax under IRC § 402(e); exempt for retirement distributions to age 55+, disabled, or surviving spouse")]
  -- § 422.16B: nonresident pass-through composite return tax at 3.8%
  let compInc := pos (intField h "iowaPartnershipIncome") + pos (intField h "iowaCompositeIncome") + pos (intField h "iowaPassThroughIncome")
  let compCharge :=
    if boolField h "resident" true || boolField h "ptetElection" false || compInc <= 0 then [] else
    [charge .pit "Iowa nonresident composite income tax" compInc id (fun b => divR .halfUp (b * 380) 10000) (level := .state)
      (statute := "Iowa Code § 422.16B (2026): composite return tax on nonresident pass-through members at maximum § 422.5 rate (3.8 %)")]
  mainPit ++ lumpCharge ++ compCharge

def ptet26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match g.entity with
  | .company =>
    let c := g.raw.getObjValD "company"
    if strField c "usState" != "IA" || !boolField c "ptetElection" false then [] else
    let inc0 := pos (intField c "iowaIncome") + pos (intField c "iaPtetIncome")
    let inc := if inc0 > 0 then inc0 else pos (intField c "netIncome")
    if inc <= 0 then [] else
    [charge .cit "Iowa elective pass-through entity tax" inc id (fun b => divR .halfUp (b * 380) 10000) (level := .state)
      (statute := "Iowa Code § 422.16C (2026): elective pass-through entity tax at maximum § 422.5 rate (3.8 %)")]
  | .household =>
    let h := hr g
    if strField h "usState" != "IA" || !isPtetHh h then [] else
    let inc := pos (intField h "iowaIncome") + pos (intField h "iaPtetIncome")
    if inc <= 0 then [] else
    [charge .cit "Iowa elective pass-through entity tax" inc id (fun b => divR .halfUp (b * 380) 10000) (level := .state)
      (statute := "Iowa Code § 422.16C (2026): elective pass-through entity tax at maximum § 422.5 rate (3.8 %)")]

def base (g : CanonGlobal) : Option Int :=
  let h := hr g
  if has h "iaStateTaxAfterCredits" then some (pos (intField h "iaStateTaxAfterCredits"))
  else if g.year == 2026 then (iaCompute26 g).map (·.taxLeft)
  else if !g.household.married && g.household.children.isEmpty && g.incomes.isEmpty then
    some (iaSingleTax g.year g.household.gross)
  else none

/-- percentage given as a JSON number (e.g. 3.5) in hundredths of a per cent -/
def pctH (h : Json) (k : String) : Int :=
  match h.getObjVal? k with
  | .ok (.num n) => (n.mantissa * 100) / (10 ^ n.exponent : Int)
  | _ => 0

def charges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || strField h "usState" != "IA" || !boolField h "resident" true then [] else
  match base g with
  | none => []
  | some b =>
    let hasSch := has h "iaSchoolSurtaxPct" || (g.year == 2026 && has h "schoolDistrictSurtaxBp")
    let hasEms := has h "iaEmsSurtaxPct" || (g.year == 2026 && has h "emsSurtaxBp")
    let rawSch := if has h "iaSchoolSurtaxPct" then pos (pctH h "iaSchoolSurtaxPct") else pos (intField h "schoolDistrictSurtaxBp")
    let rawEms := if has h "iaEmsSurtaxPct" then pos (pctH h "iaEmsSurtaxPct") else pos (intField h "emsSurtaxBp")
    let sch := min 2000 rawSch
    let ems := if g.year == 2026 then min 100 (min rawEms (pos (2000 - sch))) else min 100 rawEms
    (if hasSch then
      [charge .pit "Iowa school district income surtax" b id (fun x => divR .down (x * sch) 10000) (level := .local)
        (statute := s!"Iowa Code §§ 257.21, 257.29, 298.2 (surtax on the state income tax after nonrefundable credits, district of residence on 31 Dec), § 298.14 (20 % cap); rate {sch} hundredths of a per cent (input); {g.year}")]
     else []) ++
    (if hasEms then
      [charge .pit "Iowa county emergency medical services income surtax" b id (fun x => divR .down (x * ems) 10000) (level := .local)
        (statute := s!"Iowa Code §§ 422D.1, 422D.2 (EMS income surtax, at most 1 %, cumulative cap 20 %); rate {ems} hundredths of a per cent (input); {g.year}")]
     else [])

def iaSalesExempt26 (p : Json) : Bool :=
  let ex := (strField p "exemption").toLower
  let k := (strField p "kind").toLower
  let foodEx := boolField p "preparedFood" false || boolField p "candy" false || boolField p "softDrink" false
    || boolField p "alcoholicBeverage" false || boolField p "dietarySupplement" false
    || boolField p "vendingMachine" false || boolField p "tobacco" false
  ex == "grocery" || ex == "groceries" || ex == "food" || ex == "food_and_food_ingredients"
    || ex == "rx" || ex == "prescription" || ex == "prescription_drug" || ex == "prescription_drugs"
    || ex == "manufacturing" || ex == "manufacturing_machinery"
    || ((ex == "holiday" || ex == "clothing_holiday" || ex == "back_to_school" || ex == "sales_tax_holiday") && intField p "price" < 100)
    || (k == "food" && !foodEx)

def sales26HhCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  if !(arr (g.raw.getObjValD "purchases")).isEmpty then [] else
  let h := hr g
  let ps := arr (h.getObjValD "purchases")
  if ps.isEmpty then [] else
  ps.zipIdx.filterMap fun (p, i) =>
    let st := if has p "salesTaxState" then strField p "salesTaxState"
      else if has p "region" then strField p "region"
      else strField h "usState"
    if st != "IA" then none else
    let exempt := iaSalesExempt26 p
    let r : Int := 600 + pos (intField p "localRateBp")
    let price := pos (intField p "price")
    some (charge .salesTax "Sales and use tax (IA)" price (fun b => if exempt then 0 else b)
      (fun b => divR .halfUp (divR .halfUp (b * r) 100) 100)
      (event := s!"purchase {i + 1}") (level := .state)
      (statute := "Iowa Code §§ 423.2(1) (6 % sales tax), 423.3(47),(57),(60),(68) (exemptions), 423.14(1)(b) (third-decimal rounding); 2026"))

def family : Family :=
  { name := "1320 Iowa local income surtaxes",
    covers := [.pit],
    run := fun _ g _ => charges g }

def pit26Family : Family :=
  { name := "1321 Iowa 2026 income tax refinements and composite return",
    covers := [.pit],
    run := fun _ g _ => pit26Charges g }

def ptet26Family : Family :=
  { name := "1322 Iowa 2026 elective pass-through entity tax",
    covers := [.cit],
    run := fun _ g _ => ptet26Charges g }

def sales26HhFamily : Family :=
  { name := "1323 Iowa 2026 household retail sales tax",
    covers := [.salesTax],
    run := fun _ g _ => sales26HhCharges g }

def families : List Family := [family, pit26Family, ptet26Family, sales26HhFamily]

-- hand figure: single wages 80,000, 2025: (80,000 - 15,750) x 3.8 % = 2,441.50 -> 2,441; less 40 = 2,401
#guard iaSingleTax 2025 80000 == 2401
end UsGlobal.IaSurtaxes

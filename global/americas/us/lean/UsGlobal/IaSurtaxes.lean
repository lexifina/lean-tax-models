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
  -- § 422.5(2)(a),(3)(a): dependent-claimed-by-another exclusion and MFS combined-income exclusion
  let isClaimedDep := boolField h "claimedAsDependent" false || boolField h "isDependent" false
  let claimerMarried := boolField h "claimerMarried" true
  let claimerThr : Int :=
    if any65 then (if claimerMarried then 32000 else 24000)
    else (if claimerMarried then 13500 else 9000)
  let depBar := isClaimedDep && (!has h "claimerNetIncome" || intField h "claimerNetIncome" > claimerThr)
  let mfsLim : Int := if any65 then 32000 else 13500
  let mfsBar := effFiling == "mfs" && has h "spouseNetIncome" && (iaNet + pos (intField h "spouseNetIncome") > mfsLim)
  let (gross0, altApplied) :=
    if depBar || mfsBar then (regGross, false)
    else if iaNet <= thr then (0, false)
    else if isJointOrHoh && pre23Nol == 0 && !boolField h "nolElection" then
      let altTax := divR .halfUp ((iaNet - thr) * 430) 10000
      let gCap := min regGross (min altTax (iaNet - thr))
      (gCap, gCap < regGross)
    else
      (min regGross (iaNet - thr), false)
  let ex0 := min gross0 exTot'
  -- § 422.12(2)(b): Tuition & Textbook credit (nonrefundable, 25% of first $2,000 per K-12 dependent; applied after § 422.12(2)(a))
  let ttExp := pos (intField h "iaTuitionTextbookExpenses") + pos (intField h "tuitionTextbookExpenses")
  let k12Deps : Int :=
    if has h "k12Dependents" then pos (intField h "k12Dependents")
    else Int.ofNat (g.household.children.filter (fun c => c.age >= 5 && c.age <= 18)).length
  let ttQual := min ttExp (2000 * k12Deps)
  let rawTtCr := if ttQual > 0 then divR .halfUp (ttQual * 2500) 10000 else 0
  let ttCr := min (pos (gross0 - ex0)) rawTtCr
  -- § 422.11S(1)-(3): School Tuition Organization (STO) credit (nonrefundable, 5-yr carryforward; 75% of certified contribution; after § 422.12)
  let stoContrib := pos (intField h "iaStoContribution") + pos (intField h "schoolTuitionOrgContribution")
  let stoEligible := stoContrib > 0
    && boolField h "iaStoCertified" true
    && !boolField h "iaStoDeductedState170" false
    && !boolField h "iaStoDesignatedDependent" false
  let rawStoCr := if stoEligible then divR .halfUp (stoContrib * 7500) 10000 else 0
  let stoCr := min (pos (gross0 - ex0 - ttCr)) rawStoCr
  let nonRefCr := ex0 + ttCr + stoCr
  let taxLeft0 := pos (gross0 - nonRefCr)
  -- § 422.5(6): distressed sale / foreclosure gain cap at net worth before transaction
  let nwCap := pos (intField h "netWorthBefore") + pos (intField h "assetsTransferred120Days")
  let (taxLeft, gross) :=
    if fcGain > 0 && has h "netWorthBefore" && taxLeft0 > nwCap then (nwCap, nwCap + nonRefCr)
    else (taxLeft0, gross0)
  -- § 422.12C(2)-(3): Early Childhood Development credit (refundable, 25% of first $1,000 per dependent ages 3-5; iaNet < $90,000; not if CDCC claimed)
  let ecExp := pos (intField h "iaEarlyChildhoodExpenses") + pos (intField h "earlyChildhoodExpenses")
  let hasCdcc := UsGlobal.StatePitB.hhAdultSum h "childCareExpenses" > 0 || pos (intField h "childcareExpenses") > 0
  let ecDeps : Int :=
    if has h "earlyChildhoodDependents" then pos (intField h "earlyChildhoodDependents")
    else Int.ofNat (g.household.children.filter (fun c => c.age >= 3 && c.age <= 5)).length
  let ecQual := if iaNet < 90000 && !hasCdcc && ecExp > 0 && ecDeps > 0 then min ecExp (1000 * ecDeps) else 0
  let ecCr := if ecQual > 0 then divR .halfUp (ecQual * 2500) 10000 else 0
  -- Refundable credits from StateEngine26 (EITC § 422.12B / CDCC § 422.12C(1)) + § 422.16C(5)(a) PTET owner credit (96.2% in 2026) + Early Childhood
  let ptetPaid := pos (intField h "iaPtetTaxPaid") + pos (intField h "iaPtetCredit")
  let ptetOwnerCr := if ptetPaid > 0 then divR .halfUp (ptetPaid * 9620) 10000 else 0
  let refCr := pos (r.credit - r.exCr) + ptetOwnerCr + ecCr
  some {
    filing := effFiling, fedAgi := f.agi, stAgi := adjStAgi, taxable := taxable,
    gross := gross, exCr := ex0, taxLeft := taxLeft, credit := nonRefCr + refCr,
    iaNet := iaNet, altApplied := altApplied
  }

def pit26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := hr g
  -- 50 U.S.C. § 4001(a)(2)-(3) (SCRA / MSRRA / VBTA): servicemember/spouse residence election.
  let milDom : String :=
    if boolField h "militarySpouse" || boolField h "activeDutyMilitary" then
      let el := (strField h "electedTaxState").toUpper
      if el != "" then el else (strField h "domicileState").toUpper
    else ""
  let effIaSt : String := if milDom != "" then milDom else strField h "usState"
  if effIaSt != "IA" then [] else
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


/-- Iowa 2026 property tax assessment limitation (rollback), homestead exemptions, military service exemption,
and 100% disabled veteran homestead tax credit.

Official primary sources fetched and verified (SHA-256 recorded):
1. Iowa Code § 441.21(4), (5), (9) (`legis.iowa.gov/docs/code/441.21.pdf`, SHA256 179fd1451fb6e480...) and
   Iowa DOR Order Certifying Percentages for Assessment Limitations dated Oct 27, 2026 / issued Nov 1, 2026
   (`revenue.iowa.gov/media/102/download?inline`, SHA256 94b09f09e7ccc882...):
   2026 rollback percentages: agricultural 61.2546%, residential (incl. ag dwellings) 45.6926%,
   commercial/industrial/railroad two-tier (45.6926% on first $150,000 of actual value, 90.0000% on excess),
   utility ch. 437 100.0000%, utility ch. 428/438 96.0000%.
2. 2026 Iowa Acts, Senate File 2472, Div. XX (signed May 18, 2026; Sec. 148 retroactive to assessment years
   beginning on or after Jan 1, 2026; `legis.iowa.gov/docs/publications/LGE/91/SF2472.pdf`, SHA256 e80dd20907f0ada4...):
   - Sec. 134, Iowa Code § 425.1A(1A)(a): 2026 general homestead exemption = 10% of taxable value, min $5,500,
     max $20,000 (replacing the pre-2026 § 425.1(2)(c) homestead credit).
   - Sec. 133, Iowa Code § 425.1A(1)(b): additional $6,500 taxable-value exemption for homestead owners age 65+
     by Jan 1, applied following the subsection 1A homestead exemption.
   - Sec. 132 & 145, Iowa Code § 425.1(2)(b) (relocating repealed § 425.15): 100% homestead credit equal to the
     entire amount of tax levied on the homestead for eligible disabled veterans (100% service-connected / P&T IU /
     DIC surviving spouse); bars claiming § 426A.11 military exemption (§ 425.1(2)(b)(3)).
3. Iowa Code § 426A.11(2)(b) (`legis.iowa.gov/docs/code/426A.11.pdf`, SHA256 bb8676222df8ed4e...):
   $4,000 taxable-value military service property tax exemption for honorably separated/discharged veterans.

Conditions:
- Property class rollback: modelled via `propertyClass` (default residential for household, commercial for company).
- Homestead / age 65+ / veteran / disabled veteran eligibility: input flags (`homestead`, `age`/`age65`/`senior65`,
  `veteran`/`militaryExemption`, `disabledVeteran`).
- Local consolidated levy rate ($ per $1,000 taxable value): input fact (`levyRatePerThousand`, `millage`,
  `levyRatePerThousandBp`, or `taxRateBp`); no statewide placeholder rate is invented if omitted.
- Ownership/occupancy filing deadlines, multi-parcel commercial aggregation across contiguous parcels, and
  special urban revitalization/TIF abatements: not modelled. -/
def iaRollback26 (cls : String) (actualVal : Int) : Int :=
  match cls.toLower with
  | "agricultural" | "ag" => divR .halfUp (actualVal * 612546) 1000000
  | "commercial" | "industrial" | "railroad" =>
      let tier1 := min actualVal 150000
      let tier2 := pos (actualVal - 150000)
      divR .halfUp (tier1 * 456926 + tier2 * 900000) 1000000
  | "utility" | "utility437" => actualVal
  | "utility428" | "utility438" => divR .halfUp (actualVal * 960000) 1000000
  | _ => divR .halfUp (actualVal * 456926) 1000000

def iaPropertyTax26 (cls : String) (actualVal rate100k : Int)
    (isHomestead isAge65 isVeteran isDisabledVet : Bool) : Int × Int :=
  let taxable0 := iaRollback26 cls actualVal
  let isRes := match cls.toLower with
    | "agricultural" | "ag" | "commercial" | "industrial" | "railroad"
    | "utility" | "utility437" | "utility428" | "utility438" => false
    | _ => true
  let hom := isRes && isHomestead
  let disVet := hom && isDisabledVet
  let homesteadEx : Int :=
    if !hom || disVet then 0
    else min taxable0 (clamp 5500 20000 (divR .halfUp (taxable0 * 10) 100))
  let afterHom := pos (taxable0 - homesteadEx)
  let age65Ex : Int :=
    if !hom || !isAge65 || disVet then 0
    else min afterHom 6500
  let afterAge := pos (afterHom - age65Ex)
  let milEx : Int :=
    if !isVeteran || disVet then 0
    else min afterAge 4000
  let netTaxable := pos (afterAge - milEx)
  let tax := if disVet then 0 else divR .halfUp (netTaxable * rate100k) 100000
  (netTaxable, tax)

def property26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := if g.entity == .company then (g.raw.getObjValD "company") else hr g
  if strField src "usState" != "IA" then [] else
  let hasAssetIa :=
    (arr (g.raw.getObjValD "assets") ++ arr ((hr g).getObjValD "assets")).any
      (fun j => strField j "propertyState" == "IA")
  if hasAssetIa then [] else
  let hasVal := has src "propertyAssessedValue" || has src "assessedValue" || has src "actualValue"
  if !hasVal then [] else
  let actualVal := pos (intField src "propertyAssessedValue" (intField src "assessedValue" (intField src "actualValue" 0)))
  if actualVal == 0 then [] else
  let rate100k : Int :=
    if has src "levyRatePerThousandBp" then pos (intField src "levyRatePerThousandBp")
    else if has src "taxRateBp" then pos (intField src "taxRateBp") * 10
    else if has src "levyRatePerThousand" then pos (intField src "levyRatePerThousand") * 100
    else if has src "millage" then pos (intField src "millage") * 100
    else 0
  if rate100k == 0 then [] else
  let cls := strField src "propertyClass" (if g.entity == .company then "commercial" else "residential")
  let isHomestead := boolField src "homestead"
  let ownerAge :=
    intField src "age"
      (match (arr (src.getObjValD "adults")).head? with
       | some a => intField a "age" 0
       | none => 0)
  let isAge65 := boolField src "age65" || boolField src "senior65" || ownerAge >= 65
  let isVeteran := boolField src "veteran" || boolField src "militaryExemption"
  let isDisabledVet := boolField src "disabledVeteran"
  let (netTaxable, tax) := iaPropertyTax26 cls actualVal rate100k isHomestead isAge65 isVeteran isDisabledVet
  [charge .propertyRecurrent "Property tax (IA)" actualVal (fun _ => netTaxable) (fun _ => tax)
    (event := "property") (level := .local)
    (statute := s!"Iowa Code § 441.21(4)-(5) & DOR Order Oct 27, 2026 (2026 rollback for {cls}); SF 2472 Div. XX §§ 132-134 (Iowa Code §§ 425.1(2)(b) 100% disabled veteran credit, 425.1A(1A) 10% [$5,500-$20,000] homestead exemption, 425.1A(1)(b) age 65+ $6,500 exemption); § 426A.11(2)(b) $4,000 military exemption; net taxable {netTaxable}, levy {rate100k}/100 per $1,000")]

def property26Family : Family :=
  { name := "1324 Iowa 2026 property tax rollback and exemptions",
    covers := [.propertyRecurrent],
    run := fun _ g _ => property26Charges g }


/-- Iowa 2026 locally imposed hotel and motel tax (Iowa Code §§ 423A.4, 423A.5).
Official primary sources fetched 2026-12-04 from legis.iowa.gov (Iowa Code 2026):
- Iowa Code § 423A.4(1) (`https://www.legis.iowa.gov/docs/code/423A.4.pdf`):
  "A city, a county, or a land use district created under chapter 303 may impose ... a hotel and motel tax,
  at a rate not to exceed seven percent, which shall be imposed in increments of one or more full percentage
  points upon the sales price from the renting of lodging."
- Iowa Code § 423A.5(1)-(4) (`https://www.legis.iowa.gov/docs/code/423A.5.pdf`):
  Exemptions for: (1)(a) lodging rented by the same person for more than 31 consecutive days (non-hotel lodging),
  (1)(b) period beginning after 90 consecutive days for a room/apartment/sleeping quarter in a hotel, motel, inn,
  public lodging house, or rooming house furnished to a transient guest, (2) Iowa college/university dormitories,
  (3) religious retreat/function lodging exempt under § 427.1(8), (4) 501(c)(3) nonprofit hospital-guest lodging.
- Iowa Code § 423A.3 (`https://www.legis.iowa.gov/docs/code/423A.3.pdf`): 5% state hotel and motel tax (emitted
  only when `includeStateHotelTax` is explicitly true so existing state excise families are never duplicated).

Conditions:
- Tax year 2026: modelled (`g.year == 2026`).
- City/county/land-use-district local rate: input fact (`localHotelRateBp`, `localRateBp`, or `localHotelRatePct`),
  capped at 7% (700 bp) and floored to full percentage-point increments per § 423A.4(1); no charge if omitted/0.
- Stay length & statutory exemptions: modelled via `consecutiveDays`, `lodgingType`, `exemptDormitory`,
  `exemptReligious`, `exemptHospitalNonprofit`.
- Jurisdiction boundary overlap (city vs unincorporated county vs ch. 303 land use district): not modelled. -/
def iaLocalHotelRateBp (rawBp : Int) : Int :=
  (min 700 (pos rawBp) / 100) * 100

def iaHotelTaxableBase (salesPrice consecutiveDays : Int) (isNonHotel exemptOther : Bool) : Int :=
  if salesPrice <= 0 || exemptOther then 0
  else if isNonHotel && consecutiveDays > 31 then 0
  else if !isNonHotel && consecutiveDays > 90 then divR .halfUp (salesPrice * 90) consecutiveDays
  else salesPrice

def iaLocalHotelTax26 (salesPrice rawLocalBp consecutiveDays : Int) (isNonHotel exemptOther : Bool) : Int :=
  let base := iaHotelTaxableBase salesPrice consecutiveDays isNonHotel exemptOther
  let rate := iaLocalHotelRateBp rawLocalBp
  divR .halfUp (base * rate) 10000

def hotel26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src := if g.entity == .company then (g.raw.getObjValD "company") else hr g
  let (obj, stateOk) :=
    if has src "iaLocalHotelTax" then (src.getObjValD "iaLocalHotelTax", true)
    else if has g.raw "iaLocalHotelTax" then (g.raw.getObjValD "iaLocalHotelTax", true)
    else (src, strField src "usState" == "IA")
  if !stateOk then [] else
  let salesPrice := pos (intField obj "lodgingSalesPrice"
    (intField obj "hotelSalesPrice" (intField obj "salesPrice" 0)))
  if salesPrice == 0 then [] else
  let rawLocalBp : Int :=
    if has obj "localHotelRateBp" then pos (intField obj "localHotelRateBp")
    else if has obj "localRateBp" then pos (intField obj "localRateBp")
    else if has obj "localHotelRatePct" then pos (intField obj "localHotelRatePct") * 100
    else 0
  let rateBp := iaLocalHotelRateBp rawLocalBp
  let days := intField obj "consecutiveDays" 1
  let isNonHotel := (strField obj "lodgingType").toLower == "non_hotel"
    || boolField obj "nonHotelLodging"
  let exemptOther := boolField obj "exemptDormitory"
    || boolField obj "exemptReligious"
    || boolField obj "exemptHospitalNonprofit"
  let base := iaHotelTaxableBase salesPrice days isNonHotel exemptOther
  let localCh : List Charge :=
    if rateBp <= 0 then [] else
    [charge .excise "Iowa local option hotel and motel tax" salesPrice (fun _ => base)
      (fun b => divR .halfUp (b * rateBp) 10000)
      (event := "lodging") (level := .local)
      (statute := s!"Iowa Code §§ 423A.4(1) (local hotel/motel tax up to 7% in full percentage-point increments; input {rateBp / 100}%), 423A.5(1)-(4) (exemptions); 2026")]
  let stateCh : List Charge :=
    if !boolField obj "includeStateHotelTax" then [] else
    [charge .excise "Iowa state hotel and motel tax" salesPrice (fun _ => base)
      (fun b => divR .halfUp (b * 500) 10000)
      (event := "lodging") (level := .state)
      (statute := "Iowa Code §§ 423A.3 (5% state hotel/motel tax), 423A.5(1)-(4) (exemptions); 2026")]
  localCh ++ stateCh

def hotel26Family : Family :=
  { name := "1325 Iowa 2026 local option hotel and motel tax",
    covers := [.excise],
    run := fun _ g _ => hotel26Charges g }

def families : List Family := [family, pit26Family, ptet26Family, sales26HhFamily, property26Family, hotel26Family]

-- hand figure: single wages 80,000, 2025: (80,000 - 15,750) x 3.8 % = 2,441.50 -> 2,441; less 40 = 2,401
#guard iaSingleTax 2025 80000 == 2401

-- hand figures for 2026 IA property tax (rate100k = millage * 100):
#guard iaPropertyTax26 "residential" 300000 3500 false false false false == (137078, 4798)
#guard iaPropertyTax26 "agricultural" 300000 3000 false false false false == (183764, 5513)
#guard iaPropertyTax26 "commercial" 400000 4000 false false false false == (293539, 11742)
#guard iaPropertyTax26 "residential" 250000 3500 true false false false == (102809, 3598)
#guard iaPropertyTax26 "residential" 100000 3500 true true false false == (33693, 1179)
#guard iaPropertyTax26 "residential" 600000 3500 true false true false == (250156, 8755)
#guard iaPropertyTax26 "residential" 250000 3500 true false false true == (114232, 0)

-- hand figures for 2026 IA local option hotel and motel tax (Iowa Code §§ 423A.4, 423A.5):
#guard iaLocalHotelTax26 1000 700 5 false false == 70
#guard iaLocalHotelTax26 1000 500 10 false false == 50
#guard iaLocalHotelTax26 1000 900 5 false false == 70
#guard iaLocalHotelTax26 1000 700 35 true false == 0
#guard iaLocalHotelTax26 1000 700 100 false false == 63
#guard iaLocalHotelTax26 1000 700 5 false true == 0
end UsGlobal.IaSurtaxes

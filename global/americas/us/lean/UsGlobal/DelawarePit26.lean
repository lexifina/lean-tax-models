import UsGlobal.StateEngine26
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# United States: Delaware personal income tax, tax year 2026 (30 Del. C. ch. 11)

Implements Delaware's 2026 personal income tax directly in the US model:
- Rate schedule and tax table for taxable income up to $60,000 (30 Del. C. § 1102(a)(14), (d)(1))
- Separate 10-year averaging tax on lump-sum distributions (30 Del. C. § 1102(b))
- Residency, part-year residency, and 495-day foreign rule (30 Del. C. §§ 1103, 1104, 1121-1124)
- Additions and subtractions to federal AGI (30 Del. C. § 1106(a), (b), (d)), including 2026-2030
  P.L. 119-21 expensing decoupling (§ 1106(d)(1)-(2)), under-60 military and private pension exclusions
  (§ 1106(b)(3)b.1.), age-60+ eligible retirement income and 3-year domicile rule (§ 1106(b)(3)b.2., e., f.4.),
  age-60+/disabled low-income exclusion (§ 1106(b)(2)), Social Security / Railroad Retirement (§ 1106(b)(4)),
  DE529 (§ 1106(b)(11)) and DE ABLE (§ 1106(b)(12))
- Standard and itemized deductions with DE adjustments (30 Del. C. §§ 1108, 1109)
- Personal credits including additional $110 credit at age 60+ (30 Del. C. § 1110(b)(2))
- Child and dependent care credit (30 Del. C. § 1114) and EITC (30 Del. C. § 1117)
-/

namespace UsGlobal.DelawarePit26
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StateEngine26
open UsGlobal.StatePitB (arr hr hhAdultSum)
open UsGlobal.StatePitB2 (zeroKeys)
open UsGlobal.StatePitB3 (adultBool adultKey)

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def filerKey (h : Json) (i : Nat) (k : String) : Int :=
  let ads := arr (h.getObjValD TaxKernel.K.«adults».name)
  let a := (ads.drop i).headD (.mkObj [])
  if hasKey a k then intField a k
  else if i == 0 then intField h k
  else 0

private def filerKeyOpt (h : Json) (i : Nat) (k : String) : Option Int :=
  let ads := arr (h.getObjValD TaxKernel.K.«adults».name)
  let a := (ads.drop i).headD (.mkObj [])
  if hasKey a k then some (intField a k)
  else if i == 0 && hasKey h k then some (intField h k)
  else none

private def filerBool (h : Json) (i : Nat) (k : String) : Bool :=
  adultBool h i k || (i == 0 && boolField h k)

/-- 30 Del. C. § 1102(a)(14): marginal rate schedule for taxable years beginning after Dec. 31, 2013. -/
def deBrackets : List (Int × Int) :=
  [(2000, 0), (5000, 220), (10000, 390), (20000, 480), (25000, 520), (60000, 555), (1000000000000, 660)]

/-- 30 Del. C. § 1102(b)(3): 10-times scaled brackets so `bracketBp deLumpBrackets total` equals
`10 * bracketBp deBrackets (total / 10)` without division truncation. -/
def deLumpBrackets : List (Int × Int) :=
  [(20000, 0), (50000, 220), (100000, 390), (200000, 480), (250000, 520), (600000, 555), (10000000000000, 660)]

/-- 30 Del. C. § 1102(a)(14), (d)(1): Delaware tax table ($50 midpoint bands for $2,000 <= t < $60,000;
rate schedule formula at $60,000 and above; $0 below $2,000). -/
def deTax (t : Int) : Int :=
  if t < 2000 then 0
  else if t < 60000 then
    let mid := (t / 50) * 50 + 25
    divR .halfUp (bracketBp deBrackets mid) BP
  else
    divR .halfUp (bracketBp deBrackets t) BP

/-- 30 Del. C. § 1102(b): separate tax on lump-sum distributions (`10 * tax_a(total / 10) * (ord / total)`). -/
def deLumpSumTax (total ord : Int) : Int :=
  if total ≤ 0 || ord ≤ 0 then 0
  else divR .halfUp (bracketBp deLumpBrackets total * min ord total) (BP * total)

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  match fed26? g g.raw, fed26? g (zeroKeys ["socialSecurity"] g.raw) with
  | some f, some fNoSs =>
    let married := g.household.married
    let adults := g.household.adults
    let filers := if married then adults.take 2 else adults.take 1
    let kids := g.household.children
    let filing := if married then "mfj" else if adults.length == 1 && kids.any (fun c => c.age < 19) then "hoh" else "single"
    let idx := List.range filers.length
    let ra := routedAdd g
    let rawAd := arr (h.getObjValD TaxKernel.K.«adults».name)
    let xOf := fun (i : Nat) => (rawAd.drop i).head?.map Compare.Extra.parseAdultX
    let iraOwnOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions)).getD 0
    let retInc := pos (TaxKernel.K.«retirementIncome».int h)
    let earnedOf := fun (a : Adult) => a.wages + a.selfEmployment + a.pension
    let ageOf := fun (i : Nat) => ((adults.drop i).head?.map (fun a => a.age)).getD 0

    -- 30 Del. C. §§ 1103, 1104: residency, 495-day foreign rule, and part-year status
    let daysOut := pos (TaxKernel.K.«daysOutsideUs».int h)
    let daysInDe := pos (TaxKernel.K.«daysInDe».int h)
    let foreignNonres := daysOut ≥ 495 && (TaxKernel.K.«daysInDe».has h && daysInDe ≤ 45 || !TaxKernel.K.«daysInDe».has h)
    let isNonres := TaxKernel.K.«nonresident».bool h || foreignNonres
    let isPartYear := TaxKernel.K.«partYearResident».bool h
      || ((arr (h.getObjValD TaxKernel.K.«adults».name)).take (if married then 2 else 1)).any (fun a =>
          TaxKernel.K.«arrivalDate».has a || TaxKernel.K.«departureDate».has a)

    -- 30 Del. C. § 1106(a), (d): additions to federal AGI
    -- (a)(1) out-of-state municipal bond interest and RIC dividends
    let addMuni := pos (TaxKernel.K.«otherStateMuniInterest».int h)
      + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
      + pos (TaxKernel.K.«outOfStateMuniInterest».int h)
      + pos (TaxKernel.K.«outOfStateMuniDividends».int h)
    -- (a)(2) oil & gas percentage depletion excess over cost depletion
    let addDepl := pos (pos (TaxKernel.K.«percentageDepletion».int h) - pos (TaxKernel.K.«costDepletion».int h))
    -- (a)(3) federal NOL carryback exceeding $30,000
    let addNolCb := pos (pos (TaxKernel.K.«nolCarryback».int h) - 30000)
    -- (d)(1)-(2) 2026-2030 P.L. 119-21 (§ 70301 bonus depreciation / § 70307 QPP / § 179) decoupling addback
    let add11921 := pos (TaxKernel.K.«section179».int h)
      + pos (TaxKernel.K.«pl11921ExpensingAddback».int h)
      + pos (TaxKernel.K.«qualifiedProductionPropertyAddback».int h)
    let totalAdds := addMuni + addDepl + addNolCb + add11921

    -- 30 Del. C. § 1106(b): subtractions from federal AGI
    -- (b)(1) U.S. government obligations interest / RIC dividends
    let interest := pos (g.household.interest + ra.interest)
    let usKey := pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usObligationsInterest».int h)
    let usEx := if interest > 0 then min usKey interest else min usKey (pos f.agi)

    -- (b)(4) Social Security and Railroad Retirement benefits
    let ssIncl := pos (f.agi - fNoSs.agi)
    let rrKey := pos (TaxKernel.K.«railroadRetirement».int h) + pos (TaxKernel.K.«railroadRetirementBenefits».int h)
    let rrEx := min rrKey (pos (f.agi - ssIncl))
    let ssEx := ssIncl + rrEx

    -- (b)(3) pension and eligible retirement income exclusion (with 3-year domicile rule f.4.)
    let domicileOk := fun (i : Nat) =>
      match filerKeyOpt h i "deDomicileYears", filerKeyOpt h i "domicileYears", filerKeyOpt h i "yearsDomiciled" with
      | some d, _, _ => d ≥ 3
      | _, some d, _ => d ≥ 3
      | _, _, some d => d ≥ 3
      | none, none, none => true
    let pensionBaseOf := fun (i : Nat) =>
      ((adults.drop i).head?.map (fun a => pos a.pension)).getD 0
      + (if i == 0 then retInc else 0) + iraOwnOf i
    let milKeyOf := fun (i : Nat) => pos (filerKey h i "militaryPension") + pos (filerKey h i "militaryRetirement")
    let penKeyOf := fun (i : Nat) => pos (filerKey h i "pensionIncome")
    let penAmtOf := fun (i : Nat) =>
      let b := pensionBaseOf i
      if b > 0 then b else min (penKeyOf i + milKeyOf i) (pos f.agi)
    let milAmtOf := fun (i : Nat) =>
      let b := pensionBaseOf i
      if b > 0 then min (milKeyOf i) b else min (milKeyOf i) (pos f.agi)
    -- Eligible investment income for age 60+ (30 Del. C. § 1106(b)(3)e.): dividends, capital gains,
    -- taxable interest (net of U.S. obligations already excluded), and net rental income
    let eligInv := pos (interest - usEx)
      + pos (g.household.dividends + ra.dividends)
      + pos (g.household.capitalGains + ra.capitalGains)
      + pos (g.household.rentalIncome + ra.rentalIncome)
    -- Compute per-filer pension exclusion; age-60+ filers may apply remaining $12,500 room to eligible investment income
    let penPerFiler := idx.map (fun i =>
      if !domicileOk i then (0, 0)
      else if ageOf i ≥ 60 then
        let p := min 12500 (penAmtOf i)
        (p, pos (12500 - p))
      else
        -- Under age 60: greater of up to $2,000 employer/gov pension or up to $12,500 U.S. military pension (§ 1106(b)(3)b.1.)
        let p := max (min 2000 (penAmtOf i)) (min 12500 (milAmtOf i))
        (p, 0))
    let penDirect := isum (penPerFiler.map Prod.fst)
    let invRoom := isum (penPerFiler.map Prod.snd)
    let penEx := penDirect + min eligInv invRoom

    -- (b)(2) $2,000 ($4,000 joint) exclusion for age > 60 or totally disabled with low earned income and AGI
    let earnedTot := isum (filers.map (fun a => pos a.wages + pos a.selfEmployment))
    let qualB2 := fun (i : Nat) => ageOf i > 60 || filerBool h i "totallyDisabled" || filerBool h i "disabled"
    let nQualB2 : Int := (idx.filter qualB2).length
    let dis60Ex : Int :=
      if married then
        if earnedTot < 5000 && f.agi ≤ 20000 && nQualB2 > 0 then 2000 * min 2 nQualB2 else 0
      else
        if earnedTot < 2500 && f.agi ≤ 10000 && nQualB2 > 0 then 2000 else 0

    -- (b)(5)-(9), (b)(11)-(12): remaining statutory subtractions
    let irc280cEx := pos (TaxKernel.K.«irc280cWages».int h) + pos (TaxKernel.K.«disallowed280cWages».int h)
    let travelinkEx := if isNonres then 0 else pos (TaxKernel.K.«travelinkBenefit».int h)
    let nolCfEx := pos (TaxKernel.K.«deNolCarryforward».int h) + pos (TaxKernel.K.«nolCarryforward».int h)
    let tuitionDistEx := pos (TaxKernel.K.«tuitionRetirementDist».int h)
    let refundEx := pos (TaxKernel.K.«stateTaxRefund».int h) + pos (TaxKernel.K.«deTaxRefund».int h)
    let de529Cap : Int := if married then 2000 else 1000
    let de529AgiLim : Int := if married then 200000 else 100000
    let de529Ex :=
      if f.agi ≤ de529AgiLim && !TaxKernel.K.«de529K12».bool h && !TaxKernel.K.«de529Rollover».bool h then
        min de529Cap (pos (TaxKernel.K.«de529Contribution».int h))
      else 0
    let deAbleCap : Int := if married then 10000 else 5000
    let deAbleEx := min deAbleCap (pos (TaxKernel.K.«deAbleContribution».int h))

    let totalSubs := usEx + ssEx + penEx + dis60Ex + irc280cEx + travelinkEx + nolCfEx
      + tuitionDistEx + refundEx + de529Ex + deAbleEx
    let stAgi := pos (f.agi + totalAdds - totalSubs)

    -- 30 Del. C. §§ 1108, 1109: standard and itemized deductions
    let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
    let nBlind : Int := (idx.filter (fun i => adultBool h i "blind")).length
    let stdBase : Int := if married then 6500 else 3250
    let stdAmt := stdBase + 2500 * n65 + 2500 * nBlind
    let itemRaw :=
      if TaxKernel.K.«itemizedDeductions».has h then pos (TaxKernel.K.«itemizedDeductions».int h)
      else pos f.itemized
    let itemSub := pos (TaxKernel.K.«stateIncomeTaxDeducted».int h) + pos (TaxKernel.K.«organDonorMedicalExpenses».int h)
    let itemAdd := pos (TaxKernel.K.«volunteerMileageExcess».int h)
      + pos (TaxKernel.K.«deSeHealthInsurance».int h)
      + min 500 (pos (TaxKernel.K.«unionDues».int h))
    let itemAmt := if itemRaw > 0 || itemAdd > 0 then pos (itemRaw - min itemRaw itemSub + itemAdd) else 0
    let useItem := itemAmt > stdAmt
    let ded := max stdAmt itemAmt
    let taxable := pos (stAgi - ded)

    -- 30 Del. C. § 1102(a)(14), (d)(1): tax computation (separate_combined for married filers)
    let gross :=
      if married && filers.length == 2 then
        let a0 := adults.headD default
        let a1 := (adults.drop 1).headD default
        let e0 := pos (earnedOf a0)
        let e1 := pos (earnedOf a1)
        let b0 := if e0 + e1 > 0 then divR .halfUp (stAgi * e0) (e0 + e1) else divR .halfUp stAgi 2
        let b1 := stAgi - b0
        let sdx := fun (i : Nat) (a : Adult) => (if a.age ≥ 65 then 2500 else 0) + (if adultBool h i "blind" then 2500 else 0)
        let d0 := if useItem && stAgi > 0 then divR .halfUp (itemAmt * b0) stAgi else 3250 + sdx 0 a0
        let d1 := if useItem && stAgi > 0 then itemAmt - d0 else 3250 + sdx 1 a1
        deTax (pos (b0 - d0)) + deTax (pos (b1 - d1))
      else
        deTax taxable

    -- 30 Del. C. § 1110(b): personal credits ($110 per filer, $110 per dependent, $110 per filer age 60+)
    let nKids : Int := kids.length
    let n60 : Int := (filers.filter (fun a => a.age ≥ 60)).length
    let exTot := 110 * (filers.length : Int) + 110 * nKids + 110 * n60
    let take := fun (rem c : Int) => min (pos rem) (pos c)
    let ex0 := take gross exTot

    -- 30 Del. C. § 1114 (50% nonrefundable CDCC) and § 1117 (20% nonrefundable or 4.5% refundable EITC)
    let kids13 := (kids.filter (fun c => c.age < 13)).length
    let eh := (filers.head?.map (fun a => a.wages + a.selfEmployment)).getD 0
    let es := ((filers.drop 1).head?.map (fun a => a.wages + a.selfEmployment)).getD 0
    let fFiling : TaxCode.Individual.Filing := if married then .mfj else if filing == "hoh" then .hoh else .single
    let fedCdcc := TaxCode.Individual.D.cdcc2026 fFiling kids13 (hhAdultSum h "childCareExpenses") 0 eh es f.agi
    let cdccAmt := divR .halfUp (fedCdcc * 5000) BP
    let rem1 := pos (gross - ex0)
    let cdccApplied := take rem1 cdccAmt
    let rem2 := pos (rem1 - cdccApplied)

    -- 30 Del. C. § 1112: nonrefundable Historic Preservation Tax Credit (resident)
    let histApplied := take rem2 (pos (TaxKernel.K.«historicCredit».int h))
    let rem3 := pos (rem2 - histApplied)

    -- 30 Del. C. § 1113: nonrefundable $1,000 credit for active DE volunteer firefighter/ambulance/rescue member (resident)
    let volRaw := if TaxKernel.K.«volunteerFirefighter».bool h then 1000 else 0
    let volApplied := take rem3 volRaw
    let rem4 := pos (rem3 - volApplied)

    let eitcRefundable := TaxKernel.K.«deEitcRefundable».bool h
    let eitcRaw := divR .halfUp (f.eitc * (if eitcRefundable then 450 else 2000)) BP
    let eitcApplied := if eitcRefundable then pos eitcRaw else take rem4 eitcRaw

    -- 30 Del. C. § 1118(a), (e): refundable living organ/bone marrow donor unreimbursed expenses credit up to $10,000
    let organCredit := min 10000 (pos (TaxKernel.K.«organDonorExpenses».int h))
    let totalCredit := ex0 + cdccApplied + histApplied + volApplied + eitcApplied + organCredit

    -- Separate tax on lump-sum distributions (30 Del. C. § 1102(b))
    let lumpCharges : List Charge :=
      if TaxKernel.K.«lumpSumDistribution».has h || TaxKernel.K.«lumpSumOrdinaryIncome».has h then
        let lumpOrd := if TaxKernel.K.«lumpSumOrdinaryIncome».has h then pos (TaxKernel.K.«lumpSumOrdinaryIncome».int h)
          else pos (TaxKernel.K.«lumpSumDistribution».int h)
        let lumpTot := if TaxKernel.K.«lumpSumTotal».has h then pos (TaxKernel.K.«lumpSumTotal».int h)
          else max lumpOrd (pos (TaxKernel.K.«lumpSumDistribution».int h))
        let lumpTax := deLumpSumTax lumpTot lumpOrd
        [charge .pit "Delaware lump-sum distribution tax" lumpOrd (fun _ => lumpOrd) (fun _ => lumpTax)
          (level := .state)
          (statute := s!"30 Del. C. § 1102(b): separate tax on lump-sum distribution (total {lumpTot}, ordinary {lumpOrd}, 10 * tax_a(total/10) * ord/total = {lumpTax})")]
      else []

    -- 30 Del. C. § 1126(b)(1): nonresident individual real estate sale estimated tax at highest § 1102 rate (6.6%)
    let reGain := pos (TaxKernel.K.«realEstateGain».int h)
    let nonresReCharges : List Charge :=
      if isNonres && reGain > 0 && !TaxKernel.K.«realEstateGainExempt».bool h then
        let reTax := divR .halfUp (reGain * 660) BP
        [charge .pit "Delaware nonresident real estate sale estimated tax" reGain (fun _ => reGain) (fun _ => reTax)
          (level := .state)
          (statute := s!"30 Del. C. § 1126(b)(1): nonresident individual real estate sale estimated tax at highest § 1102 rate 6.6% on recognized gain {reGain} = {reTax}")]
      else []

    let cites := "30 Del. C. §§ 1102(a)(14), (b), (d)(1), 1103-1106, 1108-1110, 1112-1114, 1117-1118, 1126"
    let mainCharges : List Charge :=
      if isNonres then
        let hasSrc := TaxKernel.K.«deSourceIncome».has h || TaxKernel.K.«deSourceWages».has h
        if hasSrc && stAgi > 0 then
          let src := min stAgi (pos (TaxKernel.K.«deSourceIncome».int h) + pos (TaxKernel.K.«deSourceWages».int h))
          let tax := divR .halfUp (pos (gross - ex0) * src) stAgi
          [charge .pit "Delaware income tax (nonresident)" src (fun _ => taxable) (fun _ => tax)
            (level := .state)
            (statute := s!"Delaware nonresident income tax, tax year 2026 (30 Del. C. §§ 1103, 1104, 1121-1124): resident tax after personal credits {pos (gross - ex0)} times DE-source {src} / DE AGI {stAgi}")]
        else []
      else if isPartYear then
        let hasSrc := TaxKernel.K.«deSourceIncome».has h || TaxKernel.K.«deSourceWages».has h
        let days := pos (TaxKernel.K.«daysInState».int h)
        if hasSrc && stAgi > 0 then
          let src := min stAgi (pos (TaxKernel.K.«deSourceIncome».int h) + pos (TaxKernel.K.«deSourceWages».int h))
          let tax := divR .halfUp (pos (gross - ex0) * src) stAgi
          [charge .pit "Delaware income tax (part-year resident)" src (fun _ => taxable) (fun _ => tax)
            (level := .state)
            (statute := s!"Delaware part-year resident income tax, tax year 2026 ({cites}, §§ 1121-1124): resident tax after personal credits {pos (gross - ex0)} times DE-source {src} / DE AGI {stAgi}")]
        else if days > 0 && days < 365 then
          let tax := divR .halfUp (pos (gross - ex0) * days) 365
          [charge .pit "Delaware income tax (part-year resident)" stAgi (fun _ => taxable) (fun _ => tax)
            (level := .state)
            (statute := s!"Delaware part-year resident income tax, tax year 2026 ({cites}, §§ 1121-1124): resident tax after personal credits {pos (gross - ex0)} prorated {days}/365 days")]
        else
          [charge .pit "Delaware income tax (part-year resident)" stAgi (fun _ => taxable) (fun _ => gross)
            (credit := totalCredit) (refundable := true) (level := .state)
            (statute := s!"Delaware part-year resident income tax, tax year 2026 ({cites}, §§ 1121-1124): {filing} filing, federal AGI {f.agi}, DE AGI {stAgi}, deductions {ded}, taxable {taxable}, tax {gross}, credits {totalCredit} (proration ratio applies when deSourceIncome/deSourceWages or daysInState is supplied)")]
      else
        [charge .pit "Delaware income tax" stAgi (chargeId := some (UsGlobal.ChargeIds.statePit .DE)) (fun _ => taxable) (fun _ => gross)
          (credit := totalCredit) (refundable := true) (level := .state)
          (statute := s!"Delaware income tax, tax year 2026 ({cites}): {filing} filing, federal AGI {f.agi}, additions {totalAdds}, subtractions {totalSubs}, DE AGI {stAgi}, deductions {ded}, taxable {taxable}, tax before credits {gross}, personal credits {ex0}, total credits {totalCredit}")]
    mainCharges ++ lumpCharges ++ nonresReCharges
  | _, _ => []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deTax 1999 == 0
#guard deTax 56750 == 2765
#guard deTax 60000 == 2944
#guard deLumpSumTax 20000 20000 == 0
#guard deLumpSumTax 30000 30000 == 220

end UsGlobal.DelawarePit26

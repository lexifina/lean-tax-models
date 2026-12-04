import UsGlobal.StatePitUsb2b

/-!
# West Virginia State Taxes (Tax Years 2025 and 2026)

Official primary sources (read 2026-12-04):
- West Virginia Code (`https://code.wvlegislature.gov/`), Chapter 11 (Articles 10, 13A, 13EE, 13JJ, 13MM, 21, 24),
  Chapter 21A (Article 2C), Chapter 61 (Article 7):
  - `W. Va. Code § 11-21-4i` (2025 PIT rate schedules: 2.22%, 2.96%, 3.33%, 4.44%, 4.82%)
  - `W. Va. Code § 11-21-4j` (2026 PIT rate schedules: 2.11%, 2.81%, 3.16%, 4.22%, 4.58%)
  - `W. Va. Code §§ 11-21-11, 11-21-12, 11-21-16` (WV AGI from FAGI, modifications, $2,000/$500 personal exemptions)
  - `W. Va. Code § 11-21-18` (Fiduciary income tax IT-141)
  - `W. Va. Code § 11-21-20` (Credit for income tax paid to another state, Schedule E)
  - `W. Va. Code §§ 11-21-22, 11-21-22b` (Low-Income Family Tax Credit, FTC-1)
  - `W. Va. Code § 11-21-23` (Homestead Excess Property Tax Credit, HEPTC-1)
  - `W. Va. Code § 11-21-3a` (Elective Pass-Through Entity Tax and EK-1 credit)
  - `W. Va. Code §§ 11-21-37a, 11-24-7` (Single sales factor apportionment)
  - `W. Va. Code §§ 11-21-40, 11-21-41` (Reciprocal wage agreements: KY, MD, OH, PA, VA)
  - `W. Va. Code § 11-21-51a` (Nonresident composite return IT-140NRC and $50 processing fee)
  - `W. Va. Code § 11-21-71a` (Nonresident PTE withholding)
  - `W. Va. Code § 11-21-10a` (Nonfamily Adoption Tax Credit, NFA-1: $5,000)
  - `W. Va. Code § 11-13JJ-3` (Volunteer Firefighter Tax Credit, VFTC-1: $1,000 / $2,000 MFJ)
  - `W. Va. Code § 61-7-4(s)` (Concealed Carry Gun Permit Credit, CCGP-1: up to $50)
  - `W. Va. Code §§ 11-13MM-3, 11-13MM-4, 11-13MM-5` (MV-1, DV-1, SB-1 refundable property tax credits)
  - `W. Va. Code §§ 11-13A-3, 11-13A-3a, 11-13A-3d, 11-13EE-3` (Severance tax & coal rebate)
  - `W. Va. Code §§ 11-24-12, 21A-2C-4` (Schedule J Military Incentive Credit)
  - `W. Va. Code §§ 11-10-17, 11-10-17a` & WV Tax Division Admin Notices 2024-10 (2025: 12.25%) & 2025-14 (2026: 11.50%)
  - `W. Va. Code § 11-10-19a` (Late/missing K-1 / PTE-100 / NRW-4 filing penalty)
- HHS Federal Poverty Guidelines: 2025 ($15,650 + $5,500 per additional person); 2026 (91 FR 1797, Jan. 15, 2026,
  `govinfo.gov`, $15,960 + $5,680 per additional person).
-/

namespace UsGlobal.WvPit

open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB UsGlobal.StatePitB2

/-- Exact West Virginia PIT progressive tax in basis points, rounded once half-up.
- `W. Va. Code § 11-21-4i` (tax year 2025): 2.22% / 2.96% / 3.33% / 4.44% / 4.82%.
- `W. Va. Code § 11-21-4j` (tax year 2026): 2.11% / 2.81% / 3.16% / 4.22% / 4.58%.
Married filing separately brackets are exactly half of the single/joint/HOH/fiduciary brackets. -/
def wvTax (y : Nat) (mfs : Bool) (taxable : Int) : Int :=
  let x := pos taxable
  let (b1, b2, b3, b4) : Int × Int × Int × Int :=
    if mfs then (5000, 12500, 20000, 30000) else (10000, 25000, 40000, 60000)
  let (r1, r2, r3, r4, r5) : Int × Int × Int × Int × Int :=
    if y == 2025 then (222, 296, 333, 444, 482) else (211, 281, 316, 422, 458)
  let t1 := min x b1
  let t2 := min (pos (x - b1)) (b2 - b1)
  let t3 := min (pos (x - b2)) (b3 - b2)
  let t4 := min (pos (x - b3)) (b4 - b3)
  let t5 := pos (x - b4)
  divR .halfUp (t1 * r1 + t2 * r2 + t3 * r3 + t4 * r4 + t5 * r5) BP

/-- Top marginal rate in basis points: 482 bp (4.82%) in 2025 (`§ 11-21-4i(d)`), 458 bp (4.58%) in 2026 (`§ 11-21-4j(d)`). -/
def wvTopRateBp (y : Nat) : Int := if y == 2025 then 482 else 458

/-- Federal Poverty Guidelines for 48 contiguous states + DC.
2025: $15,650 + $5,500*(n-1) (WV IT-140 2025 FTC-1/HEPTC-1 instructions).
2026: $15,960 + $5,680*(n-1) (91 FR 1797, Jan. 15, 2026, HHS). -/
def wvFpl (y : Nat) (n : Int) : Int :=
  let sz := max 1 n
  if y == 2025 then 15650 + 5500 * (sz - 1) else 15960 + 5680 * (sz - 1)

/-- `W. Va. Code §§ 11-21-22, 11-21-22b`: Low-Income Family Tax Credit (FTC-1) percentage (0..100).
Family size capped at 8; MFS uses half the FPL and $150 increments instead of $300 increments. -/
def wvFtcPct (y : Nat) (mfs : Bool) (famSize : Int) (modFagi : Int) : Int :=
  let sz := min 8 (max 1 famSize)
  let baseFpl := wvFpl y sz
  let thresh := if mfs then divR .halfUp baseFpl 2 else baseFpl
  let step : Int := if mfs then 150 else 300
  if modFagi ≤ thresh then 100
  else
    let bands := (modFagi - thresh - 1) / step + 1
    pos (100 - 10 * bands)

/-- `W. Va. Code §§ 11-21-40, 11-21-41`: states with WV wage reciprocity agreements. -/
def wvReciprocalStates : List String := ["KY", "MD", "OH", "PA", "VA"]

/-- `W. Va. Code §§ 11-13A-3, 11-13A-3a, 11-13A-3d, 11-13EE-3`: Severance tax and coal severance tax rebate. -/
def wvSeveranceCharges (y : Nat) (obj : Json) : List Charge :=
  let coal := pos (intField obj "coalGrossProceeds")
  let gas := pos (intField obj "gasGrossProceeds")
  let oil := pos (intField obj "oilGrossProceeds")
  let cbm := pos (intField obj "cbmGrossProceeds")
  let coalBp : Int :=
    if boolField obj "thinSeamUnder37" then 100
    else if boolField obj "thinSeam37To45" then 200
    else if boolField obj "thermalCoal" then 300
    else 500
  let gasBp : Int :=
    if boolField obj "exemptLowProducingWell" then 0
    else if boolField obj "lowProducingWell" then 250
    else 500
  let oilBp : Int :=
    if boolField obj "exemptLowProducingWell" then 0
    else if boolField obj "lowProducingWell" then 250
    else 500
  let coalGross := divR .halfUp (coal * coalBp) BP
  let gasGross := divR .halfUp (gas * gasBp) BP
  let oilGross := divR .halfUp (oil * oilBp) BP
  let cbmGross := divR .halfUp (cbm * 500) BP
  let qInv := pos (intField obj "coalRebateQualifiedInvestment")
  -- W. Va. Code § 11-13EE-3: 35% of qualified capital investment, capped at 80% of state-share severance tax
  -- attributable to increased coal production (or state-portion coal severance tax when increase not separately supplied).
  let rebateCapBase :=
    if hasKey obj "coalSeveranceTaxIncrease" then pos (intField obj "coalSeveranceTaxIncrease")
    else divR .halfUp (coalGross * 93) 100
  let coalRebate :=
    if coal > 0 && qInv > 0 then min (divR .halfUp (qInv * 35) 100) (divR .halfUp (rebateCapBase * 80) 100) else 0
  let cCoal :=
    if coal > 0 then
      [charge .excise "West Virginia coal severance tax" coal id (fun _ => coalGross)
        (credit := coalRebate) (level := .state)
        (statute := s!"W. Va. Code §§ 11-13A-3(a)-(b), 11-13A-3(f)-(g), 11-13EE-3: coal severance tax {coalBp} bp on gross proceeds {coal}, tax {coalGross}, coal rebate {coalRebate}; {y}")]
    else []
  let cGas :=
    if gas > 0 then
      [charge .excise "West Virginia natural gas severance tax" gas id (fun _ => gasGross) (level := .state)
        (statute := s!"W. Va. Code § 11-13A-3a: natural gas severance tax {gasBp} bp on gross proceeds {gas}; {y}")]
    else []
  let cOil :=
    if oil > 0 then
      [charge .excise "West Virginia oil severance tax" oil id (fun _ => oilGross) (level := .state)
        (statute := s!"W. Va. Code § 11-13A-3a: oil severance tax {oilBp} bp on gross proceeds {oil}; {y}")]
    else []
  let cCbm :=
    if cbm > 0 then
      [charge .excise "West Virginia coalbed methane severance tax" cbm id (fun _ => cbmGross) (level := .state)
        (statute := s!"W. Va. Code § 11-13A-3d: coalbed methane severance tax 500 bp on gross proceeds {cbm}; {y}")]
    else []
  cCoal ++ cGas ++ cOil ++ cCbm

/-- `W. Va. Code §§ 11-10-17, 11-10-17a`: Annual statutory interest on tax underpayments.
Admin Notice 2024-10 (2025): 12.25% (1225 bp). Admin Notice 2025-14 (2026): 11.50% (1150 bp). -/
def wvUnderpaymentCharges (y : Nat) (obj : Json) : List Charge :=
  let u := pos (intField obj "taxUnderpayment")
  if u <= 0 then [] else
  let bp : Int := if y == 2025 then 1225 else 1150
  let amt := divR .halfUp (u * bp) BP
  let notice := if y == 2025 then "Admin Notice 2024-10 (12.25%)" else "Admin Notice 2025-14 (11.50%)"
  [charge .other "West Virginia tax underpayment interest" u id (fun _ => amt) (level := .state)
    (statute := s!"W. Va. Code §§ 11-10-17, 11-10-17a; WV Tax Division {notice}: annual underpayment interest {bp} bp on {u}; {y}")]

/-- `W. Va. Code § 11-10-19a`: Late/missing information return / K-1 / PTE-100 / NRW-4 filing penalty.
$50 per failure up to $100,000; intentional disregard: greater of $100 per failure or 10% of aggregate reportable items (uncapped). -/
def wvK1PenaltyCharges (y : Nat) (obj : Json) : List Charge :=
  let cnt := pos (intField obj "missingK1Count") + pos (intField obj "latePteReturnCount") + pos (intField obj "missingNrw4Count")
  if cnt <= 0 then [] else
  let intentional := boolField obj "intentionalDisregard"
  let agg := pos (intField obj "aggregateReportableItems")
  let pen :=
    if intentional then max (100 * cnt) (divR .halfUp (agg * 10) 100)
    else min 100000 (50 * cnt)
  [charge .other "West Virginia pass-through information return penalty" cnt id (fun _ => pen) (level := .state)
    (statute := s!"W. Va. Code § 11-10-19a: late/missing K-1/PTE-100/NRW-4 penalty ({cnt} failures, intentional={intentional}): {pen}; {y}")]

/-- `W. Va. Code §§ 11-21-37a, 11-24-7` (single sales factor apportionment) and `W. Va. Code § 11-21-3a` (elective PTET). -/
def wvPteApportionAndPtetCharges (y : Nat) (obj : Json) : List Charge :=
  let wvSales := pos (intField obj "wvSales")
  let totSales := pos (intField obj "totalSales")
  let hasApport := hasKey obj "wvSales" && totSales > 0
  let pctBp := if hasApport then divR .halfUp (min wvSales totSales * BP) totSales else 0
  let pteElect := boolField obj "ptetElection"
  let inc0 :=
    if hasKey obj "wvTaxableIncome" then pos (intField obj "wvTaxableIncome")
    else if hasKey obj "ptetIncome" then pos (intField obj "ptetIncome")
    else if hasKey obj "netIncome" then pos (intField obj "netIncome")
    else pos (intField obj "taxableIncome")
  let wvInc :=
    if hasApport && !hasKey obj "wvTaxableIncome" then divR .halfUp (inc0 * min wvSales totSales) totSales
    else inc0
  let rateBp := wvTopRateBp y
  let cPtet :=
    if pteElect && wvInc > 0 then
      let due := divR .halfUp (wvInc * rateBp) BP
      [charge .cit "West Virginia elective pass-through entity tax" wvInc id (fun _ => due) (level := .state)
        (statute := s!"W. Va. Code § 11-21-3a: elective PTET at top PIT rate {rateBp} bp on WV-source income {wvInc} (apportionment {pctBp} bp); {y}")]
    else []
  let cApport :=
    if hasApport && cPtet.isEmpty then
      [charge .other "West Virginia single sales factor apportionment" totSales (fun _ => min wvSales totSales) (fun _ => 0) (level := .state)
        (statute := s!"W. Va. Code §§ 11-21-37a, 11-24-7: single sales factor {wvSales} / {totSales} = {pctBp} bp (market-based sourcing); {y}")]
    else []
  cPtet ++ cApport

/-- `W. Va. Code § 11-13MM-5`: Small Business Property Tax Adjustment Credit (SB-1), refundable 50% of timely-paid
personal property tax if appraised value of personal property does not exceed $1,000,000. -/
def wvSb1Charges (y : Nat) (obj : Json) : List Charge :=
  let ppt := pos (intField obj "personalPropertyTaxPaid")
  let eligible := boolField obj "smallBusiness" && ppt > 0
    && (!hasKey obj "personalPropertyAppraisedValue" || pos (intField obj "personalPropertyAppraisedValue") ≤ 1000000)
  if !eligible then [] else
  let cr := divR .halfUp (ppt * 50) 100
  [charge .pit "West Virginia Small Business Property Tax Adjustment Credit (SB-1)" ppt id (fun _ => 0)
    (credit := cr) (refundable := true) (level := .state)
    (statute := s!"W. Va. Code § 11-13MM-5: refundable 50% small business personal property tax credit ({cr} on {ppt}); {y}")]

/-- `W. Va. Code §§ 11-24-12, 21A-2C-4`: Schedule J Military Incentive Credit (employer hiring credit). -/
def wvScheduleJCharges (y : Nat) (obj : Json) : List Charge :=
  let wStd := pos (intField obj "militaryIncentiveWages")
  let wDis := pos (intField obj "disabledVetWages")
  let wNg := pos (intField obj "nationalGuardWages")
  if wStd + wDis + wNg <= 0 then [] else
  let cStd := min 5000 (divR .halfUp (wStd * 25) 100)
  let cDis := min 7000 (divR .halfUp (wDis * 35) 100)
  let cNg := divR .halfUp (wNg * 25) 100
  let cr := cStd + cDis + cNg
  [charge .pit "West Virginia Military Incentive Credit (Schedule J)" (wStd + wDis + wNg) id (fun _ => 0)
    (credit := cr) (refundable := false) (level := .state)
    (statute := s!"W. Va. Code §§ 11-24-12, 21A-2C-4: Schedule J employer Military Incentive Credit entitlement {cr} (25% standard max $5,000, 35% disabled max $7,000, 25% Guard); {y}")]

/-- `W. Va. Code §§ 11-13MM-3, 11-13MM-4`: Refundable Disabled Veteran Real Property Tax Credit (DV-1, 100%)
and Motor Vehicle Property Tax Adjustment Credit (MV-1, 100%). -/
def wvDvMvCharges (y : Nat) (h : Json) : List Charge :=
  let dvTax := pos (intField h "realPropertyTaxPaid")
  let dvElig := (boolField h "disabledVeteran" || boolField h "eligibleWidowedSpouse") && dvTax > 0
  let cDv :=
    if dvElig then
      [charge .pit "West Virginia Disabled Veteran Real Property Tax Credit (DV-1)" dvTax id (fun _ => 0)
        (credit := dvTax) (refundable := true) (level := .state)
        (statute := s!"W. Va. Code § 11-13MM-4: 100% refundable disabled veteran real property tax credit ({dvTax}); {y}")]
    else []
  let mvTax := pos (intField h "motorVehiclePropertyTaxPaid")
  let cMv :=
    if mvTax > 0 then
      [charge .pit "West Virginia Motor Vehicle Property Tax Adjustment Credit (MV-1)" mvTax id (fun _ => 0)
        (credit := mvTax) (refundable := true) (level := .state)
        (statute := s!"W. Va. Code § 11-13MM-3: 100% refundable motor vehicle personal property tax credit ({mvTax}); {y}")]
    else []
  cDv ++ cMv

/-- All West Virginia household/individual/fiduciary/PTE charges for tax years 2025 and 2026. -/
def wvCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let y := g.year
  if strField h "usState" != "WV" || (y != 2025 && y != 2026) then [] else
  let et := (strField h "entityType").toLower
  -- 1. Standalone excise/interest/penalty/apportionment/property-tax-credit charges applicable on household wrapper too
  let sev := wvSeveranceCharges y h
  let uInt := wvUnderpaymentCharges y h
  let k1Pen := wvK1PenaltyCharges y h
  let pteAp := wvPteApportionAndPtetCharges y h
  let sb1 := wvSb1Charges y h
  let schJ := wvScheduleJCharges y h
  let dvMv := wvDvMvCharges y h
  let extra := sev ++ uInt ++ k1Pen ++ pteAp ++ sb1 ++ schJ ++ dvMv

  -- 2. Fiduciary income tax IT-141 (`W. Va. Code § 11-21-18`)
  if et == "trust" || et == "estate" then
    let ti :=
      if hasKey h "taxableIncome" then pos (intField h "taxableIncome")
      else pos (pos (intField h "agi") - 600)
    let tax := wvTax y false ti
    extra ++ [charge .pit "West Virginia fiduciary income tax" ti id (fun _ => tax) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-18, {if y == 2025 then "11-21-4i" else "11-21-4j"}: fiduciary IT-141 ({et}) on WV taxable income {ti}; {y}")]
  else if et == "partnership" || et == "s_corp" || et == "scorp" || et == "llc" || et == "pte" then
    extra
  else
  let nonres := nonresidentAny h || boolField h "nonresident"
  let topBp := wvTopRateBp y
  -- 3. Reciprocal state wage exemption (`W. Va. Code §§ 11-21-40, 11-21-41`)
  let resSt := (strField h "residentState").toUpper
  let wvW := pos (intField h "wvWages") + (if hasKey h "wvWages" then 0 else pos (intField h "wages"))
  if wvReciprocalStates.contains resSt && !hasKey h "wvSourceIncome" && !hasKey h "wvSourcePassThroughIncome" then
    extra ++ [charge .pit "West Virginia income tax (reciprocal state wage exemption)" wvW (fun _ => 0) (fun _ => 0) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-40, 11-21-41: full-year resident of reciprocal state {resSt} exempt from WV PIT on WV wages {wvW}; {y}")]
  -- 4. Nonresident composite return IT-140NRC (`W. Va. Code § 11-21-51a`)
  else if nonres && boolField h "compositeReturn" && pos (intField h "wvSourceIncome") > 0 then
    let src := pos (intField h "wvSourceIncome")
    let tax := divR .halfUp (src * topBp) BP
    let fee : Int := 50
    extra ++ [charge .pit "West Virginia nonresident composite income tax (IT-140NRC)" src id (fun _ => tax + fee) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-51a, {if y == 2025 then "11-21-4i(d)" else "11-21-4j(d)"}: composite tax {tax} ({topBp} bp on {src}) plus $50 processing fee; {y}")]
  -- 5. Nonresident pass-through entity withholding (`W. Va. Code § 11-21-71a`)
  else if nonres && pos (intField h "wvSourcePassThroughIncome") > 0 then
    let src := pos (intField h "wvSourcePassThroughIncome")
    let wh := if boolField h "nrw4Exemption" then 0 else divR .halfUp (src * topBp) BP
    extra ++ [charge .pit "West Virginia nonresident pass-through entity withholding" src id (fun _ => wh) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-71a, {if y == 2025 then "11-21-4i(d)" else "11-21-4j(d)"}: nonresident partner/shareholder withholding at {topBp} bp on {src} (NRW-4 exempt={boolField h "nrw4Exemption"}); {y}")]
  else
  -- 6. Regular WV Individual PIT (`W. Va. Code §§ 11-21-4i / 4j, 11-21-11, 11-21-12, 11-21-16, 11-21-20, 11-21-22, 11-21-23`)
  let fs := (strField h "filingStatus").toLower
  let mfs := fs == "married_filing_separately" || fs == "mfs" || (g.household.married && boolField h "filingSeparately")
  let mfj := !mfs && (g.household.married || fs == "married_filing_jointly" || fs == "mfj")
  let f1040 := fedAgiEitc? g g.raw
  let fedAgi0 := (f1040.map Prod.fst).getD 0
  let fallbackAgi :=
    if hasKey h "agi" then pos (intField h "agi")
    else if hasKey h "wages" then pos (intField h "wages")
    else 0
  let hasAdultsIncome := g.household.adults.any (fun a => a.wages != 0 || a.selfEmployment != 0 || a.pension != 0)
    || g.household.interest != 0 || g.household.dividends != 0 || g.household.capitalGains != 0 || g.household.rentalIncome != 0
    || !g.incomes.isEmpty
  let fedAgi := if fedAgi0 == 0 && !hasAdultsIncome && fallbackAgi > 0 then fallbackAgi else fedAgi0
  let hasPitCreditInputs := boolField h "volunteerFirefighter" || boolField h "spouseVolunteerFirefighter"
    || pos (intField h "adoptionExpenses") > 0 || pos (intField h "nonfamilyAdoptions") > 0
    || pos (intField h "concealedCarryTrainingCost") > 0 || pos (intField h "concealedCarryPermitFee") > 0
    || pos (intField h "propertyTaxPaid") > 0 || pos (intField h "ptetCreditEK1") > 0
    || pos (intField h "otherStateTaxPaid") > 0 || boolField h "permanentlyDisabled"
  -- If there is no individual income and no individual PIT credit inputs, and standalone charges fired, emit only standalone charges.
  if fedAgi == 0 && !hasAdultsIncome && !hasPitCreditInputs && !extra.isEmpty then
    extra
  else
  -- Federally taxable Social Security (`W. Va. Code § 11-21-12(c)(8)`):
  -- 2025: 100% exempt if FAGI ≤ $50,000 ($100,000 MFJ), else 65% exempt (`(c)(8)(D)`).
  -- 2026: 100% exempt for all filers (`(c)(8)(E)`).
  let fedAgiNoSs := (fedAgiEitc? g (zeroKeys ["socialSecurity"] g.raw)).map Prod.fst |>.getD fedAgi
  let ssIncl := pos (fedAgi - fedAgiNoSs)
  let ssEx :=
    if y >= 2026 then ssIncl
    else if fedAgi ≤ (if mfj then 100000 else 50000) then ssIncl
    else divR .halfUp (ssIncl * 65) 100
  -- US government obligation interest subtraction (`W. Va. Code § 11-21-12(c)(1)`)
  let usOblig := min (pos (intField h "usBondInterest") + pos (intField h "usTreasuryInterest")) (pos g.household.interest)
  -- Schedule H Senior (65+) / Permanently & Totally Disabled Modification (`W. Va. Code § 11-21-12(c)(9)`):
  -- Up to $8,000 per qualifying individual, offset dollar-for-dollar by other § 11-21-12(c) subtractions (e.g. SS, US interest).
  let filers := g.household.adults.take (if mfj then 2 else 1)
  let qualCount : Int :=
    let fromAdults := (filers.filter (fun a => a.age >= 65)).length
    let disFlag := if boolField h "permanentlyDisabled" then 1 else 0
    let spDisFlag := if mfj && boolField h "spousePermanentlyDisabled" then 1 else 0
    max fromAdults (disFlag + spDisFlag)
  let seniorMod := min (pos (fedAgi - ssEx - usOblig)) (pos (8000 * qualCount - (ssEx + usOblig)))
  let wvAgi := pos (fedAgi - ssEx - usOblig - seniorMod)
  -- Personal exemptions (`W. Va. Code § 11-21-16`): $2,000 per exemption, or $500 if claimed as a dependent on another return.
  let filerCount : Int := if mfj then 2 else 1
  let depCount : Int := max g.household.children.length (pos (intField h "dependents"))
  let exCount : Int := filerCount + depCount
  let claimedDep := boolField h "claimedAsDependent"
  let exAmt : Int := if claimedDep then 500 else 2000 * exCount
  let taxable := pos (wvAgi - exAmt)
  let grossTax := wvTax y mfs taxable

  -- Nonrefundable credits against WV PIT:
  -- (a) Family Tax Credit FTC-1 (`W. Va. Code §§ 11-21-22, 11-21-22b`):
  --     Applies when not subject to federal AMT; based on modified FAGI (FAGI + tax-exempt interest) and family size.
  let fedAmt := boolField h "federalAmt"
  let modFagiFtc := fedAgi + pos (intField h "taxExemptInterest")
  let ftcPct := if fedAmt || claimedDep then 0 else wvFtcPct y mfs exCount modFagiFtc
  let ftcCr := divR .halfUp (grossTax * ftcPct) 100
  let afterFtc := pos (grossTax - ftcCr)

  -- (b) Schedule E credit for income tax paid to another state (`W. Va. Code § 11-21-20`):
  let otherTax := pos (intField h "otherStateTaxPaid") + pos (intField h "otherStateTax")
  let otherInc := if hasKey h "otherStateIncome" then pos (intField h "otherStateIncome") else wvAgi
  let schECr :=
    if !nonres && otherTax > 0 && wvAgi > 0 then
      min afterFtc (min otherTax (divR .halfUp (grossTax * min otherInc wvAgi) wvAgi))
    else 0
  let afterSchE := pos (afterFtc - schECr)

  -- (c) Nonfamily Adoption NFA-1 (`§ 11-21-10a`: $5,000/child), Volunteer Firefighter VFTC-1 (`§ 11-13JJ-3`: $1,000/filer),
  --     Concealed Carry Training CCGP-1 (`§ 61-7-4(s)`: up to $50).
  let nfaCount : Int :=
    if pos (intField h "nonfamilyAdoptions") > 0 then pos (intField h "nonfamilyAdoptions")
    else if pos (intField h "adoptionExpenses") > 0 then 1 else 0
  let nfaEnt := 5000 * nfaCount
  let vftcEnt : Int := (if boolField h "volunteerFirefighter" then 1000 else 0) + (if mfj && boolField h "spouseVolunteerFirefighter" then 1000 else 0)
  let ccgpEnt : Int := min 50 (pos (intField h "concealedCarryTrainingCost") + pos (intField h "concealedCarryPermitFee"))
  let specEnt := nfaEnt + vftcEnt + ccgpEnt
  let specCr := min afterSchE specEnt
  let afterSpec := pos (afterSchE - specCr)

  -- (d) Elective Pass-Through Entity Credit EK-1 (`W. Va. Code § 11-21-3a(q)`): nonrefundable, 5-year carryforward.
  let ek1Ent := pos (intField h "ptetCreditEK1")
  let ek1Cr := min afterSpec ek1Ent
  let ek1Carry := pos (ek1Ent - ek1Cr)

  let totNonrefCr := ftcCr + schECr + specCr + ek1Cr
  let pitCharge :=
    charge .pit "West Virginia income tax" wvAgi (fun _ => taxable) (fun _ => grossTax)
      (credit := totNonrefCr) (refundable := false) (level := .state)
      (statute := s!"W. Va. Code §§ {if y == 2025 then "11-21-4i" else "11-21-4j"}, 11-21-11, 11-21-12, 11-21-16: FAGI {fedAgi}, SS excl {ssEx}, US oblig {usOblig}, Sch H mod {seniorMod}, WV AGI {wvAgi}, exemptions {exAmt}, taxable {taxable}, gross {grossTax}; credits: FTC-1 {ftcCr} ({ftcPct}%), Sch E {schECr}, NFA/VFTC/CCGP {specCr} (entitled {specEnt}), EK-1 {ek1Cr} (carryfwd {ek1Carry}); {y}")

  -- (e) Homestead Excess Property Tax Credit HEPTC-1 (`W. Va. Code § 11-21-23`):
  --     Refundable credit = excess of real property tax paid over 4% of gross household income, min $10, max $1,000,
  --     when gross household income ≤ 300% FPL and not subject to federal AMT.
  let propTax := pos (intField h "propertyTaxPaid")
  let ghi := if hasKey h "grossHouseholdIncome" then pos (intField h "grossHouseholdIncome") else fedAgi
  let heptcLim := 3 * wvFpl y exCount
  let heptcRaw := pos (propTax - divR .halfUp (ghi * 4) 100)
  let heptcCr := if propTax > 0 && !fedAmt && ghi ≤ heptcLim && heptcRaw ≥ 10 then min 1000 heptcRaw else 0
  let cHeptc :=
    if heptcCr > 0 then
      [charge .pit "West Virginia Homestead Excess Property Tax Credit (HEPTC-1)" propTax id (fun _ => 0)
        (credit := heptcCr) (refundable := true) (level := .state)
        (statute := s!"W. Va. Code § 11-21-23: refundable credit for property tax {propTax} exceeding 4% of GHI {ghi} (300% FPL limit {heptcLim}), capped $1,000: {heptcCr}; {y}")]
    else []

  pitCharge :: (cHeptc ++ extra)

/-- Company-entity West Virginia taxes (severance, PTET, single sales factor apportionment, SB-1, Schedule J,
underpayment interest, K-1/PTE-100/NRW-4 penalties) for tax years 2025 and 2026. -/
def wvCompanyCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  if g.entity != .company || (y != 2025 && y != 2026) then [] else
  let c := g.raw.getObjValD "company"
  if strField c "usState" != "WV" then [] else
  wvSeveranceCharges y c
    ++ wvPteApportionAndPtetCharges y c
    ++ wvSb1Charges y c
    ++ wvScheduleJCharges y c
    ++ wvUnderpaymentCharges y c
    ++ wvK1PenaltyCharges y c

def wvNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if strField h "usState" != "WV" then [] else
  partYearNoteFor h "West Virginia" "wvSourceIncome" ++
  if g.year != 2025 && g.year != 2026 then
    ["1100 incomplete: West Virginia income tax is modelled only for tax years 2025 and 2026"]
  else []

end UsGlobal.WvPit

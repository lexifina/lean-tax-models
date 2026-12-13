import UsGlobal.StatePitUsb2b
import TaxKernel.Keys
import TaxKernel.KeyRead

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
  let coal := pos (TaxKernel.K.«coalGrossProceeds».int obj)
  let gas := pos (TaxKernel.K.«gasGrossProceeds».int obj)
  let oil := pos (TaxKernel.K.«oilGrossProceeds».int obj)
  let cbm := pos (TaxKernel.K.«cbmGrossProceeds».int obj)
  let coalBp : Int :=
    if TaxKernel.K.«thinSeamUnder37».bool obj then 100
    else if TaxKernel.K.«thinSeam37To45».bool obj then 200
    else if TaxKernel.K.«thermalCoal».bool obj then 300
    else 500
  let gasBp : Int :=
    if TaxKernel.K.«exemptLowProducingWell».bool obj then 0
    else if TaxKernel.K.«lowProducingWell».bool obj then 250
    else 500
  let oilBp : Int :=
    if TaxKernel.K.«exemptLowProducingWell».bool obj then 0
    else if TaxKernel.K.«lowProducingWell».bool obj then 250
    else 500
  let coalGross := divR .halfUp (coal * coalBp) BP
  let gasGross := divR .halfUp (gas * gasBp) BP
  let oilGross := divR .halfUp (oil * oilBp) BP
  let cbmGross := divR .halfUp (cbm * 500) BP
  let qInv := pos (TaxKernel.K.«coalRebateQualifiedInvestment».int obj)
  -- W. Va. Code § 11-13EE-3: 35% of qualified capital investment, capped at 80% of state-share severance tax
  -- attributable to increased coal production (or state-portion coal severance tax when increase not separately supplied).
  let rebateCapBase :=
    if TaxKernel.K.«coalSeveranceTaxIncrease».hasEntry obj then pos (TaxKernel.K.«coalSeveranceTaxIncrease».int obj)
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
  let u := pos (TaxKernel.K.«taxUnderpayment».int obj)
  if u <= 0 then [] else
  let bp : Int := if y == 2025 then 1225 else 1150
  let amt := divR .halfUp (u * bp) BP
  let notice := if y == 2025 then "Admin Notice 2024-10 (12.25%)" else "Admin Notice 2025-14 (11.50%)"
  [charge .other "West Virginia tax underpayment interest" u id (fun _ => amt) (level := .state)
    (statute := s!"W. Va. Code §§ 11-10-17, 11-10-17a; WV Tax Division {notice}: annual underpayment interest {bp} bp on {u}; {y}")]

/-- `W. Va. Code § 11-10-19a`: Late/missing information return / K-1 / PTE-100 / NRW-4 filing penalty.
$50 per failure up to $100,000; intentional disregard: greater of $100 per failure or 10% of aggregate reportable items (uncapped). -/
def wvK1PenaltyCharges (y : Nat) (obj : Json) : List Charge :=
  let cnt := pos (TaxKernel.K.«missingK1Count».int obj) + pos (TaxKernel.K.«latePteReturnCount».int obj) + pos (TaxKernel.K.«missingNrw4Count».int obj)
  if cnt <= 0 then [] else
  let intentional := TaxKernel.K.«intentionalDisregard».bool obj
  let agg := pos (TaxKernel.K.«aggregateReportableItems».int obj)
  let pen :=
    if intentional then max (100 * cnt) (divR .halfUp (agg * 10) 100)
    else min 100000 (50 * cnt)
  [charge .other "West Virginia pass-through information return penalty" cnt id (fun _ => pen) (level := .state)
    (statute := s!"W. Va. Code § 11-10-19a: late/missing K-1/PTE-100/NRW-4 penalty ({cnt} failures, intentional={intentional}): {pen}; {y}")]

/-- `W. Va. Code §§ 11-21-37a, 11-24-7` (single sales factor apportionment) and `W. Va. Code § 11-21-3a` (elective PTET). -/
def wvPteApportionAndPtetCharges (y : Nat) (obj : Json) : List Charge :=
  let wvSales := pos (TaxKernel.K.«wvSales».int obj)
  let totSales := pos (TaxKernel.K.«totalSales».int obj)
  let hasApport := TaxKernel.K.«wvSales».hasEntry obj && totSales > 0
  let pctBp := if hasApport then divR .halfUp (min wvSales totSales * BP) totSales else 0
  let pteElect := TaxKernel.K.«ptetElection».bool obj
  let inc0 :=
    if TaxKernel.K.«wvTaxableIncome».hasEntry obj then pos (TaxKernel.K.«wvTaxableIncome».int obj)
    else if TaxKernel.K.«ptetIncome».hasEntry obj then pos (TaxKernel.K.«ptetIncome».int obj)
    else if y == 2026 && TaxKernel.K.«wvIncome».hasEntry obj then pos (TaxKernel.K.«wvIncome».int obj)
    else if TaxKernel.K.«netIncome».hasEntry obj then pos (TaxKernel.K.«netIncome».int obj)
    else pos (TaxKernel.K.«taxableIncome».int obj)
  let wvInc :=
    if hasApport && !TaxKernel.K.«wvTaxableIncome».hasEntry obj && !(y == 2026 && TaxKernel.K.«wvIncome».hasEntry obj) then
      divR .halfUp (inc0 * min wvSales totSales) totSales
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
  let ppt := pos (TaxKernel.K.«personalPropertyTaxPaid».int obj)
  let eligible := TaxKernel.K.«smallBusiness».bool obj && ppt > 0
    && (!TaxKernel.K.«personalPropertyAppraisedValue».hasEntry obj || pos (TaxKernel.K.«personalPropertyAppraisedValue».int obj) ≤ 1000000)
  if !eligible then [] else
  let cr := divR .halfUp (ppt * 50) 100
  [charge .pit "West Virginia Small Business Property Tax Adjustment Credit (SB-1)" ppt id (fun _ => 0)
    (credit := cr) (refundable := true) (level := .state)
    (statute := s!"W. Va. Code § 11-13MM-5: refundable 50% small business personal property tax credit ({cr} on {ppt}); {y}")]

/-- `W. Va. Code §§ 11-24-12, 21A-2C-4`: Schedule J Military Incentive Credit (employer hiring credit).
`§ 21A-2C-4(b)`: per employee, on the "employee's wage base ... the first $5,000 in wages or compensation actually paid":
(1) economically disadvantaged Vietnam era / Korean conflict veteran "thirty percent of the employee's wage base";
(2) disabled veteran "a percentage equal to the percentage of disability ... multiplied by the employee's wage base"
    (VA service-connected disability %, input `vaDisabilityPct`, else `disabilityPct`);
(3) WV National Guard / reserve member "twenty-five percent of the employee's wage base".
Conditions: one-year continuous employment and the eligibility tests of § 21A-2C-3 are not modelled (the wage inputs
are taken as wages of qualifying employees). The inputs carry no employee count, so each category is treated as one
employee ($5,000 wage base per category); with several employees this gives less than the law allows. -/
def wvScheduleJWageBase : Int := 5000
def wvScheduleJVetPct : Int := 30
def wvScheduleJGuardPct : Int := 25

def wvScheduleJCharges (y : Nat) (obj : Json) : List Charge :=
  let wStd := pos (TaxKernel.K.«militaryIncentiveWages».int obj)
  let wDis := pos (TaxKernel.K.«disabledVetWages».int obj)
  let wNg := pos (TaxKernel.K.«nationalGuardWages».int obj)
  if wStd + wDis + wNg <= 0 then [] else
  let disPct : Int :=
    if TaxKernel.K.«vaDisabilityPct».hasEntry obj then min 100 (pos (TaxKernel.K.«vaDisabilityPct».int obj))
    else min 100 (pos (TaxKernel.K.«disabilityPct».int obj))
  let cStd := divR .halfUp (min wStd wvScheduleJWageBase * wvScheduleJVetPct) 100
  let cDis := divR .halfUp (min wDis wvScheduleJWageBase * disPct) 100
  let cNg := divR .halfUp (min wNg wvScheduleJWageBase * wvScheduleJGuardPct) 100
  let cr := cStd + cDis + cNg
  [charge .pit "West Virginia Military Incentive Credit (Schedule J)" (wStd + wDis + wNg) id (fun _ => 0)
    (credit := cr) (refundable := false) (level := .state)
    (statute := s!"W. Va. Code §§ 11-24-12, 21A-2C-4(b): Schedule J employer Military Incentive Credit {cr} (30% / disability {disPct}% / 25% of the first $5,000 wage base per employee); {y}")]

/- Exact-value checks of the credit entitlement (shown in the statute text; as a nonrefundable credit on a zero-gross charge it applies as 0 here, as before), by hand from § 21A-2C-4(b): veteran wages 12,345 -> base 5,000 x 30% = 1,500;
disabled veteran wages 3,333 at 70% -> 2,333.1 -> 2,333; Guard wages 7,777 -> 5,000 x 25% = 1,250; all three -> 5,083. -/
-- provenance: statute (W. Va. Code § 21A-2C-4(b)(1)-(3): "thirty percent", "percentage of disability", "twenty-five percent" of "the first $5,000 in wages"; law/wv_code_21a-2c-4_gl_20261213.md)
#guard ((UsGlobal.WvPit.wvScheduleJCharges 2026 (Lean.Json.mkObj [("militaryIncentiveWages", Lean.toJson (12345:Int))])).map (fun c => (((c.statute.splitOn "Military Incentive Credit 1500 (").length > 1 : Bool), c.credit))) == [(true, (0:Int))]
#guard ((UsGlobal.WvPit.wvScheduleJCharges 2026 (Lean.Json.mkObj [("disabledVetWages", Lean.toJson (3333:Int)), ("vaDisabilityPct", Lean.toJson (70:Int))])).map (fun c => (((c.statute.splitOn "Military Incentive Credit 2333 (").length > 1 : Bool), c.credit))) == [(true, (0:Int))]
#guard ((UsGlobal.WvPit.wvScheduleJCharges 2026 (Lean.Json.mkObj [("nationalGuardWages", Lean.toJson (7777:Int))])).map (fun c => (((c.statute.splitOn "Military Incentive Credit 1250 (").length > 1 : Bool), c.credit))) == [(true, (0:Int))]
#guard ((UsGlobal.WvPit.wvScheduleJCharges 2026 (Lean.Json.mkObj [("militaryIncentiveWages", Lean.toJson (12345:Int)), ("disabledVetWages", Lean.toJson (3333:Int)), ("vaDisabilityPct", Lean.toJson (70:Int)), ("nationalGuardWages", Lean.toJson (7777:Int))])).map (fun c => (((c.statute.splitOn "Military Incentive Credit 5083 (").length > 1 : Bool), c.credit))) == [(true, (0:Int))]

/-- `W. Va. Code §§ 11-13MM-3, 11-13MM-4`: Refundable Disabled Veteran Real Property Tax Credit (DV-1, 100%)
and Motor Vehicle Property Tax Adjustment Credit (MV-1, 100%). -/
def wvDvMvCharges (y : Nat) (h : Json) : List Charge :=
  let dvTax := pos (TaxKernel.K.«realPropertyTaxPaid».int h)
  let dvElig := (TaxKernel.K.«disabledVeteran».bool h || TaxKernel.K.«eligibleWidowedSpouse».bool h) && dvTax > 0
  let cDv :=
    if dvElig then
      [charge .pit "West Virginia Disabled Veteran Real Property Tax Credit (DV-1)" dvTax id (fun _ => 0)
        (credit := dvTax) (refundable := true) (level := .state)
        (statute := s!"W. Va. Code § 11-13MM-4: 100% refundable disabled veteran real property tax credit ({dvTax}); {y}")]
    else []
  let mvTax := pos (TaxKernel.K.«motorVehiclePropertyTaxPaid».int h)
  let cMv :=
    if mvTax > 0 then
      [charge .pit "West Virginia Motor Vehicle Property Tax Adjustment Credit (MV-1)" mvTax id (fun _ => 0)
        (credit := mvTax) (refundable := true) (level := .state)
        (statute := s!"W. Va. Code § 11-13MM-3: 100% refundable motor vehicle personal property tax credit ({mvTax}); {y}")]
    else []
  cDv ++ cMv

/-- `W. Va. Code §§ 11-13-2d, 11-13-2e, 11-13-2o`: West Virginia Public Utility Business and Occupation Tax (2026).
- `§ 11-13-2d(a)`: gross income rates: street/electric railway 0 from 1 Jan 2017 (§ 11-13-2d(e): "no person engaging ... in the service or business of street and interurban and electric railways is subject to the tax"; the 1.4% of (a)(1) no longer applies), water 4.4% (440 bp, excl. municipal),
  natural gas 4.29% (429 bp; exempt if separately metered for chemical mfg hydrogen/CO), toll bridge 4.29% (429 bp),
  other public utility 2.86% (286 bp); railroad, pipeline, telephone, telegraph, water carrier, motor carrier excluded (0%).
- `§ 11-13-2e(a)`: gas storage business $0.05 per net dekatherm injected or withdrawn (adjusted by storage utilization index if supplied).
- `§ 11-13-2o(b)`: electric power capacity $22.78/kW ($20.70/kW with flue gas desulfurization); out-of-state generated
  electricity sold to WV consumers $0.0019/kWh ($0.0005/kWh for large manufacturing >200,000 kWh/yr). -/
def wvUtilityBoCharges (y : Nat) (obj : Json) : List Charge :=
  if y != 2026 then [] else
  let gross := pos (TaxKernel.K.«wvUtilityGrossIncome».int obj)
  let dth := pos (TaxKernel.K.«wvGasStorageDekatherms».int obj)
  let kw := pos (TaxKernel.K.«wvElectricCapacityKw».int obj)
  let kwh := pos (TaxKernel.K.«wvElectricOutOfStateKwh».int obj)
  let cGross :=
    if !TaxKernel.K.«wvUtilityGrossIncome».hasEntry obj then [] else
    let ut := (TaxKernel.K.«wvUtilityType».str obj).toLower
    let rateBp : Int :=
      if ut == "streetrailway" || ut == "street_railway" || ut == "electricrailway" then 0
      else if ut == "water" then 440
      else if ut == "naturalgas" || ut == "natural_gas" || ut == "gas" then
        if TaxKernel.K.«chemicalMfgExemptGas».bool obj then 0 else 429
      else if ut == "tollbridge" || ut == "toll_bridge" then 429
      else if ["railroad", "railroadcar", "express", "pipeline", "telephone", "telegraph",
               "watercarrier", "water_carrier", "motorcarrier", "motor_carrier",
               "municipalwater", "municipal_water"].contains ut then 0
      else 286
    let due := divR .halfUp (gross * rateBp) BP
    [charge .excise "West Virginia public utility business and occupation tax" gross id (fun _ => due) (level := .state)
      (statute := s!"W. Va. Code § 11-13-2d(a): public utility B&O tax on gross income {gross} (type={if ut == "" then "other" else ut}, rate {rateBp} bp): {due}; {y}")]
  let cStorage :=
    if dth <= 0 then [] else
    let due :=
      if TaxKernel.K.«wvStorageUtilIndexBp».hasEntry obj && pos (TaxKernel.K.«wvStorageUtilIndexBp».int obj) > 0 then
        divR .halfUp (dth * 5 * pos (TaxKernel.K.«wvStorageUtilIndexBp».int obj)) (100 * BP)
      else divR .halfUp (dth * 5) 100
    [charge .excise "West Virginia public utility business and occupation tax (gas storage)" dth id (fun _ => due) (level := .state)
      (statute := s!"W. Va. Code § 11-13-2e(a): gas storage B&O tax $0.05/dekatherm on {dth} net dekatherms: {due}; {y}")]
  let cCap :=
    if kw <= 0 then [] else
    let centsPerKw : Int := if TaxKernel.K.«flueGasDesulfurization».bool obj then 2070 else 2278
    let due := divR .halfUp (kw * centsPerKw) 100
    [charge .excise "West Virginia public utility business and occupation tax (electric capacity)" kw id (fun _ => due) (level := .state)
      (statute := s!"W. Va. Code § 11-13-2o(b)(1): electric generating capacity B&O tax {centsPerKw} cents/kW on {kw} kW: {due}; {y}")]
  let cKwh :=
    if kwh <= 0 then [] else
    let tenThousandths : Int := if TaxKernel.K.«largeManufacturing200kKwh».bool obj then 5 else 19
    let due := divR .halfUp (kwh * tenThousandths) 10000
    [charge .excise "West Virginia public utility business and occupation tax (electric sales)" kwh id (fun _ => due) (level := .state)
      (statute := s!"W. Va. Code § 11-13-2o(b)(2): out-of-state electric sales B&O tax {tenThousandths}/10000 $/kWh on {kwh} kWh: {due}; {y}")]
  cGross ++ cStorage ++ cCap ++ cKwh

/- Exact-value checks of the public utility B&O tax (2026), worked by hand from the statute (half-up to the dollar):
gross 1,234,567: water 4.4% = 54,320.948 -> 54,321; natural gas 4.29% = 52,962.9243 -> 52,963; toll bridge 4.29% -> 52,963;
other public utility 2.86% = 35,308.6162 -> 35,309; street railway 0 (§ 11-13-2d(e), from 1 Jan 2017).
Gas storage 123,457 Dth x 5¢ = 6,172.85 -> 6,173. Capacity 12,345 kW x $22.78 = 281,219.10 -> 281,219; with FGD x $20.70 = 255,541.50 -> 255,542.
Out-of-state kWh 1,234,567 x 0.19¢ = 2,345.6773 -> 2,346; large manufacturing x 0.05¢ = 617.2835 -> 617. -/
-- provenance: statute (W. Va. Code § 11-13-2d(a)(2),(4),(5),(6) and (e): "four and four-tenths percent", "four and twenty-nine hundredths percent", "two and eighty-six hundredths percent"; law/wv_code_11-13-2d_gl_20261213.md)
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvUtilityGrossIncome", Lean.toJson (1234567:Int)), ("wvUtilityType", Lean.toJson "water")])).map (·.due)) == [54321]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvUtilityGrossIncome", Lean.toJson (1234567:Int)), ("wvUtilityType", Lean.toJson "naturalgas")])).map (·.due)) == [52963]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvUtilityGrossIncome", Lean.toJson (1234567:Int)), ("wvUtilityType", Lean.toJson "tollbridge")])).map (·.due)) == [52963]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvUtilityGrossIncome", Lean.toJson (1234567:Int)), ("wvUtilityType", Lean.toJson "other")])).map (·.due)) == [35309]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvUtilityGrossIncome", Lean.toJson (1234567:Int)), ("wvUtilityType", Lean.toJson "streetrailway")])).map (·.due)) == [0]
-- provenance: statute (W. Va. Code § 11-13-2e(a): "5¢ multiplied by the sum of ... the net number of dekatherms"; law/wv_code_11-13-2e_gl_20261213.md)
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvGasStorageDekatherms", Lean.toJson (123457:Int))])).map (·.due)) == [6173]
-- provenance: statute (W. Va. Code § 11-13-2o: "$22.78 multiplied by the taxable generating capacity", "$20.70 multiplied by", "nineteen hundredths of one cent times the kilowatt hours", large manufacturing rate; law/wv_code_11-13-2o_gl_20261213.md)
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvElectricCapacityKw", Lean.toJson (12345:Int))])).map (·.due)) == [281219]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvElectricCapacityKw", Lean.toJson (12345:Int)), ("flueGasDesulfurization", Lean.toJson true)])).map (·.due)) == [255542]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvElectricOutOfStateKwh", Lean.toJson (1234567:Int))])).map (·.due)) == [2346]
#guard ((UsGlobal.WvPit.wvUtilityBoCharges 2026 (Lean.Json.mkObj [("wvElectricOutOfStateKwh", Lean.toJson (1234567:Int)), ("largeManufacturing200kKwh", Lean.toJson true)])).map (·.due)) == [617]

/-- `W. Va. Code § 29-3E-7(a)`: West Virginia Fireworks Safety Fee (Form FSF-200, 2026).
12% (1200 bp) on retail sales of consumer fireworks in West Virginia, in addition to consumers sales tax. -/
def wvFireworksFeeCharges (y : Nat) (obj : Json) : List Charge :=
  if y != 2026 then [] else
  let sales := pos (TaxKernel.K.«wvFireworksRetailSales».int obj)
  if sales <= 0 then [] else
  let fee := divR .halfUp (sales * 1200) BP
  [charge .excise "West Virginia fireworks safety fee" sales id (fun _ => fee) (level := .state)
    (statute := s!"W. Va. Code § 29-3E-7(a): 12% (1200 bp) fireworks safety fee (FSF-200) on consumer fireworks retail sales {sales}: {fee}; {y}")]

/-- `W. Va. Code §§ 11-24-4(8), 11-24-6(d), 11-24-7(e), 11-24-13a(j), 11-24-13f`: West Virginia Corporate Net Income Tax (2026).
- Rate (`§ 11-24-4(8)`): 6.5% (650 bp) of West Virginia taxable income.
- Unitary combined reporting (`§§ 11-24-13a(j), 11-24-13f`): mandatory unitary combined reporting; Water's Edge default
  absent affirmative 10-year binding Worldwide election on Form CIT-120OPT (`§ 11-24-13f(b)(5)`).
- Apportionment (`§ 11-24-7(e), (e)(11)(B), (e)(13)`): single sales factor with market-based sourcing for services
  (delivered to WV location) and intangibles (used in WV); throwback eliminated for sales on or after Jan. 1, 2022.
- NOL (`§§ 11-24-6(d), 11-24-3(a)`): post-apportionment deduction conforming to IRC § 172; carryback eliminated
  starting TY 2021; pre-2018 NOL carryforwards up to 100%, post-2017 NOL carryforwards capped at 80% of remaining WV income. -/
def wvCorporateIncomeCharges (y : Nat) (obj : Json) : List Charge :=
  if y != 2026 then [] else
  let isUnitary := TaxKernel.K.«wvUnitaryUsIncome».hasEntry obj || TaxKernel.K.«wvCombinedGroupIncome».hasEntry obj
  if !isUnitary && !TaxKernel.K.«wvCorpIncome».hasEntry obj then [] else
  let worldwide := TaxKernel.K.«wvWorldwideElection».bool obj
  let bizInc : Int :=
    if isUnitary then
      let usInc := TaxKernel.K.«wvUnitaryUsIncome».int obj + TaxKernel.K.«wvCombinedGroupIncome».int obj
      let weAdd := TaxKernel.K.«wvUs20PctForeignIncome».int obj + TaxKernel.K.«wvForeignEciIncome».int obj + TaxKernel.K.«wvCfcSubpartFIncome».int obj
      let nonUs := TaxKernel.K.«wvNonUsForeignIncome».int obj
      pos (usInc + weAdd + (if worldwide then nonUs else 0))
    else
      pos (TaxKernel.K.«wvCorpIncome».int obj)
  -- Single sales factor numerator (market-based sourcing; wvThrowbackSales excluded per § 11-24-7(e)(11)(B))
  let hasDetailSales :=
    TaxKernel.K.«wvTangibleSales».hasEntry obj || TaxKernel.K.«wvMarketServiceSales».hasEntry obj || TaxKernel.K.«wvMarketIntangibleSales».hasEntry obj
  let wvNum : Int :=
    if hasDetailSales then
      pos (TaxKernel.K.«wvTangibleSales».int obj) + pos (TaxKernel.K.«wvMarketServiceSales».int obj) + pos (TaxKernel.K.«wvMarketIntangibleSales».int obj)
    else if TaxKernel.K.«wvCorpSales».hasEntry obj then pos (TaxKernel.K.«wvCorpSales».int obj)
    else pos (TaxKernel.K.«wvSales».int obj)
  let totSales : Int :=
    if isUnitary && worldwide then
      if TaxKernel.K.«wvWorldwideTotalSales».hasEntry obj then pos (TaxKernel.K.«wvWorldwideTotalSales».int obj)
      else if TaxKernel.K.«wvWaterEdgeTotalSales».hasEntry obj then pos (TaxKernel.K.«wvWaterEdgeTotalSales».int obj) + pos (TaxKernel.K.«wvNonUsForeignSales».int obj)
      else pos (TaxKernel.K.«totalSales».int obj) + pos (TaxKernel.K.«wvNonUsForeignSales».int obj)
    else
      if TaxKernel.K.«wvWaterEdgeTotalSales».hasEntry obj then pos (TaxKernel.K.«wvWaterEdgeTotalSales».int obj)
      else pos (TaxKernel.K.«totalSales».int obj)
  let apportInc : Int :=
    if totSales > 0 then divR .halfUp (bizInc * min wvNum totSales) totSales else bizInc
  let sfBp : Int :=
    if totSales > 0 then divR .halfUp (min wvNum totSales * BP) totSales else BP
  let preNol : Int := apportInc + pos (TaxKernel.K.«wvAllocatedIncome».int obj)
  -- Post-apportionment NOL deduction (§ 11-24-6(d), § 11-24-3(a), IRC § 172): carryback disallowed
  let pre18Ded := min preNol (pos (TaxKernel.K.«wvPre2018NolCarryforward».int obj))
  let remAfterPre18 := pos (preNol - pre18Ded)
  let post17Cap := divR .halfUp (remAfterPre18 * 80) 100
  let post17Ded := min post17Cap (pos (TaxKernel.K.«wvNolCarryforward».int obj))
  let nolDed := pre18Ded + post17Ded
  let taxable := pos (preNol - nolDed)
  let taxDue := divR .halfUp (taxable * 650) BP
  let basisStr := if !isUnitary then "separate" else if worldwide then "worldwide (CIT-120OPT, 10-yr binding)" else "water's-edge default"
  [charge .cit "West Virginia corporate net income tax" bizInc (fun _ => taxable) (fun _ => taxDue) (level := .state)
    (statute := s!"W. Va. Code §§ 11-24-4(8), 11-24-6(d), 11-24-7(e), 11-24-13a(j), 11-24-13f: {basisStr} income {bizInc}, single sales factor {wvNum}/{totSales} ({sfBp} bp, throwback excluded), pre-NOL {preNol}, NOL carryforward {nolDed} (carryback disallowed), WV taxable {taxable}, 6.5% CIT = {taxDue}; {y}")]

/-- `W. Va. Code §§ 11-3-1, 11-8-5, 11-8-6, 11-8-6a..6d`: West Virginia Local Property Tax (2026).
- Assessed at 60% of true and actual value (`§ 11-3-1(a)`).
- Statutory maximum regular aggregate levy rates per $100 of assessed value (`§ 11-8-6`, sum of state `§ 11-8-6a`,
  county `§ 11-8-6b`, board of education `§ 11-8-6c`, and municipal `§ 11-8-6d`):
  Class I = $0.50 (50 bp), Class II = $1.00 (100 bp), Class III = $1.50 (150 bp), Class IV = $2.00 (200 bp). -/
def wvPropertyTaxCharges (y : Nat) (obj : Json) (defaultClass : Int) : List Charge :=
  if y != 2026 then [] else
  let hasAssessed := TaxKernel.K.«wvPropertyAssessedValue».hasEntry obj || TaxKernel.K.«assessedValue».hasEntry obj
  let hasMarket := TaxKernel.K.«wvPropertyMarketValue».hasEntry obj || TaxKernel.K.«marketValue».hasEntry obj
  if !hasAssessed && !hasMarket then [] else
  let assessed : Int :=
    if TaxKernel.K.«wvPropertyAssessedValue».hasEntry obj then pos (TaxKernel.K.«wvPropertyAssessedValue».int obj)
    else if TaxKernel.K.«assessedValue».hasEntry obj then pos (TaxKernel.K.«assessedValue».int obj)
    else if TaxKernel.K.«wvPropertyMarketValue».hasEntry obj then divR .halfUp (pos (TaxKernel.K.«wvPropertyMarketValue».int obj) * 60) 100
    else divR .halfUp (pos (TaxKernel.K.«marketValue».int obj) * 60) 100
  if assessed <= 0 then [] else
  let clsKey := if TaxKernel.K.«wvPropertyClass».hasEntry obj then "wvPropertyClass" else "propertyClass"
  let clsStr := (strField obj clsKey).toUpper
  let clsNum : Int :=
    if clsStr == "I" || clsStr == "1" then 1
    else if clsStr == "II" || clsStr == "2" then 2
    else if clsStr == "III" || clsStr == "3" then 3
    else if clsStr == "IV" || clsStr == "4" then 4
    else if hasKey obj clsKey && intField obj clsKey ≥ 1 && intField obj clsKey ≤ 4 then
      intField obj clsKey
    else defaultClass
  let stdRateBp : Int :=
    if clsNum == 1 then 50
    else if clsNum == 2 then 100
    else if clsNum == 3 then 150
    else 200
  let rateBp : Int :=
    if TaxKernel.K.«wvLevyRateBp».hasEntry obj && pos (TaxKernel.K.«wvLevyRateBp».int obj) > 0 then pos (TaxKernel.K.«wvLevyRateBp».int obj)
    else stdRateBp
  let taxDue := divR .halfUp (assessed * rateBp) BP
  [charge .propertyRecurrent "West Virginia local property tax" assessed id (fun _ => taxDue) (level := .local)
    (statute := s!"W. Va. Code §§ 11-3-1(a), 11-8-5, 11-8-6, 11-8-6a..6d: Class {clsNum} property assessed at 60% = {assessed}, levy rate {rateBp} bp: {taxDue}; {y}")]

/-- `W. Va. Code § 11-21-71`, `§ 11-21-4j` & WV Tax Division Form WV IT-100.2A (March 2026, Table 5 Annual):
West Virginia employer income tax withholding (2026).
- `§ 11-21-71(a)`: every employer maintaining an office or transacting business in WV paying taxable wages
  must deduct and withhold state income tax.
- `§ 11-21-71(b)(2)`: $2,000 annual withholding exemption per claimed exemption (`withholdingExemptions`, default 0).
- Form WV IT-100.2A Table 5 Annual (2026 rates: 2.11% / 2.81% / 3.16% / 4.22% / 4.58%):
  - Optional One Earner / One Job (default): thresholds $10,000 / $25,000 / $40,000 / $60,000.
  - Two Earner / Two or More Jobs (`twoEarner` or `twoJobs`): thresholds $7,500 / $18,750 / $30,000 / $45,000. -/
def wvEmployerWithholdingCharges (y : Nat) (obj : Json) : List Charge :=
  if y != 2026 then [] else
  if !TaxKernel.K.«employerWithholdingWages».hasEntry obj then [] else
  let wages := pos (TaxKernel.K.«employerWithholdingWages».int obj)
  if wages <= 0 then [] else
  let exemptions := pos (TaxKernel.K.«withholdingExemptions».int obj)
  let taxable := pos (wages - 2000 * exemptions)
  let twoEarner := TaxKernel.K.«twoEarner».bool obj || TaxKernel.K.«twoJobs».bool obj
  let due :=
    if twoEarner then
      let t1 := min taxable 7500
      let t2 := min (pos (taxable - 7500)) 11250
      let t3 := min (pos (taxable - 18750)) 11250
      let t4 := min (pos (taxable - 30000)) 15000
      let t5 := pos (taxable - 45000)
      divR .halfUp (t1 * 211 + t2 * 281 + t3 * 316 + t4 * 422 + t5 * 458) BP
    else
      wvTax 2026 false taxable
  [charge .payroll "West Virginia employer income tax withholding" wages (fun _ => taxable) (fun _ => due) (level := .state)
    (statute := s!"W. Va. Code §§ 11-21-71, 11-21-4j & Form WV IT-100.2A (March 2026): annual withholding on wages {wages}, {exemptions} exemptions (taxable {taxable}, twoEarner={twoEarner}): {due}; {y}")]

/-- `W. Va. Code §§ 11-15-3(b), 11-15-16(h), 11-15A-10(g), 11-15B-1`: West Virginia Consumers Sales and Use Tax (2026).
- General rate 6% (600 bp); gasoline and special fuel 5% (500 bp) (`§ 11-15-3(b)`).
- Governed by Streamlined Sales and Use Tax Administration Act (`W. Va. Code art. 11-15B`).
- SB 615 (eff. April 7, 2025; `§§ 11-15-16(h), 11-15A-10(g)`): June accelerated payment repealed ($0 prepayment). -/
def wvSalesTaxCharges (y : Nat) (obj : Json) : List Charge :=
  if y != 2026 then [] else
  if !TaxKernel.K.«wvTaxableSales».hasEntry obj && !TaxKernel.K.«wvFuelSales».hasEntry obj && !TaxKernel.K.«wvJuneAcceleratedSales».hasEntry obj then [] else
  let genSales := pos (TaxKernel.K.«wvTaxableSales».int obj)
  let fuelSales := pos (TaxKernel.K.«wvFuelSales».int obj)
  let stateTax := divR .halfUp (genSales * 600 + fuelSales * 500) BP
  let muniBp := min 100 (pos (TaxKernel.K.«wvMunicipalSalesRateBp».int obj))
  let muniTax := if muniBp > 0 && genSales > 0 then divR .halfUp (genSales * muniBp) BP else 0
  let cState :=
    [charge .salesTax "West Virginia consumers sales and use tax" (genSales + fuelSales) id (fun _ => stateTax) (level := .state)
      (statute := s!"W. Va. Code §§ 11-15-3(b), 11-15-16(h), 11-15A-10(g), 11-15B-1: 6% general sales ({genSales}) + 5% fuel ({fuelSales}) = {stateTax}; June accelerated payment repealed by SB 615 ($0); {y}")]
  let cMuni :=
    if muniTax > 0 then
      [charge .salesTax "West Virginia municipal consumers sales and use tax" genSales id (fun _ => muniTax) (level := .local)
        (statute := s!"W. Va. Code § 8-1-5a: municipal sales and use tax {muniBp} bp on {genSales}: {muniTax}; {y}")]
    else []
  cState ++ cMuni

/-- All West Virginia household/individual/fiduciary/PTE charges for tax years 2025 and 2026. -/

def wvCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let y := g.year
  if TaxKernel.K.«usState».str h != "WV" || (y != 2025 && y != 2026) then [] else
  let et := (TaxKernel.K.«entityType».str h).toLower
  -- 1. Standalone excise/interest/penalty/apportionment/property-tax-credit charges applicable on household wrapper too
  let sev := wvSeveranceCharges y h
  let uInt := wvUnderpaymentCharges y h
  let k1Pen := wvK1PenaltyCharges y h
  let pteAp := wvPteApportionAndPtetCharges y h
  let sb1 := wvSb1Charges y h
  let schJ := wvScheduleJCharges y h
  let dvMv := wvDvMvCharges y h
  let propTax26 := wvPropertyTaxCharges y h 2
  let fw26 := wvFireworksFeeCharges y h
  let sales26 := wvSalesTaxCharges y h
  let empWh26 := wvEmployerWithholdingCharges y h
  let extra := sev ++ uInt ++ k1Pen ++ pteAp ++ sb1 ++ schJ ++ dvMv ++ propTax26 ++ fw26 ++ sales26 ++ empWh26

  -- 2. Fiduciary income tax IT-141 (`W. Va. Code § 11-21-18`)
  if et == "trust" || et == "estate" then
    let ti :=
      if TaxKernel.K.«taxableIncome».hasEntry h then pos (TaxKernel.K.«taxableIncome».int h)
      else pos (pos (TaxKernel.K.«agi».int h) - 600)
    let tax := wvTax y false ti
    extra ++ [charge .pit "West Virginia fiduciary income tax" ti id (fun _ => tax) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-18, {if y == 2025 then "11-21-4i" else "11-21-4j"}: fiduciary IT-141 ({et}) on WV taxable income {ti}; {y}")]
  else if et == "partnership" || et == "s_corp" || et == "s-corp" || et == "scorp" || et == "llc" || et == "pte" then
    extra
  else
  let nonres := nonresidentAny h || TaxKernel.K.«nonresident».bool h
  let topBp := wvTopRateBp y
  -- 3. Reciprocal state wage exemption (`W. Va. Code §§ 11-21-40, 11-21-41`)
  let resSt := (TaxKernel.K.«residentState».str h).toUpper
  let wvW := pos (TaxKernel.K.«wvWages».int h) + (if TaxKernel.K.«wvWages».hasEntry h then 0 else pos (TaxKernel.K.«wages».int h))
  if wvReciprocalStates.contains resSt && !TaxKernel.K.«wvSourceIncome».hasEntry h && !TaxKernel.K.«wvSourcePassThroughIncome».hasEntry h then
    extra ++ [charge .pit "West Virginia income tax (reciprocal state wage exemption)" wvW (fun _ => 0) (fun _ => 0) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-40, 11-21-41: full-year resident of reciprocal state {resSt} exempt from WV PIT on WV wages {wvW}; {y}")]
  -- 4. Nonresident composite return IT-140NRC (`W. Va. Code § 11-21-51a`)
  else if nonres && TaxKernel.K.«compositeReturn».bool h && pos (TaxKernel.K.«wvSourceIncome».int h) > 0 then
    let src := pos (TaxKernel.K.«wvSourceIncome».int h)
    let tax := divR .halfUp (src * topBp) BP
    let fee : Int := 50
    extra ++ [charge .pit "West Virginia nonresident composite income tax (IT-140NRC)" src id (fun _ => tax + fee) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-51a, {if y == 2025 then "11-21-4i(d)" else "11-21-4j(d)"}: composite tax {tax} ({topBp} bp on {src}) plus $50 processing fee; {y}")]
  -- 5. Nonresident pass-through entity withholding (`W. Va. Code § 11-21-71a`)
  else if nonres && pos (TaxKernel.K.«wvSourcePassThroughIncome».int h) > 0 then
    let src := pos (TaxKernel.K.«wvSourcePassThroughIncome».int h)
    let wh := if TaxKernel.K.«nrw4Exemption».bool h then 0 else divR .halfUp (src * topBp) BP
    extra ++ [charge .pit "West Virginia nonresident pass-through entity withholding" src id (fun _ => wh) (level := .state)
      (statute := s!"W. Va. Code §§ 11-21-71a, {if y == 2025 then "11-21-4i(d)" else "11-21-4j(d)"}: nonresident partner/shareholder withholding at {topBp} bp on {src} (NRW-4 exempt={TaxKernel.K.«nrw4Exemption».bool h}); {y}")]
  else
  -- 6. Regular WV Individual PIT (`W. Va. Code §§ 11-21-4i / 4j, 11-21-11, 11-21-12, 11-21-16, 11-21-20, 11-21-22, 11-21-23`)
  let fs := (TaxKernel.K.«filingStatus».str h).toLower
  let mfs := fs == "married_filing_separately" || fs == "mfs" || (g.household.married && TaxKernel.K.«filingSeparately».bool h)
  let mfj := !mfs && (g.household.married || fs == "married_filing_jointly" || fs == "mfj")
  let f1040 := fedAgiEitc? g g.raw
  let fedAgi0 := (f1040.map Prod.fst).getD 0
  let fallbackAgi :=
    if TaxKernel.K.«agi».hasEntry h then pos (TaxKernel.K.«agi».int h)
    else if TaxKernel.K.«wages».hasEntry h then pos (TaxKernel.K.«wages».int h)
    else 0
  let hasAdultsIncome := g.household.adults.any (fun a => a.wages != 0 || a.selfEmployment != 0 || a.pension != 0)
    || g.household.interest != 0 || g.household.dividends != 0 || g.household.capitalGains != 0 || g.household.rentalIncome != 0
    || !g.incomes.isEmpty
  let usedFallbackAgi := fedAgi0 == 0 && !hasAdultsIncome && fallbackAgi > 0
  let fedAgi := if usedFallbackAgi then fallbackAgi else fedAgi0
  let hasPitCreditInputs := TaxKernel.K.«volunteerFirefighter».bool h || TaxKernel.K.«spouseVolunteerFirefighter».bool h
    || pos (TaxKernel.K.«adoptionExpenses».int h) > 0 || pos (TaxKernel.K.«nonfamilyAdoptions».int h) > 0
    || pos (TaxKernel.K.«concealedCarryTrainingCost».int h) > 0 || pos (TaxKernel.K.«concealedCarryPermitFee».int h) > 0
    || pos (TaxKernel.K.«propertyTaxPaid».int h) > 0 || pos (TaxKernel.K.«ptetCreditEK1».int h) > 0
    || pos (TaxKernel.K.«otherStateTaxPaid».int h) > 0 || TaxKernel.K.«permanentlyDisabled».bool h
  -- If there is no individual income and no individual PIT credit inputs, and standalone charges fired, emit only standalone charges.
  if fedAgi == 0 && !hasAdultsIncome && !hasPitCreditInputs && !extra.isEmpty then
    extra
  else
  -- Federally taxable Social Security (`W. Va. Code § 11-21-12(c)(8)`):
  -- 2025: 100% exempt if FAGI ≤ $50,000 ($100,000 MFJ), else 65% exempt (`(c)(8)(D)`).
  -- 2026: 100% exempt for all filers (`(c)(8)(E)`).
  -- When FAGI is supplied via top-level `agi` alongside `socialSecurity` (without adults[] income) in 2026,
  -- solve IRC § 86(a)-(c) for the taxable Social Security portion included in FAGI (otherInc = FAGI - ssIncl).
  let fedAgiNoSs := (fedAgiEitc? g (zeroKeys ["socialSecurity"] g.raw)).map Prod.fst |>.getD fedAgi
  let ssIncl :=
    if y >= 2026 && usedFallbackAgi then
      let topSs := pos (TaxKernel.K.«socialSecurity».int h)
      if topSs <= 0 then 0 else
      let (b1, b2) : Int × Int :=
        if mfs then (0, 0) else if mfj then (32000, 44000) else (25000, 34000)
      let halfSs := divR .halfUp topSs 2
      let cap85 := divR .halfUp (topSs * 85) 100
      let tier1 := min halfSs (divR .halfUp (b2 - b1) 2)
      let agiB2 := b2 - halfSs + tier1
      let rawIncl :=
        if fedAgi + halfSs <= b1 then 0
        else if fedAgi <= agiB2 then
          min halfSs (divR .halfUp (fedAgi + halfSs - b1) 3)
        else
          min cap85 (divR .halfUp (85 * (fedAgi + halfSs - b2) + 100 * tier1) 185)
      min fedAgi (pos rawIncl)
    else
      pos (fedAgi - fedAgiNoSs)
  let ssEx :=
    if y >= 2026 then ssIncl
    else if fedAgi ≤ (if mfj then 100000 else 50000) then ssIncl
    else divR .halfUp (ssIncl * 65) 100
  -- US government obligation interest subtraction (`W. Va. Code § 11-21-12(c)(1)`)
  let usOblig := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) (pos g.household.interest)
  -- Schedule H Senior (65+) / Permanently & Totally Disabled Modification (`W. Va. Code § 11-21-12(c)(9)`):
  -- Up to $8,000 per qualifying individual, offset dollar-for-dollar by other § 11-21-12(c) subtractions (e.g. SS, US interest).
  let filers := g.household.adults.take (if mfj then 2 else 1)
  let qualCount : Int :=
    let fromAdults := (filers.filter (fun a => a.age >= 65)).length
    let fromTopAge : Int :=
      if y >= 2026 && fromAdults == 0 && TaxKernel.K.«age».hasEntry h && TaxKernel.K.«age».int h >= 65 then 1 else 0
    let disFlag := if TaxKernel.K.«permanentlyDisabled».bool h then 1 else 0
    let spDisFlag := if mfj && TaxKernel.K.«spousePermanentlyDisabled».bool h then 1 else 0
    max (max fromAdults fromTopAge) (disFlag + spDisFlag)
  let seniorMod := min (pos (fedAgi - ssEx - usOblig)) (pos (8000 * qualCount - (ssEx + usOblig)))
  let wvAgi := pos (fedAgi - ssEx - usOblig - seniorMod)
  -- Personal exemptions (`W. Va. Code § 11-21-16`): $2,000 per exemption, or $500 if claimed as a dependent on another return.
  let filerCount : Int := if mfj then 2 else 1
  let depCount : Int := max g.household.children.length (pos (TaxKernel.K.«dependents».int h))
  let exCount : Int := filerCount + depCount
  let claimedDep := TaxKernel.K.«claimedAsDependent».bool h
  let exAmt : Int := if claimedDep then 500 else 2000 * exCount
  let taxable := pos (wvAgi - exAmt)
  let grossTax := wvTax y mfs taxable

  -- Nonrefundable credits against WV PIT:
  -- (a) Family Tax Credit FTC-1 (`W. Va. Code §§ 11-21-22, 11-21-22b`):
  --     Applies when not subject to federal AMT; based on modified FAGI (FAGI + tax-exempt interest) and family size.
  let fedAmt := TaxKernel.K.«federalAmt».bool h
  let modFagiFtc := fedAgi + pos (TaxKernel.K.«taxExemptInterest».int h)
  let ftcPct := if fedAmt || claimedDep then 0 else wvFtcPct y mfs exCount modFagiFtc
  let ftcCr := divR .halfUp (grossTax * ftcPct) 100
  let afterFtc := pos (grossTax - ftcCr)

  -- (b) Schedule E credit for income tax paid to another state (`W. Va. Code § 11-21-20`):
  let otherTax := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)
  let otherInc := if TaxKernel.K.«otherStateIncome».hasEntry h then pos (TaxKernel.K.«otherStateIncome».int h) else wvAgi
  let schECr :=
    if !nonres && otherTax > 0 && wvAgi > 0 then
      min afterFtc (min otherTax (divR .halfUp (grossTax * min otherInc wvAgi) wvAgi))
    else 0
  let afterSchE := pos (afterFtc - schECr)

  -- (c) Nonfamily Adoption NFA-1 (`§ 11-21-10a`: $5,000/child), Volunteer Firefighter VFTC-1 (`§ 11-13JJ-3`: $1,000/filer),
  --     Concealed Carry Training CCGP-1 (`§ 61-7-4(s)`: up to $50).
  let nfaCount : Int :=
    if pos (TaxKernel.K.«nonfamilyAdoptions».int h) > 0 then pos (TaxKernel.K.«nonfamilyAdoptions».int h)
    else if pos (TaxKernel.K.«adoptionExpenses».int h) > 0 then 1 else 0
  let nfaEnt := 5000 * nfaCount
  let vftcEnt : Int := (if TaxKernel.K.«volunteerFirefighter».bool h then 1000 else 0) + (if mfj && TaxKernel.K.«spouseVolunteerFirefighter».bool h then 1000 else 0)
  let ccgpEnt : Int := min 50 (pos (TaxKernel.K.«concealedCarryTrainingCost».int h) + pos (TaxKernel.K.«concealedCarryPermitFee».int h))
  let specEnt := nfaEnt + vftcEnt + ccgpEnt
  let specCr := min afterSchE specEnt
  let afterSpec := pos (afterSchE - specCr)

  -- (d) Elective Pass-Through Entity Credit EK-1 (`W. Va. Code § 11-21-3a(q)`): nonrefundable, 5-year carryforward.
  let ek1Ent := pos (TaxKernel.K.«ptetCreditEK1».int h)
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
  let propTax := pos (TaxKernel.K.«propertyTaxPaid».int h)
  let ghi := if TaxKernel.K.«grossHouseholdIncome».hasEntry h then pos (TaxKernel.K.«grossHouseholdIncome».int h) else fedAgi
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
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "WV" then [] else
  wvSeveranceCharges y c
    ++ wvPteApportionAndPtetCharges y c
    ++ wvSb1Charges y c
    ++ wvScheduleJCharges y c
    ++ wvUnderpaymentCharges y c
    ++ wvK1PenaltyCharges y c
    ++ wvUtilityBoCharges y c
    ++ wvFireworksFeeCharges y c
    ++ wvCorporateIncomeCharges y c
    ++ wvPropertyTaxCharges y c 4
    ++ wvSalesTaxCharges y c
    ++ wvEmployerWithholdingCharges y c

def wvNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "WV" then [] else
  partYearNoteFor h "West Virginia" "wvSourceIncome" ++
  if g.year != 2025 && g.year != 2026 then
    ["1100 grade C: West Virginia income tax is modelled only for tax years 2025 and 2026"]
  else []

end UsGlobal.WvPit

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored W. Va. Code § 11-21-4j rates (UsGlobal/Anchors.lean); not the model's output)
section B7Wv
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- W. Va. Code § 11-21-4j (tax years from 2026): 2.11 % to $10,000, 2.81 % to $25,000, 3.16 % to $40,000, 4.22 % to
   $60,000, 4.58 % above. § 11-21-18: a trust's taxable income on this scale: 10,000 -> 211;
   60,025 -> 211 + 421.50 + 474 + 844 + 1.145 = 1,951.645, to the whole dollar 1,952; 85,000 -> 1,950.50 + 4.58 % x 25,000 (1,145) =
   3,095.50 (half up 3,096). § 11-21-51a: a nonresident composite return at the top rate plus the $50 processing fee:
   100,000 -> 4,580 + 50 = 4,630. § 11-21-71a: nonresident pass-through withholding at the top rate: 100,000 -> 4,580. -/
-- provenance: statute (W. Va. Code §§ 11-21-4j, 11-21-18, via anchor anchor_UsGlobal_WvPit_wvTax_2026)
#guard ((UsGlobal.WvPit.wvCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WV\",\"entityType\":\"trust\",\"taxableIncome\":10000,\"adults\":[{\"age\":40}]}}")).filter (·.tax == "West Virginia fiduciary income tax")).map (·.due) == [211]
#guard ((UsGlobal.WvPit.wvCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WV\",\"entityType\":\"trust\",\"taxableIncome\":60025,\"adults\":[{\"age\":40}]}}")).filter (·.tax == "West Virginia fiduciary income tax")).map (·.due) == [1952]
#guard ((UsGlobal.WvPit.wvCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WV\",\"entityType\":\"trust\",\"taxableIncome\":85000,\"adults\":[{\"age\":40}]}}")).filter (·.tax == "West Virginia fiduciary income tax")).map (·.due) == [3096]
-- provenance: statute (W. Va. Code §§ 11-21-4j (d), 11-21-51a, 11-21-71a, via anchor anchor_UsGlobal_WvPit_wvTopRateBp)
#guard ((UsGlobal.WvPit.wvCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WV\",\"nonresident\":true,\"compositeReturn\":true,\"wvSourceIncome\":100000,\"adults\":[{\"age\":40}]}}")).filter (·.tax == "West Virginia nonresident composite income tax (IT-140NRC)")).map (·.due) == [4630]
#guard ((UsGlobal.WvPit.wvCharges (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"WV\",\"nonresident\":true,\"wvSourcePassThroughIncome\":100000,\"adults\":[{\"age\":40}]}}")).filter (·.tax == "West Virginia nonresident pass-through entity withholding")).map (·.due) == [4580]
-- provenance: statute (W. Va. Code § 11-8-6 aggregate levy caps 50¢ / $1 / $1.50 / $2 per $100 assessed; § 11-3-1(a) assessment at sixty percent; law/wv_code_11-8-6_gl_20261213.md, law/wv_code_11-3-1_gl_20261213.md). Class I assessed 123,457 x 0.50% = 617.285 -> 617; Class II 123,457 x 1% = 1,234.57 -> 1235; Class III 123,457 x 1.5% = 1,851.855 -> 1852; Class IV market 205,762 x 60% = 123,457.2 -> 123,457 assessed x 2% = 2,469.14 -> 2469 (half-up)
#guard ((UsGlobal.WvPit.wvPropertyTaxCharges 2026 (Lean.Json.mkObj [("wvPropertyAssessedValue", Lean.toJson (123457:Int)), ("wvPropertyClass", Lean.toJson "I")]) 4).map (·.due)) == [617]
#guard ((UsGlobal.WvPit.wvPropertyTaxCharges 2026 (Lean.Json.mkObj [("wvPropertyAssessedValue", Lean.toJson (123457:Int)), ("wvPropertyClass", Lean.toJson "II")]) 4).map (·.due)) == [1235]
#guard ((UsGlobal.WvPit.wvPropertyTaxCharges 2026 (Lean.Json.mkObj [("wvPropertyAssessedValue", Lean.toJson (123457:Int)), ("wvPropertyClass", Lean.toJson "III")]) 4).map (·.due)) == [1852]
#guard ((UsGlobal.WvPit.wvPropertyTaxCharges 2026 (Lean.Json.mkObj [("wvPropertyMarketValue", Lean.toJson (205762:Int)), ("wvPropertyClass", Lean.toJson "IV")]) 1).map (·.due)) == [2469]
end B7Wv
-- B7 statute tests: end

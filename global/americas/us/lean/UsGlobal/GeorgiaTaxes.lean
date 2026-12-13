import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Georgia: property tax & homestead exemptions, corporate net worth tax,
local sales tax on exempt food (groceries), elective PTET & owner adjustment,
and annual motor vehicle ad valorem tax (uso64, tax year 2026)

Official sources read (held copies in `/tmp/uso64/ga_law/`):
- O.C.G.A. § 48-5-1 et seq., § 48-5-7, §§ 48-5-40, 48-5-44, 48-5-47, 48-5-47.1, 48-5-48,
  48-5-48.4, 48-5-52, 48-5-52.1; GA DOR Property Tax Homestead Exemptions
  (`https://dor.georgia.gov/property-tax-homestead-exemptions`) and Millage Rates
  (`https://dor.georgia.gov/property-tax-millage-rates`):
  assessed value = 40% of fair market value; state millage rate = 0 since Jan 1, 2016;
  1 mill = $1 per $1,000 of assessed value; statewide homestead exemptions:
  $2,000 standard (county & school), $4,000 age 65+ county (prior-year net income <= $10,000
  excluding retirement/pension/disability up to $99,648 max SS exclusion), $10,000 age 62+
  school (same income test), age 62+ floating county exemption (household income <= $30,000
  and FMV increase > $10,000 above base year), disabled veteran / KIA spouse ($126,526 cap
  per 38 U.S.C. § 2102 off county, school, and city), unremarried surviving spouse of peace
  officer / firefighter killed in line of duty (100% exemption); counties/schools/cities
  may provide local homestead exemptions.
- O.C.G.A. §§ 48-13-72, 48-13-73; GA DOR 2025 Form IT-611S S-Corporation Income Tax Booklet
  pp. 15–16 (`https://dor.georgia.gov/document/document/2025-it-611s-s-corporation-income-tax-booklet/download`):
  corporate net worth tax graduated table from $0 (<= $100,000, return still required) through
  $5,000 (> $22,000,000); domestic/domesticated corporations 100% net worth, foreign
  corporations apportioned by Schedule 2 property/receipts ratio; initial short period
  < 6 months pays 50%; non-initial short period prorated by months/12; final liquidated $0.
- O.C.G.A. § 48-8-3(57); GA DOR Q4 2026 Sales Tax Rate Charts (eff. Oct 1, 2026) — General,
  TSPLOST-Exempt (`TE`), and Miscellaneous (`044F` DeKalb Not Atlanta Exempt Food 3%):
  exempt food is exempt from the 4% state sales tax and TSPLOST (and SPLOST in 044F DeKalb
  Not Atlanta), subject to all other applicable local sales taxes.
- O.C.G.A. §§ 48-7-20, 48-7-23, 48-7-23(b) (HB 149; HB 111 / HB 463); GA DOR HB 149 PTET FAQ
  (`https://dor.georgia.gov/hb-149-pass-through-entity-tax-faq`), 2025 IT-611S pp. 6 & 19,
  2025 IT-611 pp. 15–16: annual irrevocable entity-level election on Form 600S/700 taxed at
  the individual flat rate (4.99% for tax year 2026); NOLs stay at entity (post-2017 NOL
  capped at 80% of GA net income); irrevocable credit pass-through election; corporate-style
  estimated tax (Form 602-ES) when GA net income > $25,000 with 5% failure-to-pay penalty;
  owners exclude PTE income (`PTEDED`) or add back PTE loss (`PTEADD`) on Form 500 Sch. 1.
- O.C.G.A. § 48-5-442 et seq.; GA DOR Vehicle Taxes — TAVT and Annual Ad Valorem Tax
  (`https://dor.georgia.gov/motor-vehicles/vehicle-taxes-title-ad-valorem-tax-tavt-and-annual-ad-valorem-tax`):
  annual ad valorem tax on vehicles purchased before Mar 1, 2013 and non-titled vehicles/trailers
  at 40% of FMV times district millage rate, plus 10% late penalty if paid after birthday.

Input keys (each active only when present and `year == 2026`):
- `gaPropertyTax`: `propertyFMV`, `homestead`, `homesteadType`, `priorYearNetIncome`,
  `retirementIncome`, `ssMaxExclusion`, `householdIncome`, `baseYearFMV`, `vaCapExemption`,
  `localCountyExemption`, `localSchoolExemption`, `localCityExemption`, `localReplacesState`,
  `countyMillsM`, `schoolMillsM`, `cityMillsM` (thousandths of a mill; 1 mill = 1000).
- `gaNetWorthTax`: `netWorth`, `foreign`, `apportionmentBp`, `gaProperty`, `totalProperty`,
  `gaReceipts`, `totalReceipts`, `initialShortUnder6Months`, `shortPeriodMonths`, `finalLiquidated`.
- `gaGrocerySalesTax`: `groceries` (or `foodSales`), `jurisdiction`, `localFoodRateBp`,
  `tsplostExemptRateBp`, `generalRateBp`, `tsplostRateBp`.
- `gaPtet`: `elected`, `gaNetIncome`, `pre2018Nol`, `post2017Nol`, `nolCarryforward`,
  `entityCredits`, `passThroughCreditsIrrevocable`, `estimatedPaid`, `computeFailurePenalty`,
  `uetPenalty`, `ownerPteIncome`, `ownerPteLoss`.
- `gaVehicleAdValorem`: `fmv` (or `vehicleFMV`), `purchasedBeforeMar2013`, `nonTitledOrTrailer`,
  `districtMillsM`, `lateAfterBirthday`.
-/
namespace UsGlobal.GeorgiaTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def strField (j : Json) (k : String) (dflt : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => dflt

def yearOk (g : CanonGlobal) : Bool := g.year == 2026

/-- The object under `k`: household first, then top level, then company record. -/
def inputByName (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- `inputByName` on a declared key of kind `object` (kind-checked; `inputByName` is for keys computed at run time). -/
def input (g : CanonGlobal) (key : TaxKernel.InputKey) (_h : key.kind ∈ TaxKernel.objKinds := by decide) :
    Option Json :=
  inputByName g key.name

/-! ## 1. Property tax & homestead exemptions (`gaPropertyTax`, O.C.G.A. § 48-5-1 et seq.) -/

def millTax (taxableAssessed millsM : Int) : Int :=
  if taxableAssessed ≤ 0 || millsM ≤ 0 then 0
  else divR .halfUp (taxableAssessed * millsM) 1000000

def propertyTaxBreakdown (fmv : Int) (homestead : Bool) (hType : String)
    (priorNetInc retInc ssMaxEx hhInc baseYearFmv vaCap : Int)
    (locCounty locSchool locCity : Int) (locReplaces : Bool)
    (countyM schoolM cityM : Int) : Int × Int × Int × Int × Int × Int :=
  let assessed := divR .halfUp (pos fmv * 40) 100
  let adjPriorInc := pos (pos priorNetInc - min (pos retInc) (pos ssMaxEx))
  let incQual := adjPriorInc ≤ 10000
  let floatQual := homestead && hType == "floating62" && pos hhInc ≤ 30000 && (pos fmv - pos baseYearFmv) > 10000
  let (stCountyEx, stSchoolEx, stCityEx) :=
    if !homestead then (0, 0, 0)
    else match hType with
    | "fallenOfficerSpouse" => (assessed, assessed, assessed)
    | "disabledVeteran" | "killedInActionSpouse" => (pos vaCap, pos vaCap, pos vaCap)
    | "age65" => (if incQual then 4000 else 2000, 2000, 0)
    | "age62School" => (2000, if incQual then 10000 else 2000, 0)
    | "age65AndSchool" => (if incQual then 4000 else 2000, if incQual then 10000 else 2000, 0)
    | "floating62" => (if floatQual then 0 else 2000, 2000, 0)
    | _ => (2000, 2000, 0)
  let combineEx (stEx locEx : Int) : Int :=
    if locEx ≤ 0 then stEx
    else if locReplaces then max stEx locEx
    else stEx + locEx
  let countyTaxable :=
    if floatQual then
      let frozen := min assessed (divR .halfUp (pos baseYearFmv * 40) 100)
      if locCounty > 0 then min frozen (pos (assessed - locCounty)) else frozen
    else pos (assessed - combineEx stCountyEx (pos locCounty))
  let schoolTaxable := pos (assessed - combineEx stSchoolEx (pos locSchool))
  let cityTaxable := pos (assessed - combineEx stCityEx (pos locCity))
  (countyTaxable, millTax countyTaxable countyM,
   schoolTaxable, millTax schoolTaxable schoolM,
   cityTaxable, millTax cityTaxable cityM)

def propertyTaxCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := pos (TaxKernel.K.«propertyFmv».int o)
    let homestead := TaxKernel.K.«homestead».bool o false
    let hType := strField o TaxKernel.K.«homesteadType».name "standard"
    let priorNet := TaxKernel.K.«priorYearNetIncome».int o 0
    let retInc := TaxKernel.K.«retirementIncome».int o 0
    let ssMax := if TaxKernel.K.«ssMaxExclusion».has o then TaxKernel.K.«ssMaxExclusion».int o 99648 else 99648
    let hhInc := TaxKernel.K.«householdIncome».int o 0
    let baseFmv := TaxKernel.K.«baseYearFMV».int o 0
    let vaCap := if TaxKernel.K.«vaCapExemption».has o then TaxKernel.K.«vaCapExemption».int o 126526 else 126526
    let locC := pos (TaxKernel.K.«localCountyExemption».int o)
    let locS := pos (TaxKernel.K.«localSchoolExemption».int o)
    let locCi := pos (TaxKernel.K.«localCityExemption».int o)
    let locRep := TaxKernel.K.«localReplacesState».bool o true
    let cM := pos (TaxKernel.K.«countyMillsM».int o)
    let sM := pos (TaxKernel.K.«schoolMillsM».int o)
    let ciM := pos (TaxKernel.K.«cityMillsM».int o)
    let (cTaxable, cTax, sTaxable, sTax, ciTaxable, ciTax) :=
      propertyTaxBreakdown fmv homestead hType priorNet retInc ssMax hhInc baseFmv vaCap
        locC locS locCi locRep cM sM ciM
    (if cM > 0 then
      [charge .propertyRecurrent "Georgia county property tax" fmv (fun _ => cTaxable) (fun _ => cTax)
        (level := .local)
        (statute := s!"O.C.G.A. §§ 48-5-7, 48-5-44..48-5-52.1 (2026): 40% assessed value, homestead={homestead} ({hType}), county millage {cM}/1000 mills")]
     else []) ++
    (if sM > 0 then
      [charge .propertyRecurrent "Georgia school district property tax" fmv (fun _ => sTaxable) (fun _ => sTax)
        (level := .local)
        (statute := s!"O.C.G.A. §§ 48-5-7, 48-5-44..48-5-52.1 (2026): 40% assessed value, homestead={homestead} ({hType}), school millage {sM}/1000 mills")]
     else []) ++
    (if ciM > 0 then
      [charge .propertyRecurrent "Georgia municipal property tax" fmv (fun _ => ciTaxable) (fun _ => ciTax)
        (level := .local)
        (statute := s!"O.C.G.A. §§ 48-5-7, 48-5-48..48-5-52.1 (2026): 40% assessed value, homestead={homestead} ({hType}), city millage {ciM}/1000 mills")]
     else [])

/-! ## 2. Corporate Net Worth Tax (`gaNetWorthTax`, O.C.G.A. §§ 48-13-72, 48-13-73) -/

def netWorthScale (nw : Int) : Int :=
  if nw ≤ 100000 then 0
  else if nw ≤ 150000 then 125
  else if nw ≤ 200000 then 150
  else if nw ≤ 300000 then 200
  else if nw ≤ 500000 then 250
  else if nw ≤ 750000 then 300
  else if nw ≤ 1000000 then 500
  else if nw ≤ 2000000 then 750
  else if nw ≤ 4000000 then 1000
  else if nw ≤ 6000000 then 1250
  else if nw ≤ 8000000 then 1500
  else if nw ≤ 10000000 then 1750
  else if nw ≤ 12000000 then 2000
  else if nw ≤ 14000000 then 2500
  else if nw ≤ 16000000 then 3000
  else if nw ≤ 18000000 then 3500
  else if nw ≤ 20000000 then 4000
  else if nw ≤ 22000000 then 4500
  else 5000

def netWorthTaxCalc (nw : Int) (foreign : Bool) (appBp gaP totP gaR totR : Int)
    (initShort : Bool) (shortMonths : Int) (finalLiq : Bool) : Int × Int :=
  let baseNw :=
    if !foreign then pos nw
    else if appBp > 0 then divR .halfUp (pos nw * appBp) BP
    else if totP > 0 && totR > 0 then
      divR .halfUp (pos nw * (pos gaP * totR + pos gaR * totP)) (2 * totP * totR)
    else if totP > 0 then divR .halfUp (pos nw * pos gaP) totP
    else if totR > 0 then divR .halfUp (pos nw * pos gaR) totR
    else pos nw
  let tax :=
    if finalLiq then 0
    else
      let full := netWorthScale baseNw
      if initShort then divR .halfUp full 2
      else if shortMonths > 0 && shortMonths < 12 then divR .halfUp (full * shortMonths) 12
      else full
  (baseNw, tax)

def netWorthCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaNetWorthTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (TaxKernel.K.«netWorth».int o)
    let foreign := TaxKernel.K.«foreign».bool o false
    let appBp := pos (TaxKernel.K.«apportionmentBp».int o)
    let gaP := pos (TaxKernel.K.«gaProperty».int o)
    let totP := pos (TaxKernel.K.«totalProperty».int o)
    let gaR := pos (TaxKernel.K.«gaReceipts».int o)
    let totR := pos (TaxKernel.K.«totalReceipts».int o)
    let initShort := TaxKernel.K.«initialShortUnder6Months».bool o false
    let shortMo := pos (TaxKernel.K.«shortPeriodMonths».int o)
    let finalLiq := TaxKernel.K.«finalLiquidated».bool o false
    let (gaNw, tax) := netWorthTaxCalc nw foreign appBp gaP totP gaR totR initShort shortMo finalLiq
    [charge .cit "Georgia corporate net worth tax" nw (fun _ => gaNw) (fun _ => tax)
      (level := .state)
      (statute := s!"O.C.G.A. §§ 48-13-72, 48-13-73 (2026): corporate net worth table ($0 <= $100,000 through $5,000 > $22,000,000); GA net worth={gaNw}")]

/-! ## 3. Local sales tax on exempt food / groceries (`gaGrocerySalesTax`, O.C.G.A. § 48-8-3(57)) -/

def groceryJurisdictionBp (j : String) : Int :=
  match j with
  | "FultonAtlanta" | "060A" | "060A TE" => 450      -- Q4 2026 TE 8.5% - 4% state
  | "FultonUnincorporated" | "Fulton" | "060" | "060 TE" => 300 -- Q4 2026 TE 7.0% - 4% state
  | "FultonCollegePark" | "801" | "801 TE"
  | "FultonEastPoint" | "802" | "802 TE"
  | "FultonHapeville" | "800" | "800 TE" => 400      -- Q4 2026 TE 8.0% - 4% state
  | "DeKalbNotAtlanta" | "044F" => 300               -- Q4 2026 Misc Chart: 044F Exempt Food 3%
  | "Cobb" | "033" => 200                            -- Q4 2026 General 6.0% - 4% state
  | "Gwinnett" | "067" => 200                        -- Q4 2026 General 6.0% - 4% state
  | "Chatham" | "025" | "025 TE" => 300              -- Q4 2026 TE 7.0% - 4% state
  | _ => 0

def grocerySalesCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaGrocerySalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := if TaxKernel.K.«groceries».has o then pos (TaxKernel.K.«groceries».int o) else pos (TaxKernel.K.«foodSales».int o)
    let jur := strField o TaxKernel.K.«jurisdiction».name ""
    let rateBp :=
      if TaxKernel.K.«localFoodRateBp».has o then pos (TaxKernel.K.«localFoodRateBp».int o)
      else if TaxKernel.K.«tsplostExemptRateBp».has o then pos (TaxKernel.K.«tsplostExemptRateBp».int o - 400)
      else if TaxKernel.K.«generalRateBp».has o then pos (TaxKernel.K.«generalRateBp».int o - 400 - pos (TaxKernel.K.«tsplostRateBp».int o))
      else groceryJurisdictionBp jur
    if amt ≤ 0 then [] else
    [charge .salesTax "Georgia local sales tax on exempt food (groceries)" amt id
      (fun x => divR .halfUp (x * rateBp) BP) (level := .local)
      (statute := s!"O.C.G.A. § 48-8-3(57) & GA DOR Q4 2026 Sales Tax Rate Charts: exempt from 4% state tax and TSPLOST; local food rate {rateBp} bp ({jur})")]

/-! ## 4 & 5. Elective PTET & owner adjustment (`gaPtet`, O.C.G.A. §§ 48-7-23, 48-7-23(b), HB 149) -/

def ptetRateBp2026 : Int := 499  -- O.C.G.A. §§ 48-7-20, 48-7-23 (HB 111 / HB 463: 4.99% flat rate for 2026)

def ptetEntityCalc (elected : Bool) (gaNet preNol postNol credits : Int)
    (passThroughCredits : Bool) : Int × Int × Int × Int :=
  if !elected then (0, 0, 0, 0)
  else
    let net := pos gaNet
    let preUsed := min net (pos preNol)
    let rem := pos (net - preUsed)
    let postCap := divR .halfUp (rem * 80) 100
    let postUsed := min (pos postNol) postCap
    let taxable := pos (rem - postUsed)
    let gross := divR .halfUp (taxable * ptetRateBp2026) BP
    let cr := if passThroughCredits then 0 else min gross (pos credits)
    (taxable, gross, cr, pos (gross - cr))

def ptetCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaPtet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hasEntity := TaxKernel.K.«gaNetIncome».has o || TaxKernel.K.«elected».has o
    let entityList :=
      if !hasEntity then [] else
      let elected := TaxKernel.K.«elected».bool o true
      let gaNet := pos (TaxKernel.K.«gaNetIncome».int o)
      let preNol := pos (TaxKernel.K.«pre2018Nol».int o)
      let postNol :=
        if TaxKernel.K.«post2017Nol».has o then pos (TaxKernel.K.«post2017Nol».int o)
        else pos (TaxKernel.K.«nolCarryforward».int o)
      let credits := pos (TaxKernel.K.«entityCredits».int o)
      let passThrough := TaxKernel.K.«passThroughCreditsIrrevocable».bool o false
      let (taxable, gross, cr, netDue) := ptetEntityCalc elected gaNet preNol postNol credits passThrough
      let estPaid := pos (TaxKernel.K.«estimatedPaid».int o)
      let calcPen := TaxKernel.K.«computeFailurePenalty».bool o false
      let uetPen := pos (TaxKernel.K.«uetPenalty».int o)
      let failPen :=
        if elected && calcPen && gaNet > 25000 && estPaid < netDue then
          divR .halfUp (netDue * 5) 100 + uetPen
        else uetPen
      [charge .cit "Georgia pass-through entity tax (PTET)" gaNet (fun _ => taxable) (fun _ => gross)
        (credit := cr) (level := .state)
        (statute := s!"O.C.G.A. §§ 48-7-23, 48-7-23(b) (HB 149, 2026): 4.99% entity-level PTET on taxable={taxable}, entity credit applied={cr}, passThroughCredits={passThrough}")] ++
      (if failPen > 0 then
        [charge .cit "Georgia PTET estimated / failure-to-pay penalty" netDue id (fun _ => failPen)
          (level := .state)
          (statute := "O.C.G.A. § 48-7-23(b) & Form 602-ES (2026): corporate-style estimated payments required if GA net income > $25,000; 5% failure-to-pay penalty")]
       else [])
    let hasOwner := TaxKernel.K.«ownerPteIncome».has o || TaxKernel.K.«ownerPteLoss».has o
    let ownerList :=
      if !hasOwner then [] else
      let inc := pos (TaxKernel.K.«ownerPteIncome».int o)
      let loss := pos (TaxKernel.K.«ownerPteLoss».int o)
      let addBackTax := divR .halfUp (loss * ptetRateBp2026) BP
      let exclCredit := divR .halfUp (inc * ptetRateBp2026) BP
      [charge .pit "Georgia PTET owner adjustment (PTEDED/PTEADD)" (loss - inc) id (fun _ => addBackTax)
        (credit := exclCredit) (refundable := true) (level := .state)
        (statute := s!"O.C.G.A. § 48-7-23 (HB 149, Form 500 Sch. 1, 2026): owner excludes PTE income ({inc}, PTEDED) or adds back PTE loss ({loss}, PTEADD) at 4.99%")]
    entityList ++ ownerList

/-! ## 6. Annual motor vehicle ad valorem tax (`gaVehicleAdValorem`, O.C.G.A. § 48-5-442 et seq.) -/

def vehicleAdValoremCalc (fmv : Int) (preMar2013 nonTitled : Bool) (millsM : Int)
    (late : Bool) : Int × Int × Int :=
  let eligible := preMar2013 || nonTitled
  let assessed := divR .halfUp (pos fmv * 40) 100
  let baseTax := if eligible then millTax assessed millsM else 0
  -- O.C.G.A. 48-5-451(a): "a penalty of 10 percent of the tax due or $5.00, whichever is greater"
  -- (amounts in whole dollars; 48-5-451(b) voluntary-cancellation relief not modelled)
  let pen := if eligible && late && baseTax > 0 then max (divR .halfUp (baseTax * 10) 100) 5 else 0
  (assessed, baseTax, pen)

def vehicleAdValoremCharges (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaVehicleAdValorem» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := if TaxKernel.K.«fmv».has o then pos (TaxKernel.K.«fmv».int o) else pos (TaxKernel.K.«vehicleFMV».int o)
    let pre2013 := TaxKernel.K.«purchasedBeforeMar2013».bool o false
    let nonTitled := TaxKernel.K.«nonTitledOrTrailer».bool o false
    let millsM := pos (TaxKernel.K.«districtMillsM».int o)
    let late := TaxKernel.K.«lateAfterBirthday».bool o false
    let (assessed, baseTax, pen) := vehicleAdValoremCalc fmv pre2013 nonTitled millsM late
    [charge .propertyRecurrent "Georgia annual motor vehicle ad valorem tax" fmv (fun _ => assessed)
      (fun _ => baseTax) (level := .local)
      (statute := s!"O.C.G.A. § 48-5-442 et seq. (2026): pre-Mar 2013 or non-titled/trailer vehicle at 40% FMV x {millsM}/1000 mills")] ++
    (if pen > 0 then
      [charge .propertyRecurrent "Georgia annual motor vehicle ad valorem late penalty" baseTax id
        (fun _ => pen) (level := .local)
        (statute := "O.C.G.A. § 48-5-442 et seq. (2026): 10% late penalty after owner's birthday")]
     else [])

def family : Family :=
  { name := "1205 Georgia property/homestead, corporate net worth, grocery local sales, PTET, and vehicle ad valorem taxes (2026, stated amounts)",
    covers := [.propertyRecurrent, .cit, .salesTax, .pit],
    run := fun _ g _ =>
      propertyTaxCharges g ++ netWorthCharges g ++ grocerySalesCharges g ++
      ptetCharges g ++ vehicleAdValoremCharges g }

def families : List Family := [family]

-- Hand-checked 2026 statutory figures
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propertyTaxBreakdown 400000 true "standard" 0 0 99648 0 0 126526 0 0 0 true 10000 20000 0
       == (158000, 1580, 158000, 3160, 160000, 0)
#guard propertyTaxBreakdown 400000 true "age65" 8000 0 99648 0 0 126526 0 0 0 true 10000 20000 0
       == (156000, 1560, 158000, 3160, 160000, 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propertyTaxBreakdown 400000 true "disabledVeteran" 0 0 99648 0 0 126526 0 0 0 true 10000 20000 0
       == (33474, 335, 33474, 669, 33474, 0)
#guard netWorthScale 100000 == 0
#guard netWorthScale 900000 == 500
#guard netWorthScale 25000000 == 5000
#guard netWorthTaxCalc 900000 false 0 0 0 0 0 false 3 false == (900000, 125)
#guard netWorthTaxCalc 900000 false 0 0 0 0 0 true 0 false == (900000, 250)
#guard groceryJurisdictionBp "FultonAtlanta" == 450
#guard groceryJurisdictionBp "044F" == 300
#guard groceryJurisdictionBp "Cobb" == 200
#guard ptetEntityCalc true 500000 0 100000 5000 false == (400000, 19960, 5000, 14960)
#guard ptetEntityCalc true 500000 0 100000 5000 true == (400000, 19960, 0, 19960)
#guard vehicleAdValoremCalc 20000 true false 30000 false == (8000, 240, 0)
#guard vehicleAdValoremCalc 20000 true false 30000 true == (8000, 240, 24)
#guard vehicleAdValoremCalc 20000 false false 30000 false == (8000, 0, 0)
/- provenance: statute (O.C.G.A. 48-5-451(a) "10 percent of the tax due or $5.00, whichever is greater":
   fmv 2,345 -> assessed 40% = 938; 938 x 31.25 mills = 29.3125 -> 29; 10% = 2.9 -> 3 < 5 -> penalty 5) -/
#guard vehicleAdValoremCalc 2345 true false 31250 true == (938, 29, 5)
/- provenance: statute (O.C.G.A. 48-5-451(a): fmv 23,457 -> assessed 9,383 (9,382.8); x 31.25 mills = 293.21875 -> 293; 10% = 29.3 -> 29 > 5) -/
#guard vehicleAdValoremCalc 23457 true false 31250 true == (9383, 293, 29)

end UsGlobal.GeorgiaTaxes

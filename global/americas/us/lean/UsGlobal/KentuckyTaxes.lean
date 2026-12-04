import UsGlobal.Pit

/-!
# Kentucky: EV power excise, sports/fixed-odds wagering excise, fiduciary income tax,
employer payroll withholding, pass-through entity nonresident withholding, and elective PTET
(uso7, tax year 2026)

Official text read:
- KRS 138.477 (apps.legislature.ky.gov/law/statutes/statute.aspx?id=56184) & KY DOR Electric Vehicle
  Power Excise Tax notice (revenue.ky.gov, HB 757 eff. Aug 1, 2026): base excise tax $0.032/kWh for 2026
  (3 cents base adjusted annually; $0.032/kWh from Jan 1, 2025 through 2026); additional $0.032/kWh surtax
  when charging station is located on state property; stations with charging capacity < 20 kW exempt.
- KRS 138.552 & KRS 230.805 (apps.legislature.ky.gov) & KY DOR Sports Wagering / Fixed-Odds Wagering Excise
  Tax notices (revenue.ky.gov, fixed-odds eff. Jul 15, 2026): excise tax on adjusted gross revenue (AGR) of
  9.75% at a licensed track facility and 14.25% on online/mobile wagers (same 9.75% / 14.25% rates for
  fixed-odds horse racing wagering AGR effective July 15, 2026).
- KRS 141.030 & KRS 141.020(2)(d) (apps.legislature.ky.gov): fiduciary income tax (Form 741) on estates and
  trusts at the individual income tax rate of 3.5% for taxable years beginning on or after Jan 1, 2026.
- KRS 141.310, KRS 141.020(2)(d), KRS 141.081 (apps.legislature.ky.gov & KY DOR 2026 Withholding Tax Formula):
  employer payroll withholding on Kentucky wages at 3.5% above the 2026 standard deduction ($3,360 annualized).
- KRS 141.206(4), KRS 141.020(2)(d), KRS 141.040(2) (apps.legislature.ky.gov): pass-through entity
  nonresident withholding on distributive shares at 3.5% for nonresident individual owners and 5.0% for
  corporate partners/members doing business in Kentucky only through the pass-through entity.
- KRS 141.209 & KRS 141.020(2)(d) (apps.legislature.ky.gov & KY DOR Pass-Through Entity Tax guidance):
  elective pass-through entity tax (Form 740-PTET) at 3.5% (2026 individual rate) on Kentucky taxable net
  income; no business tax credits allowed against PTET; 100% refundable owner credit on Form 740 (KRS 141.209(3),
  modelled in StateEngine26 via `kyPtetCredit`/`kyPtetTaxPaid`).

Optional and absent by default: a line without the keys below gets no charge. Tax year 2026 only.

| Key | Provision |
|---|---|
| `kyEvPower` {`evChargingKwh`, `chargingCapacityKw`, `onStateProperty`} | KRS 138.477 (HB 757) |
| `kySportsWagering` {`trackAgr`, `onlineAgr`, `trackFixedOddsAgr`, `onlineFixedOddsAgr`} | KRS 138.552, KRS 230.805 |
| `kyFiduciary` {`taxableIncome`} | KRS 141.030, KRS 141.020(2)(d) |
| `kyEmployerWithholding` {`wages`, `periodWages`, `payPeriods`} | KRS 141.310, KRS 141.020(2)(d), KRS 141.081 |
| `kyPteWithholding` {`nonresidentIndivShare`, `nonresidentCorpShare`} | KRS 141.206(4), KRS 141.020(2)(d), KRS 141.040(2) |
| `kyPtet` {`kyNetIncome`} | KRS 141.209, KRS 141.020(2)(d) |
| `kyAgLand` {`agriculturalLand`, `horticulturalLand`, `acres`, `aquaculture`, `agProgramAgreement`, `agUseValue`, `useValuePerAcre`, `fairCashValue`, `dwellingValue`, `localRateBp`} | KRS 132.450, KRS 132.010(9)-(10), KRS 132.020(2) |
| `kyUnminedMinerals` {`unminedCoalValue`, `mineralValue`, `ownedBySurfaceOwner`, `surfaceOwnerExtractsOrLeases`, `surfaceUsedForAg`, `localRateBp`} | KRS 132.820, KRS 132.200, KRS 132.020(5) |
| `kyTangiblePersonalProperty` {`businessPersonalProperty`, `generalValue`, `historicMotorVehicleValue`, `manufacturingMachineryValue`, `broadcastEquipmentValue`, `pollutionControlValue`, `intrastateRailroadValue`, `inventoryValue`, `outOfStateWarehouse`, `nonCommercialAircraftValue`, `nonCommercialWatercraftValue`, `tobaccoValue`, `unmanufacturedAgValue`, `kedfaLeaseholdValue`, `railroad4RValue`, `localRateBp`} | KRS 132.020(1)(b)-(g), KRS 132.200, KRS 132.099 |
| `kyCorpTax` {`federalTaxableIncome`, `combinedFederalTaxableIncome`, `consolidatedFederalTaxableIncome`, `filingMethod`, `combinedReporting`, `consolidatedElection`, `commonOwnershipPct`, `intercompanyElimination`, `intercompanyReceiptsElimination`, `postConformityFederalDeductions`, `postConformityFederalInclusions`, `extenderDeduction`, `sec174aAddBack`, `sec174Amortization`, `sec163jDecouplingAddBack`, `stateIncomeTaxAddBack`, `federalSec179Claimed`, `propertyPlacedInServicePriorTo2020`, `federalBonusDepreciation`, `kyRegularDepreciationAdjustment`, `nonapportionableIncome`, `kyAllocatedNonapportionableIncome`, `kyReceipts`, `kyTangibleSales`, `kyMarketServiceSales`, `kyMarketIntangibleSales`, `everywhereReceipts`, `isProvider`, `kyProperty`, `everywhereProperty`, `kyPayroll`, `everywherePayroll`, `pre2018NolCarryforward`, `nolCarryforward`, `nolCarrybackClaimed`, `sharedPriorNolFromMember`, `kyOwnCredits`, `otherMemberCredits`} | KRS 141.010(21), KRS 141.0101(16), KRS 141.011, KRS 141.039, KRS 141.040(1), KRS 141.120(8)-(11), KRS 141.121(1)(e),(3), KRS 141.201, KRS 141.202 |
| `kyLocalOccupational` {`jurisdictionType`, `wages`, `netProfits`, `wageRateBp`, `netProfitsRateBp`, `isPrecinctWorker`, `isQualifiedInvestmentFund`} | KRS 67.750-795, KRS 68.180, KRS 68.197, KRS 92.281 |
| `kyLocalRealProperty` {`assessedValue`, `homesteadQualifies`, `includeState`, `countyRateBp`, `cityRateBp`, `schoolRateBp`, `specialDistrictRateBp`, `schoolCompensatingRateBp`, `voterApprovedOverride`} | KRS 132.020(1)(a),(2), KRS 132.810, KRS 160.470 |
| `kyLocalTransientRoom` {`lodgingRent`, `generalRateBp`, `specialConventionRateBp`, `firstClassCityAddlRateBp`, `isUrbanCounty`, `isFirstClassCityCounty`, `stayDays`, `thirtyDaysOrMore`} | KRS 91A.350, KRS 91A.390(1)(b)-(d),(4),(5) |
| `kyLocalInsurancePremium` {`isLifePolicy`, `firstYearPremiums`, `collectedPremiums`, `returnedPremiums`, `cityRateBp`, `countyRateBp`, `countyPost1990`, `isStateEmployeeGroupHealth`, `isWorkersComp`, `isIndividualHealth`, `isKyAccess`, `isHdhp`, `isMultistateSurplusLines`, `isLocalGovSelfInsurance`, `isMuniBondNonprofit`, `isPublicServiceCompany`} | KRS 91A.080(1)-(4),(10)-(13) |
| `kySalesExemptions` {`grossSales`, `taxableSales`, `farmInputsAndMachinery`, `currencyAndBullion`, `jewelrySales`, `residentialUtilities`, `otherExemptSales`, `useTaxPurchases`} | KRS 139.200, KRS 139.310, KRS 139.470, KRS 139.480(4)-(15),(36) |

Property tax official texts read (uso46, tax year 2026):
- KRS 132.450 (apps.legislature.ky.gov/law/statutes/statute.aspx?id=28275) & KRS 132.010(9)-(10) (id=56334):
  agricultural land (>= 10 contiguous acres for livestock/crops/timber, >= 5 acres for aquaculture, or federal/state
  ag program agreement) and horticultural land (>= 5 contiguous acres) assessed at agricultural/horticultural use value
  upon owner election; residential dwelling and land used in connection with dwelling excluded and assessed at fair cash value.
- KRS 132.020 (id=53523) & KY DOR 2026 Interest & Tax Rate Table (revenue.ky.gov/Property/Documents/2026%20Interest%20Tax%20Rate%20Table.pdf):
  2026 state real property rate = 10.30 cents per $100 (0.103%), applied also to unmined coal under KRS 132.020(5);
  classified state tangible personal property rates: $0.45/$100 general (1)(g), $0.25/$100 historic motor vehicles (1)(b),
  $0.15/$100 manufacturing machinery / broadcast equipment / pollution control (1)(c), $0.10/$100 intrastate railroads (1)(d),
  $0.05/$100 business inventory (1)(e), $0.015/$100 non-commercial aircraft/watercraft/tobacco/unmanufactured ag/KEDFA leasehold (1)(f);
  2026 state 4-R railroad rate = 23.01 cents per $100 (KY DOR 2026 4-R Rate Notice, Aug 18, 2026).
- KRS 132.820 (id=28325) & KRS 132.200 (id=53524): unmined coal and mineral reserves assessed separately by DOR at fair
  market value in place for state and local taxation, unless owned in entirety by a non-extracting/non-leasing surface owner
  using the surface primarily for agriculture (KRS 132.820(1)(a)-(c)).
- KRS 132.099 (id=40056): warehouse personal property held for out-of-state shipment within 6 months exempt from local ad valorem tax.

Corporate income, local, and sales tax official texts read (uso86, tax year 2026):
- KRS 141.120(8)-(11) (id=47368), KRS 141.121(1)(e),(3) (id=49914), KRS 141.040(1): single-sales-factor apportionment
  with market-based sourcing for services and intangibles; nonapportionable income allocated directly; communications,
  cable, and internet providers retain 3-factor double-weighted sales apportionment (KRS 141.121(3)); flat 5% rate.
- KRS 141.201 (id=49915) & KRS 141.202 (id=49916): mandatory unitary combined reporting (>50% common ownership,
  intercompany eliminations, no credit sharing across members, 50% cap on shared prior-year KNOL per KRS 141.202(8)(c)3-4)
  or elective 48-month same-as-federal consolidated return (IRC sec. 1504(a) >=80% affiliated group).
- KRS 141.010(21) (id=57913, amended 2026 Ky. Acts ch. 161, sec. 6, eff. July 15, 2026): for tax years beginning on or
  after Jan 1, 2026, IRC in effect on Dec 31, 2025, exclusive of subsequent amendments other than extenders of provisions
  in effect on Dec 31, 2024; KRS 141.039(1)(j),(m) (id=57915) decouples IRC sec. 174A and sec. 163(j) to Dec 31, 2024.
- KRS 141.0101(16)(a)-(c) (id=57945, amended 2026 Ky. Acts ch. 161, sec. 55, eff. July 15, 2026) & KRS 141.039(2)(a):
  IRC sec. 168 in effect Dec 31, 2001 (no federal bonus depreciation); IRC sec. 179 in effect Dec 31, 2003 ($100,000 cap)
  for property placed in service on or after Jan 1, 2020, with investment phase-out inapplicable.
- KRS 141.011 (id=47430): no NOL carryback for losses in tax years beginning on or after Jan 1, 2005; post-2017 KNOL
  carryforward subject to 80% taxable income limitation (IRC sec. 172(a)).
- KRS 67.750-795, KRS 68.180 (1.25% cap for counties >=300k), KRS 68.197 (1.00% cap for counties >=30k), KRS 92.281
  (cities): local occupational license taxes on wages and net profits; precinct workers and qualified investment funds exempt.
- KRS 132.020(1)(a),(2), KRS 132.810 (KY DOR Homestead Exemption page: $52,500 for 2026-2027 assessment years), KRS 160.470
  (school district 4% revenue increase limit above compensating rate without voter override).
- KRS 91A.350, KRS 91A.390(1)(b)-(d),(4),(5): local transient room tax up to 3% (4% urban-county) general, +1% special
  convention, +1.5% in county with city of the first class; stays of 30 continuous days or more exempt.
- KRS 91A.080(1)-(4),(10)-(13): local insurance premium tax (life = first-year premiums; non-life = collected less returned);
  city tax credited against post-1990 county tax; statutory exemptions for workers' comp, individual health, etc.
- KRS 139.200, KRS 139.310, KRS 139.470, KRS 139.480(4)-(15),(36) (amended 2026 Ky. Acts ch. 161, sec. 48): 6% state sales
  and use tax; exemptions for farm inputs/machinery, residential utilities, and currency/bullion (excluding jewelry).
-/
namespace UsGlobal.KentuckyTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def strField (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => d

def yearOk (g : CanonGlobal) : Bool := g.year == 2026

/-- The object under `k`: household first, then the line's top level, then the company record. -/
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-! ## Electric vehicle power excise tax (`kyEvPower`, KRS 138.477) -/

def evPowerTax (kwh : Int) (capKw : Option Int) (onState : Bool) : Int :=
  let exempt := match capKw with | some c => c < 20 | none => false
  if exempt || kwh ≤ 0 then 0
  else
    let rate := if onState then 64 else 32  -- $0.032/kWh base + $0.032/kWh surtax on state property (thousandths)
    divR .halfUp (pos kwh * rate) 1000

def evPowerCharges (g : CanonGlobal) : List Charge :=
  match input g "kyEvPower" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let kwh := if has o "evChargingKwh" then pos (intField o "evChargingKwh") else pos (intField o "kwh")
    let capKw := if has o "chargingCapacityKw" then some (intField o "chargingCapacityKw") else none
    let onState := boolField o "onStateProperty" false
    let t := evPowerTax kwh capKw onState
    if t ≤ 0 then [] else
    [charge .excise "Kentucky electric vehicle power excise tax" kwh id (fun _ => t) (level := .state)
      (statute := s!"KRS 138.477 (HB 757, 2026): $0.032/kWh base excise" ++
        (if onState then " plus $0.032/kWh state-property surtax" else "") ++
        s!"; exempt if capacity < 20 kW; {kwh} kWh")]

/-! ## Sports wagering and fixed-odds horse racing wagering excise (`kySportsWagering`, KRS 138.552, KRS 230.805) -/

def wageringCharges (g : CanonGlobal) : List Charge :=
  match input g "kySportsWagering" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let track := pos (intField o "trackAgr")
    let online := pos (intField o "onlineAgr")
    let trackFo := pos (intField o "trackFixedOddsAgr")
    let onlineFo := pos (intField o "onlineFixedOddsAgr")
    (if track > 0 then
      [charge .excise "Kentucky sports wagering excise tax (track)" track id
        (fun x => divR .halfUp (x * 975) BP) (level := .state)
        (statute := "KRS 138.552, KRS 230.805 (2026): 9.75% of adjusted gross revenue at licensed track")]
     else []) ++
    (if online > 0 then
      [charge .excise "Kentucky sports wagering excise tax (online)" online id
        (fun x => divR .halfUp (x * 1425) BP) (level := .state)
        (statute := "KRS 138.552, KRS 230.805 (2026): 14.25% of online/mobile adjusted gross revenue")]
     else []) ++
    (if trackFo > 0 then
      [charge .excise "Kentucky fixed-odds horse racing wagering excise tax (track)" trackFo id
        (fun x => divR .halfUp (x * 975) BP) (level := .state)
        (statute := "KRS 138.552 (2026, eff. Jul 15, 2026): 9.75% of fixed-odds adjusted gross revenue at licensed track")]
     else []) ++
    (if onlineFo > 0 then
      [charge .excise "Kentucky fixed-odds horse racing wagering excise tax (online)" onlineFo id
        (fun x => divR .halfUp (x * 1425) BP) (level := .state)
        (statute := "KRS 138.552 (2026, eff. Jul 15, 2026): 14.25% of online fixed-odds adjusted gross revenue")]
     else [])

/-! ## Fiduciary income tax (`kyFiduciary`, KRS 141.030, KRS 141.020(2)(d)) -/

def fiduciaryCharges (g : CanonGlobal) : List Charge :=
  match input g "kyFiduciary" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ti := pos (intField o "taxableIncome")
    if ti ≤ 0 then [] else
    [charge .pit "Kentucky fiduciary income tax" ti id
      (fun x => divR .halfUp (x * 350) BP) (level := .state)
      (statute := "KRS 141.030, KRS 141.020(2)(d) (2026 Form 741): 3.5% flat rate on estate or trust taxable income")]

/-! ## Employer payroll withholding (`kyEmployerWithholding`, KRS 141.310, KRS 141.020(2)(d), KRS 141.081) -/

def employerWithholdingTax (wages : Int) : Int :=
  divR .halfUp (pos (wages - 3360) * 350) BP

def employerWithholdingCharges (g : CanonGlobal) : List Charge :=
  match input g "kyEmployerWithholding" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let periods := max 1 (intField o "payPeriods")
    let annualWages :=
      if has o "periodWages" && periods > 1 then pos (intField o "periodWages") * periods
      else pos (intField o "wages")
    if annualWages ≤ 0 then [] else
    let annTax := employerWithholdingTax annualWages
    let t := if has o "periodWages" && periods > 1 then divR .halfUp annTax periods else annTax
    [charge .pit "Kentucky employer payroll withholding" annualWages (fun x => pos (x - 3360)) (fun _ => t) (level := .state)
      (statute := "KRS 141.310, KRS 141.020(2)(d), KRS 141.081 (2026): 3.5% on wages less $3,360 standard deduction")]

/-! ## Pass-through entity nonresident withholding (`kyPteWithholding`, KRS 141.206(4)) -/

def pteWithholdingCharges (g : CanonGlobal) : List Charge :=
  match input g "kyPteWithholding" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let indiv := pos (intField o "nonresidentIndivShare")
    let corp := pos (intField o "nonresidentCorpShare")
    (if indiv > 0 then
      [charge .pit "Kentucky pass-through entity nonresident withholding (individual)" indiv id
        (fun x => divR .halfUp (x * 350) BP) (level := .state)
        (statute := "KRS 141.206(4), KRS 141.020(2)(d) (2026): 3.5% on nonresident individual owner distributive share")]
     else []) ++
    (if corp > 0 then
      [charge .cit "Kentucky pass-through entity nonresident withholding (corporate)" corp id
        (fun x => divR .halfUp (x * 500) BP) (level := .state)
        (statute := "KRS 141.206(4), KRS 141.040(2) (2026): 5.0% on corporate partner/member distributive share")]
     else [])

/-! ## Elective pass-through entity tax (`kyPtet`, KRS 141.209, KRS 141.020(2)(d)) -/

def ptetCharges (g : CanonGlobal) : List Charge :=
  match input g "kyPtet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (intField o "kyNetIncome")
    if inc ≤ 0 then [] else
    [charge .cit "Kentucky elective pass-through entity tax (PTET)" inc id
      (fun x => divR .halfUp (x * 350) BP) (level := .state)
      (statute := "KRS 141.209, KRS 141.020(2)(d) (2026 Form 740-PTET): 3.5% on Kentucky taxable net income; no business credits; 100% refundable owner credit under KRS 141.209(3)")]

/-! ## Agricultural and horticultural real property (`kyAgLand`, KRS 132.450, KRS 132.010(9)-(10), KRS 132.020(2)) -/

/-- 2026 Kentucky state real property tax rate: 10.30 cents per $100 = 103 / 100,000
(KRS 132.020(2); KY DOR 2026 Interest & Tax Rate Table). -/
def stateRealTax2026 (assessed : Int) : Int :=
  divR .halfUp (pos assessed * 103) 100000

def agLandQualifies (ag hort : Bool) (acres : Int) (aquaculture agProg : Bool) : Bool :=
  (ag && (acres ≥ 10 || (aquaculture && acres ≥ 5) || agProg)) || (hort && acres ≥ 5)

def agLandAssessed (qualifies : Bool) (useVal fairCash dwelling : Int) : Int :=
  (if qualifies then pos useVal else pos fairCash) + pos dwelling

def agLandCharges (g : CanonGlobal) : List Charge :=
  match input g "kyAgLand" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ag := boolField o "agriculturalLand" true
    let hort := boolField o "horticulturalLand" false
    let acres := pos (intField o "acres")
    let aqua := boolField o "aquaculture" false
    let agProg := boolField o "agProgramAgreement" false
    let useVal :=
      if has o "agUseValue" then pos (intField o "agUseValue")
      else pos (intField o "useValuePerAcre") * acres
    let fairCash := pos (intField o "fairCashValue")
    let dwelling := pos (intField o "dwellingValue")
    let locBp := pos (intField o "localRateBp")
    let qual := agLandQualifies ag hort acres aqua agProg
    let assessed := agLandAssessed qual useVal fairCash dwelling
    if assessed ≤ 0 then [] else
    let stTax := stateRealTax2026 assessed
    let locTax := if locBp > 0 then divR .halfUp (assessed * locBp) BP else 0
    [charge .propertyRecurrent "Kentucky state real property tax (agricultural/horticultural)" assessed id
      (fun _ => stTax) (level := .state)
      (statute := s!"KRS 132.450, KRS 132.010(9)-(10), KRS 132.020(2) (2026 DOR rate 10.30c/$100): qualifies={qual}, acres={acres}, assessed={assessed}, dwelling={dwelling}")] ++
    (if locBp > 0 then
      [charge .propertyRecurrent "Kentucky local real property tax (agricultural/horticultural)" assessed id
        (fun _ => locTax) (level := .local)
        (statute := s!"KRS 132.450 (2026): local real property tax at {locBp} bp on assessed value {assessed}")]
     else [])

/-! ## Unmined coal and mineral reserves (`kyUnminedMinerals`, KRS 132.820, KRS 132.200, KRS 132.020(5)) -/

def unminedMineralsExempt (ownedBySurface extractsOrLeases surfaceAg : Bool) : Bool :=
  ownedBySurface && !extractsOrLeases && surfaceAg

def unminedMineralsCharges (g : CanonGlobal) : List Charge :=
  match input g "kyUnminedMinerals" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (intField o "unminedCoalValue") + pos (intField o "mineralValue")
    let exempt := unminedMineralsExempt
      (boolField o "ownedBySurfaceOwner" false)
      (boolField o "surfaceOwnerExtractsOrLeases" false)
      (boolField o "surfaceUsedForAg" false)
    let locBp := pos (intField o "localRateBp")
    if val ≤ 0 then [] else
    let assessed := if exempt then 0 else val
    let stTax := stateRealTax2026 assessed
    let locTax := if locBp > 0 then divR .halfUp (assessed * locBp) BP else 0
    [charge .propertyRecurrent "Kentucky state unmined coal and mineral property tax" val (fun _ => assessed)
      (fun _ => stTax) (level := .state)
      (statute := s!"KRS 132.820(1), KRS 132.200, KRS 132.020(5) (2026 DOR real property rate 10.30c/$100): value={val}, separateAssessmentExempt={exempt}, assessed={assessed}")] ++
    (if locBp > 0 && assessed > 0 then
      [charge .propertyRecurrent "Kentucky local unmined coal and mineral property tax" assessed id
        (fun _ => locTax) (level := .local)
        (statute := s!"KRS 132.820(4), KRS 132.200 (2026): local property tax at {locBp} bp on unmined coal/mineral assessed value {assessed}")]
     else [])

/-! ## Classified state tangible personal property (`kyTangiblePersonalProperty`, KRS 132.020(1)(b)-(g), KRS 132.200, KRS 132.099) -/

def tangiblePersonalPropertyCharges (g : CanonGlobal) : List Charge :=
  match input g "kyTangiblePersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (intField o "businessPersonalProperty") + pos (intField o "generalValue")
    let hist := pos (intField o "historicMotorVehicleValue")
    let mfg := pos (intField o "manufacturingMachineryValue") + pos (intField o "broadcastEquipmentValue") +
      pos (intField o "pollutionControlValue")
    let intraRr := pos (intField o "intrastateRailroadValue")
    let inv := pos (intField o "inventoryValue")
    let outWh := boolField o "outOfStateWarehouse" false
    let low := pos (intField o "nonCommercialAircraftValue") + pos (intField o "nonCommercialWatercraftValue") +
      pos (intField o "tobaccoValue") + pos (intField o "unmanufacturedAgValue") + pos (intField o "kedfaLeaseholdValue")
    let rr4r := pos (intField o "railroad4RValue")
    let locBp := pos (intField o "localRateBp")
    let locBase := gen + (if outWh then 0 else inv)
    (if gen > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (general)" gen id
        (fun x => divR .halfUp (x * 45) BP) (level := .state)
        (statute := "KRS 132.020(1)(g) (2026 DOR rate 45.00c/$100): $0.45 per $100 on general business tangible personal property")]
     else []) ++
    (if hist > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (historic motor vehicles)" hist id
        (fun x => divR .halfUp (x * 25) BP) (level := .state)
        (statute := "KRS 132.020(1)(b), KRS 132.200(8) (2026): $0.25 per $100 state-only tax on historic motor vehicles")]
     else []) ++
    (if mfg > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (manufacturing/broadcast/pollution control)" mfg id
        (fun x => divR .halfUp (x * 15) BP) (level := .state)
        (statute := "KRS 132.020(1)(c), KRS 132.200(2),(3),(6) (2026): $0.15 per $100 state-only tax on manufacturing machinery, broadcast equipment, and certified pollution control facilities")]
     else []) ++
    (if intraRr > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (intrastate railroad)" intraRr id
        (fun x => divR .halfUp (x * 10) BP) (level := .state)
        (statute := "KRS 132.020(1)(d) (2026): $0.10 per $100 on intrastate railroad operating property")]
     else []) ++
    (if inv > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (business inventory)" inv id
        (fun x => divR .halfUp (x * 5) BP) (level := .state)
        (statute := "KRS 132.020(1)(e) (2026): $0.05 per $100 on goods held for sale and business inventory")]
     else []) ++
    (if low > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (reduced-rate class)" low id
        (fun x => divR .halfUp (x * 15) 100000) (level := .state)
        (statute := "KRS 132.020(1)(f) (2026): $0.015 per $100 on non-commercial aircraft/watercraft, tobacco, unmanufactured agricultural products, and KEDFA leaseholds")]
     else []) ++
    (if rr4r > 0 then
      [charge .propertyRecurrent "Kentucky state tangible personal property tax (4-R railroad)" rr4r id
        (fun x => divR .halfUp (x * 2301) 1000000) (level := .state)
        (statute := "KRS 132.020, 49 U.S.C. 11501, KY DOR 2026 4-R Rate Notice (Aug 18, 2026): 23.01c per $100 state 4-R rate")]
     else []) ++
    (if locBp > 0 && locBase > 0 then
      [charge .propertyRecurrent "Kentucky local tangible personal property tax" locBase id
        (fun x => divR .halfUp (x * locBp) BP) (level := .local)
        (statute := s!"KRS 132.200, KRS 132.099 (2026): local tax at {locBp} bp on locally taxable tangible personal property (outOfStateWarehouse={outWh})")]
     else [])

/-! ## Corporate income tax rules (`kyCorpTax`, KRS 141.010(21), 141.0101(16), 141.011, 141.039, 141.040(1), 141.120, 141.121, 141.201, 141.202) -/

def corpTaxableAndDue
    (rawIncome intercoElim sec179Claimed : Int) (prior2020 : Bool) (bonusDepr kyRegDepr
     postConfAdd postConfSub sec174aAdd sec174Sub sec163jAdd stateTaxAdd
     nonapp kyAlloc kyRec everyRec : Int)
    (hasReceipts isProvider combinedValid : Bool)
    (kyProp everyProp kyPay everyPay : Int)
    (pre2018Nol post2017Nol sharedNol ownCredits : Int) : Int × Int :=
  let sec179Cap := if prior2020 then 25000 else 100000  -- KRS 141.0101(16)(b)-(c); no phase-out for >=2020 property (2026 Ky. Acts ch. 161, sec. 55)
  let sec179AddBack := pos (pos sec179Claimed - sec179Cap)
  let adjIncome := rawIncome - pos intercoElim + sec179AddBack + pos bonusDepr - pos kyRegDepr +
    pos postConfAdd - pos postConfSub + pos sec174aAdd - pos sec174Sub + pos sec163jAdd + pos stateTaxAdd
  let apportionable := pos (adjIncome - nonapp)
  let apportioned :=
    if isProvider then
      -- KRS 141.121(3), KRS 141.901: 3-factor double-weighted sales for communications/cable/internet providers
      let wProp := if everyProp > 0 then 1 else 0
      let wPay := if everyPay > 0 then 1 else 0
      let wSales := if everyRec > 0 then 2 else 0
      let wTot := wProp + wPay + wSales
      if wTot == 0 then apportionable
      else
        let rProp := if everyProp > 0 then divR .halfUp (pos kyProp * 1000000) everyProp else 0
        let rPay := if everyPay > 0 then divR .halfUp (pos kyPay * 1000000) everyPay else 0
        let rSales := if everyRec > 0 then divR .halfUp (pos kyRec * 1000000) everyRec else 0
        let fac := divR .halfUp (rProp + rPay + 2 * rSales) wTot
        divR .halfUp (apportionable * fac) 1000000
    else if hasReceipts then
      -- KRS 141.120(9): single-sales-factor apportionment
      if everyRec > 0 then divR .halfUp (apportionable * pos kyRec) everyRec else 0
    else apportionable
  let kyPreNol := pos (apportioned + pos kyAlloc)
  -- KRS 141.011, KRS 141.202(8)(c), IRC sec. 172(a): no carryback; 80% post-2017 cap; 50% cap on shared unitary prior-year KNOL
  let pre2018Used := min (pos pre2018Nol) kyPreNol
  let remAfterPre := pos (kyPreNol - pre2018Used)
  let cap80 := divR .halfUp (remAfterPre * 80) 100
  let ownPostUsed := min (pos post2017Nol) cap80
  let sharedCap50 := divR .halfUp (kyPreNol * 50) 100
  let sharedAvail := if combinedValid then pos sharedNol else 0
  let sharedUsed := min sharedAvail (min sharedCap50 (pos (cap80 - ownPostUsed)))
  let kyTaxable := pos (kyPreNol - pre2018Used - ownPostUsed - sharedUsed)
  let grossTax := divR .halfUp (kyTaxable * 500) BP  -- KRS 141.040(1): flat 5% corporate income tax rate
  let netTax := pos (grossTax - min grossTax (pos ownCredits))
  (kyTaxable, netTax)

def corpIncomeCharges (g : CanonGlobal) : List Charge :=
  match input g "kyCorpTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let methodStr := strField o "filingMethod" ""
    let isConsol := methodStr == "consolidated" || boolField o "consolidatedElection" false
    let isComb := !isConsol && (methodStr == "combined" || boolField o "combinedReporting" false)
    let ownPct := if has o "commonOwnershipPct" then intField o "commonOwnershipPct" else 100
    let combValid := isComb && ownPct > 50       -- KRS 141.202(2)(a): >50% voting stock
    let consolValid := isConsol && ownPct ≥ 80   -- KRS 141.201(2)(a): IRC sec. 1504(a) >=80%
    let rawIncome :=
      if has o "combinedFederalTaxableIncome" then intField o "combinedFederalTaxableIncome"
      else if has o "consolidatedFederalTaxableIncome" then intField o "consolidatedFederalTaxableIncome"
      else intField o "federalTaxableIncome"
    let intercoElim := if combValid || consolValid then pos (intField o "intercompanyElimination") else 0
    let intercoRecElim := if combValid || consolValid then pos (intField o "intercompanyReceiptsElimination") else 0
    let hasRec := has o "kyReceipts" || has o "everywhereReceipts" || has o "kyTangibleSales" ||
      has o "kyMarketServiceSales" || has o "kyMarketIntangibleSales"
    let kyRec :=
      if has o "kyReceipts" then pos (intField o "kyReceipts")
      else pos (intField o "kyTangibleSales") + pos (intField o "kyMarketServiceSales") +
        pos (intField o "kyMarketIntangibleSales")
    let everyRec := pos (pos (intField o "everywhereReceipts") - intercoRecElim)
    let (kyTaxable, netTax) := corpTaxableAndDue
      rawIncome intercoElim (intField o "federalSec179Claimed")
      (boolField o "propertyPlacedInServicePriorTo2020" false)
      (intField o "federalBonusDepreciation") (intField o "kyRegularDepreciationAdjustment")
      (intField o "postConformityFederalDeductions") (intField o "postConformityFederalInclusions")
      (intField o "sec174aAddBack") (intField o "sec174Amortization")
      (intField o "sec163jDecouplingAddBack") (intField o "stateIncomeTaxAddBack")
      (intField o "nonapportionableIncome") (intField o "kyAllocatedNonapportionableIncome")
      kyRec everyRec hasRec (boolField o "isProvider" false) combValid
      (intField o "kyProperty") (intField o "everywhereProperty")
      (intField o "kyPayroll") (intField o "everywherePayroll")
      (intField o "pre2018NolCarryforward") (intField o "nolCarryforward")
      (intField o "sharedPriorNolFromMember") (intField o "kyOwnCredits")
    if netTax ≤ 0 then [] else
    [charge .cit "Kentucky corporate income tax" kyTaxable id (fun _ => netTax) (level := .state)
      (statute := "KRS 141.040(1), 141.010(21), 141.0101(16), 141.011, 141.039, 141.120(8)-(11), 141.121(3), 141.201, 141.202 (2026): 5% flat CIT with single-sales-factor/market sourcing (3-factor for providers), Dec 31, 2025 IRC conformity, sec. 168(k)/179 decoupling ($100k no phase-out), unitary combined/consolidated rules, and KNOL caps")]

/-! ## Local occupational license tax (`kyLocalOccupational`, KRS 67.750-795, 68.180, 68.197, 92.281) -/

def localOccupationalCapBp (jType : String) : Option Int :=
  if jType == "county300k" then some 125       -- KRS 68.180: 1.25% cap for counties with pop >= 300,000
  else if jType == "county30k" then some 100   -- KRS 68.197: 1.00% cap for counties with pop >= 30,000
  else none                                    -- KRS 92.281: city occupational license tax (no fixed statutory cap)

def capRateBp (rateBp : Int) (cap : Option Int) : Int :=
  match cap with
  | some c => min (pos rateBp) c
  | none => pos rateBp

def localOccupationalCharges (g : CanonGlobal) : List Charge :=
  match input g "kyLocalOccupational" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "isPrecinctWorker" false || boolField o "isQualifiedInvestmentFund" false then [] else
    let jType := strField o "jurisdictionType" "city"
    let cap := localOccupationalCapBp jType
    let wages := pos (intField o "wages")
    let np := pos (intField o "netProfits")
    let wBp := capRateBp (intField o "wageRateBp") cap
    let npBp := capRateBp (intField o "netProfitsRateBp") cap
    (if wages > 0 && wBp > 0 then
      [charge .pit "Kentucky local occupational license tax (wages)" wages id
        (fun x => divR .halfUp (x * wBp) BP) (level := .local)
        (statute := s!"KRS 67.750-795, KRS 68.180/197, KRS 92.281 (2026): local occupational wage tax ({jType}) at {wBp} bp")]
     else []) ++
    (if np > 0 && npBp > 0 then
      [charge .cit "Kentucky local occupational license tax (net profits)" np id
        (fun x => divR .halfUp (x * npBp) BP) (level := .local)
        (statute := s!"KRS 67.750-795, KRS 68.180/197, KRS 92.281 (2026): local occupational net profits tax ({jType}) at {npBp} bp")]
     else [])

/-! ## Local & state real property tax (`kyLocalRealProperty`, KRS 132.020, 132.810, 160.470) -/

def localRealPropertyCharges (g : CanonGlobal) : List Charge :=
  match input g "kyLocalRealProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let homestead := if boolField o "homesteadQualifies" false then 52500 else 0  -- KRS 132.810; KY DOR 2026-2027 homestead exemption = $52,500
    let taxable := pos (assessed - homestead)
    if taxable ≤ 0 then [] else
    let inclState := boolField o "includeState" true
    let countyBp := pos (intField o "countyRateBp")
    let cityBp := pos (intField o "cityRateBp")
    let rawSchoolBp := pos (intField o "schoolRateBp")
    let schoolBp :=
      if has o "schoolCompensatingRateBp" && !boolField o "voterApprovedOverride" false then
        min rawSchoolBp (divR .halfUp (pos (intField o "schoolCompensatingRateBp") * 104) 100)  -- KRS 160.470: 4% revenue limit above compensating rate
      else rawSchoolBp
    let specBp := pos (intField o "specialDistrictRateBp")
    let localBp := countyBp + cityBp + schoolBp + specBp
    (if inclState then
      [charge .propertyRecurrent "Kentucky state real property tax" taxable id
        stateRealTax2026 (level := .state)
        (statute := s!"KRS 132.020(1)(a),(2), KRS 132.810, KY DOR 2026 Rate Table: 10.30c/$100 state real property tax (homestead={homestead})")]
     else []) ++
    (if localBp > 0 then
      [charge .propertyRecurrent "Kentucky local real property tax" taxable id
        (fun x => divR .halfUp (x * localBp) BP) (level := .local)
        (statute := s!"KRS 132.020, KRS 132.810, KRS 160.470 (2026): combined local real property tax at {localBp} bp (county={countyBp}, city={cityBp}, school={schoolBp}, special={specBp}, homestead={homestead})")]
     else [])

/-! ## Local transient room tax (`kyLocalTransientRoom`, KRS 91A.350, KRS 91A.390) -/

def transientRoomRateBp (genBp convBp firstClassBp : Int) (isUrban isFirstClass : Bool) : Int :=
  let effGen := min (pos genBp) (if isUrban then 400 else 300)        -- KRS 91A.390(1)(b): up to 3%, or 4% urban-county
  let effConv := min (pos convBp) 100                                 -- KRS 91A.390(1)(c),(5): up to 1% special convention
  let effFirst := if isFirstClass then min (pos firstClassBp) 150 else 0  -- KRS 91A.390(4): up to 1.5% county with city of 1st class
  effGen + effConv + effFirst

def localTransientRoomCharges (g : CanonGlobal) : List Charge :=
  match input g "kyLocalTransientRoom" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stayDays := if has o "stayDays" then intField o "stayDays" else 1
    if boolField o "thirtyDaysOrMore" false || stayDays ≥ 30 then [] else  -- KRS 91A.390(1)(d): >= 30 continuous days exempt
    let rent := pos (intField o "lodgingRent")
    let totalBp := transientRoomRateBp
      (intField o "generalRateBp") (intField o "specialConventionRateBp") (intField o "firstClassCityAddlRateBp")
      (boolField o "isUrbanCounty" false) (boolField o "isFirstClassCityCounty" false)
    if rent ≤ 0 || totalBp ≤ 0 then [] else
    [charge .excise "Kentucky local transient room tax" rent id
      (fun x => divR .halfUp (x * totalBp) BP) (level := .local)
      (statute := s!"KRS 91A.350, KRS 91A.390(1)(b)-(d),(4),(5) (2026): local transient room tax at {totalBp} bp (stayDays={stayDays})")]

/-! ## Local insurance premium tax (`kyLocalInsurancePremium`, KRS 91A.080) -/

def localInsurancePremiumCharges (g : CanonGlobal) : List Charge :=
  match input g "kyLocalInsurancePremium" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exemptAll :=
      boolField o "isStateEmployeeGroupHealth" false || boolField o "isWorkersComp" false ||
      boolField o "isIndividualHealth" false || boolField o "isKyAccess" false ||
      boolField o "isHdhp" false || boolField o "isMultistateSurplusLines" false ||
      boolField o "isLocalGovSelfInsurance" false || boolField o "isMuniBondNonprofit" false
    if exemptAll then [] else
    let isLife := boolField o "isLifePolicy" false
    let base :=
      if isLife then pos (intField o "firstYearPremiums")  -- KRS 91A.080(2): life policies taxed on first-year premiums only
      else pos (pos (intField o "collectedPremiums") - pos (intField o "returnedPremiums"))  -- KRS 91A.080(3)
    if base ≤ 0 then [] else
    let cityBp := pos (intField o "cityRateBp")
    let countyBp := pos (intField o "countyRateBp")
    let cityTax := divR .halfUp (base * cityBp) BP
    let rawCountyTax := if boolField o "isPublicServiceCompany" false then 0 else divR .halfUp (base * countyBp) BP  -- KRS 91A.080(11)
    let countyTax :=
      if boolField o "countyPost1990" true then pos (rawCountyTax - cityTax) else rawCountyTax  -- KRS 91A.080(12): city credit against post-1990 county tax
    (if cityTax > 0 then
      [charge .excise "Kentucky local insurance premium tax (city)" base id (fun _ => cityTax) (level := .local)
        (statute := s!"KRS 91A.080(1)-(4) (2026): city insurance premium tax at {cityBp} bp (life={isLife})")]
     else []) ++
    (if countyTax > 0 then
      [charge .excise "Kentucky local insurance premium tax (county)" base id (fun _ => countyTax) (level := .local)
        (statute := s!"KRS 91A.080(1)-(4),(11)-(12) (2026): county insurance premium tax at {countyBp} bp net of city credit")]
     else [])

/-! ## Sales and use tax exemptions (`kySalesExemptions`, KRS 139.200, 139.310, 139.470, 139.480) -/

def salesExemptionsCharges (g : CanonGlobal) : List Charge :=
  match input g "kySalesExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exemptTotal :=
      pos (intField o "farmInputsAndMachinery") +
      pos (intField o "currencyAndBullion") +        -- KRS 139.480(36): currency or bullion (excluding jewelry)
      pos (intField o "residentialUtilities") +      -- KRS 139.470(7)
      pos (intField o "otherExemptSales")
    let taxableSales :=
      if has o "grossSales" then pos (pos (intField o "grossSales") - exemptTotal)
      else pos (intField o "taxableSales") + pos (intField o "jewelrySales")
    let taxableBase := taxableSales + pos (intField o "useTaxPurchases")  -- KRS 139.310
    if taxableBase ≤ 0 then [] else
    [charge .salesTax "Kentucky sales and use tax" taxableBase id
      (fun x => divR .halfUp (x * 600) BP) (level := .state)
      (statute := "KRS 139.200, KRS 139.310, KRS 139.470, KRS 139.480(4)-(15),(36) (2026): 6% sales and use tax net of statutory exemptions (farm inputs/machinery, currency/bullion excluding jewelry, residential utilities)")]

def family : Family :=
  { name := "1200 Kentucky EV power excise, sports/fixed-odds wagering excise, fiduciary tax, employer and PTE withholding, elective PTET, and property taxes (2026, stated amounts)",
    covers := [.excise, .pit, .cit, .propertyRecurrent, .salesTax],
    run := fun _ g _ =>
      evPowerCharges g ++ wageringCharges g ++ fiduciaryCharges g ++
      employerWithholdingCharges g ++ pteWithholdingCharges g ++ ptetCharges g ++
      agLandCharges g ++ unminedMineralsCharges g ++ tangiblePersonalPropertyCharges g ++
      corpIncomeCharges g ++ localOccupationalCharges g ++ localRealPropertyCharges g ++
      localTransientRoomCharges g ++ localInsurancePremiumCharges g ++ salesExemptionsCharges g }

def families : List Family := [family]

-- hand figures from 2026 statutes
#guard evPowerTax 1000 none false == 32
#guard evPowerTax 1000 none true == 64
#guard evPowerTax 1000 (some 15) false == 0
#guard evPowerTax 1000 (some 20) false == 32
#guard employerWithholdingTax 60000 == 1982
#guard divR .halfUp (25000 * 350) BP == 875
#guard divR .halfUp (40000 * 350) BP == 1400
#guard divR .halfUp (40000 * 500) BP == 2000
#guard divR .halfUp (200000 * 350) BP == 7000
#guard divR .halfUp (100000 * 975) BP == 9750
#guard divR .halfUp (100000 * 1425) BP == 14250
-- 2026 property tax hand figures (KRS 132.010, 132.020, 132.450, 132.820; KY DOR 2026 Rate Table)
#guard agLandQualifies true false 100 false false == true
#guard agLandQualifies true false 8 false false == false
#guard agLandQualifies false true 5 false false == true
#guard agLandAssessed true 120000 500000 200000 == 320000
#guard agLandAssessed false 120000 500000 200000 == 700000
#guard stateRealTax2026 320000 == 330
#guard stateRealTax2026 500000 == 515
#guard unminedMineralsExempt true false true == true
#guard unminedMineralsExempt true true true == false
#guard unminedMineralsExempt false false true == false
#guard divR .halfUp (100000 * 45) BP == 450
#guard divR .halfUp (200000 * 15) BP == 300
#guard divR .halfUp (1000000 * 5) BP == 500
#guard divR .halfUp (200000 * 15) 100000 == 30
#guard divR .halfUp (1000000 * 2301) 1000000 == 2301

-- 2026 corporate income, local, and sales tax hand figures (uso86)
#guard corpTaxableAndDue 1000000 0 0 false 0 0 0 0 0 0 0 0 0 50000 350000 1000000 true false false 0 0 0 0 0 0 0 0 == (400000, 20000)
#guard corpTaxableAndDue 1000000 0 0 false 0 0 0 0 0 0 0 0 0 0 400000 1000000 true true false 200000 1000000 200000 1000000 0 0 0 0 == (300000, 15000)
#guard corpTaxableAndDue 2000000 200000 0 false 0 0 0 0 0 0 0 0 0 0 300000 1000000 true false true 0 0 0 0 0 0 0 0 == (540000, 27000)
#guard corpTaxableAndDue 500000 0 0 false 0 0 80000 20000 40000 4000 0 0 0 0 0 0 false false false 0 0 0 0 0 0 0 0 == (596000, 29800)
#guard corpTaxableAndDue 400000 0 250000 false 120000 30000 0 0 0 0 0 0 0 0 0 0 false false false 0 0 0 0 0 0 0 0 == (640000, 32000)
#guard corpTaxableAndDue 500000 0 0 false 0 0 0 0 0 0 0 0 0 0 0 0 false false false 0 0 0 0 0 500000 0 0 == (100000, 5000)
#guard corpTaxableAndDue 400000 0 0 false 0 0 0 0 0 0 0 0 0 0 400000 400000 true false true 0 0 0 0 0 0 300000 0 == (200000, 10000)
#guard capRateBp 150 (localOccupationalCapBp "county30k") == 100
#guard capRateBp 150 (localOccupationalCapBp "county300k") == 125
#guard transientRoomRateBp 300 100 150 false true == 550
#guard transientRoomRateBp 500 200 150 true false == 500
#guard stateRealTax2026 (300000 - 52500) + divR .halfUp ((300000 - 52500) * 120) BP == 3225
#guard divR .halfUp ((100000 - 30000 - 20000) * 600) BP == 3000

end UsGlobal.KentuckyTaxes

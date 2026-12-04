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
-/
namespace UsGlobal.KentuckyTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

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

def family : Family :=
  { name := "1200 Kentucky EV power excise, sports/fixed-odds wagering excise, fiduciary tax, employer and PTE withholding, elective PTET, and property taxes (2026, stated amounts)",
    covers := [.excise, .pit, .cit, .propertyRecurrent],
    run := fun _ g _ =>
      evPowerCharges g ++ wageringCharges g ++ fiduciaryCharges g ++
      employerWithholdingCharges g ++ pteWithholdingCharges g ++ ptetCharges g ++
      agLandCharges g ++ unminedMineralsCharges g ++ tangiblePersonalPropertyCharges g }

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

end UsGlobal.KentuckyTaxes

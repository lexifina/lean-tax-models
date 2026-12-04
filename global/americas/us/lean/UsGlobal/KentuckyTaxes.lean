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

def family : Family :=
  { name := "1200 Kentucky EV power excise, sports/fixed-odds wagering excise, fiduciary tax, employer and PTE withholding, and elective PTET (2026, stated amounts)",
    covers := [.excise, .pit, .cit],
    run := fun _ g _ =>
      evPowerCharges g ++ wageringCharges g ++ fiduciaryCharges g ++
      employerWithholdingCharges g ++ pteWithholdingCharges g ++ ptetCharges g }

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

end UsGlobal.KentuckyTaxes

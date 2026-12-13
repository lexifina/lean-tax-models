import NgGlobal.Model
import NgGlobal.Y2026.Corporate
import NgGlobal.Y2026.Pit
import NgGlobal.Y2026.Other
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Nigeria: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ng.json` (Nigeria Tax Act 2025, Official Gazette No. 117 Vol. 112, in force 2026-01-01). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ng_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 1200 Tertiary education tax | repealed (NTA s. 196 (5)) |
| all other families | unknown (grade C) |
| 1200 Companies income tax | changed (builder 2): NTA s. 56 0 % / 30 %, development levy 4 % (s. 59) | `Y2026.Corporate` |
| PIT (1.x) | changed (builder 3): NTA s. 30, s. 58 Fourth Schedule, s. 162 (1) (t); CRA and minimum tax gone | `Y2026.Pit` |
| 4400 Stamp duty on conveyances | changed (builder 3): NTA s. 130, Ninth Schedule item 15 (1.5 %, exempt to N10 m) | `Y2026.Other` |
| 5111 VAT, 1100 dividend WHT | same (builder 3): NTA s. 147; s. 198 (b) |
| 1200 CIT | builder 2's family + the Withholding Regulations 2024 charges (NTA s. 198 (b), B; builder 3) | `Y2026.Other` |
-/

namespace NgGlobal.Y2026
open TaxKernel TaxKernel.Global


def copyJsonKey (src dst : Lean.Json) (k : String) : Lean.Json :=
  match src.getObjVal? k with
  | .ok v =>
    match dst with
    | .obj _ => (match dst.getObjVal? k with | .ok _ => dst | .error _ => dst.setObjVal! k v)
    | _ => Lean.Json.mkObj [(k, v)]
  | .error _ => dst

-- NTA 2025 NASS s. 162(1)(n),(s) / LIRS s. 163(1)(n),(s) & NTAA 2025 s. 51(2),(5): preserve interest exemption/finality keys when routing to Pit.out26.
def route26Meta (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let ks := ["incomePayers", "ngGovBondInterest", "ngForeignApprovedChannelInterest", "ngApprovedChannelRemittance",
             "foreign", "documentationHeld", "ngShortTermOrCorpBondInterest", "interestSecurityKind", "assetKind",
             "ngNonResident", "resident", "homeLoanInterest", "ngHomeLoanInterest"]
  { c with raw := ks.foldl (fun acc k => copyJsonKey g.raw acc k) c.raw }

def interestStatuteOrd26 : String :=
  "Nigeria Tax Act 2025 (Act No. 7, Gazette No. 117 Vol. 112, from 1.1.2026) ss. 20(1)(a), 28(1), 28(2)(a)(iii) ('income from investing activities'), 28(2)(b)(iv), 58 & Fourth Schedule; Nigeria Tax Administration Act 2025 (Act No. 5) ss. 51(1)-(2), 51(5), 55(1): non-exempt resident individual ordinary interest (including ordinary loan interest paid by a company) is taxed at Fourth Schedule progressive PIT rates with credit for tax deducted at source (PITA s. 70(7) repealed by NTA 2025 s. 195(g))"

def interestStatuteFinal26 : String :=
  "Nigeria Tax Administration Act 2025 (Act No. 5, Gazette No. 117 Vol. 112) s. 51(2) (non-resident recipient: deduction at source is final tax) and s. 51(5) ('Interest on short term securities and corporate bonds earned by an individual after deduction of tax at source, shall not be charged to further tax'); Nigeria Tax Act 2025 s. 28(2)(b)(iv) and s. 198(b) / LIRS s. 199(b) (saving Deduction of Tax at Source (Withholding) Regulations 2024 First Schedule 10 %)"

/-- 2026 individual interest family for `incomes[]` items (and synthetic empty-adult household lines where `Pit.out26` has 0 adults).
Ordinary resident individual interest is stacked onto Fourth Schedule PIT (`Pit.out26`); qualifying short-term security / corporate bond
interest (`NTAA 2025 s. 51(5)`) and non-resident domestic interest (`s. 51(2)`) bear 10 % final tax; Federal/State bond interest
(`NTA 2025 NASS s. 162(1)(n) / LIRS s. 163(1)(n)`) and approved-channel foreign interest (`s. 162(1)(s) / s. 163(1)(s)`) are exempt. -/
def interestWht26 : Family :=
  { name := "1100 Personal income tax and withholding on interest received by individuals (NTA 2025 s. 28, s. 58; NTAA 2025 s. 51)",
    covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let cRouted := route26Meta g g.household
      let noAdults := cRouted.adults.isEmpty
      let cBase : HouseholdLine :=
        if noAdults then { cRouted with adults := [NgTax.adultW 0], interest := 0 } else cRouted
      let synthHhItems : List (Income × Lean.Json × String) :=
        if noAdults && cRouted.interest > 0 then
          [({ kind := .interest, amount := cRouted.interest }, cRouted.raw, "household interest")]
        else []
      let rawIncs := (TaxKernel.K.«incomes».arr g.raw).toList
      let recItems : List (Income × Lean.Json × String) :=
        (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .interest && x.amount > 0)).map fun (x, i) =>
          (x, (rawIncs[i]?).getD Lean.Json.null, s!"income {i + 1} (interest)")
      let allItems := synthHhItems ++ recItems
      if allItems.isEmpty then [] else
      let adultJs := (TaxKernel.K.«adults».arr cBase.raw).toList
      -- NTA 2025 NASS s. 162(1)(n),(s) / LIRS s. 163(1)(n),(s) & NTAA 2025 s. 51(2),(5) (supports ENG44 typedFacts assetKind & documentationHeld on incomes[]).
      let classify (x : Income) (ij : Lean.Json) : Nat × Int :=
        let p := let s := Pit.jStr ij "payer"; if s.isEmpty then Pit.interestPayer cBase.raw else s
        let ak := Pit.jStr ij "assetKind"
        let govEx := p == "government" || ak == "governmentSecurity" || TaxKernel.K.«ngGovBondInterest».bool ij || Pit.govBondInterestExempt cBase.raw
        let forEx := x.foreign && (TaxKernel.K.«ngApprovedChannelRemittance».bool ij || TaxKernel.K.«documentationHeld».bool ij || TaxKernel.K.«ngForeignApprovedChannelInterest».bool ij || Pit.foreignApprovedInterestExempt cBase.raw)
        if govEx || forEx then (0, 0) else
        let sk := Pit.jStr ij "securityKind"
        let secFin := (!x.foreign) && (TaxKernel.K.«ngShortTermOrCorpBondInterest».bool ij || sk == "shortTermSecurity" || sk == "corporateBond" || ak == "shortTermSecurity" || ak == "corporateBond" || Pit.qualifyingSecurityInterestFinal cBase.raw)
        let aj := (adultJs[x.person]?).getD Lean.Json.null
        let nr := Pit.adultNonResident cBase.raw aj || TaxKernel.K.«ngNonResident».bool ij || Pit.jBoolFalse ij "resident"
        if secFin then (1, pos x.amount)
        else if nr then (if x.foreign then (0, 0) else (1, pos x.amount))
        else (2, pos x.amount)
      let finalCharges : List Charge :=
        allItems.filterMap fun (x, ij, ev) =>
          let (cls, amt) := classify x ij
          if cls == 1 && amt > 0 then
            some (charge .pit "Withholding tax on interest (10 %, final under NTAA 2025 s. 51(2)/(5))" amt id
              (fun y => divR .down (1000 * pos y) BP) (event := ev) (statute := interestStatuteFinal26))
          else none
      let ordItems := allItems.filterMap fun (x, ij, ev) =>
        let (cls, amt) := classify x ij
        if cls == 2 && amt > 0 then some (amt, ev) else none
      let ordCharges : List Charge :=
        let (_, cs) := ordItems.foldl (fun (accInt, accCs) (amt, ev) =>
          let cBefore := { cBase with interest := cBase.interest + accInt }
          let cAfter := { cBase with interest := cBase.interest + accInt + amt }
          let due := pos ((Pit.out26 cAfter).incomeTax - (Pit.out26 cBefore).incomeTax)
          (accInt + amt, accCs ++ [charge .pit "Personal income tax on ordinary interest (Fourth Schedule, net of WHT credit)" amt id (fun _ => due) (event := ev) (statute := interestStatuteOrd26)])) (0, [])
        cs
      finalCharges ++ ordCharges }

def interestCheck26 : CanonGlobal :=
  { id := "interest-check", household := { id := "interest-check" }, incomes := [{ kind := .interest, amount := 1000000 }] }
-- Ordinary resident individual interest N1,000,000: 0 % on first N800,000 + 15 % on N200,000 = N30,000 (Fourth Schedule).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((interestWht26.run [] interestCheck26 []).map (·.due)) == [30000]
#guard ((interestWht26.run [] { interestCheck26 with incomes := [] } []).map (·.due)) == []
-- Qualifying corporate bond / short-term security interest (NTAA 2025 s. 51(5)): 10 % final WHT = N100,000.
#guard ((interestWht26.run [] { interestCheck26 with raw := Lean.Json.mkObj [("ngShortTermOrCorpBondInterest", Lean.Json.bool true)] } []).map (·.due)) == [100000]
-- Top Fourth Schedule bracket (wages N60,000,000 -> total income N55,200,000 > N50,000,000): N10,000,000 company loan interest taxed at 25 % = N2,500,000.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((Pit.out26 { id := "loan-26", adults := [NgTax.adultW 60000000], interest := 10000000 }).incomeTax - (Pit.out26 { id := "loan-26", adults := [NgTax.adultW 60000000] }).incomeTax) == 2500000
-- Government bond exemption (NTA 2025 s. 162(1)(n) / s. 163(1)(n)): N0.
#guard ((Pit.out26 { id := "gov-26", adults := [NgTax.adultW 60000000], interest := 10000000, raw := Lean.Json.mkObj [("ngGovBondInterest", Lean.Json.bool true)] }).incomeTax - (Pit.out26 { id := "gov-26", adults := [NgTax.adultW 60000000] }).incomeTax) == 0

set_option linter.unusedVariables false in
def retainedPoliceCharge : Family :=
  { name := "6000 retained Police Trust Fund charge", covers := [.other],
    run := fun a g p =>
      ((NgGlobal.F3Company5.family25.run a { g with year := 2025 } p).filter fun ch => ch.isId NgGlobal.ChargeIds.PoliceTrustFundLevy).map fun ch =>
        { ch with statute := "Nigeria Police Trust Fund (Amendment) Act2025 No5, Gazette No147 Vol113 published6August2026 ppA69-A70, read officialNASSscan: section2 substitutes twelve for six in PrincipalAct2019 section2(2); commencement/assent16July2025. Duration extension read; no six-year termination assumed on2026 key. Company rate0.005% and originalprofitbase: carried forward, 2026 unverified; PrincipalAct2019 section4 and later2026 enactments unread. NTA196(4),(6) concern NITDA/NASENI." } }

def policeCheck26 : CanonGlobal :=
  { id := "police-check", entity := .company, household := { id := "police-check" }, company := { profit := 1000000, turnover := 5000000 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((retainedPoliceCharge.run [] policeCheck26 []).map (·.due)) == [50]
#guard ((retainedPoliceCharge.run [] { policeCheck26 with company := {} } []).map (·.due)) == []

def familyYear (n : String) : FamilyYear :=
  match n with
  | "3000 Industrial Training Fund contribution (1 % of total annual payroll)" =>
    .same "ITF Act (1 % of payroll) neither repealed (NTA 2025 s. 195) nor amended (s. 196); other 2025-26 acts not checked (research ng.json entry 6, grade B)"
  | "2200 Employees' Compensation Fund (NSITF), employer contribution (1 % of monthly payroll)" =>
    .same "Employees' Compensation Act not in the NTA 2025 s. 195 / 196 lists; other 2025-26 acts not checked (research ng.json entry 7, grade B)"
  | "5111 Value Added Tax" =>
    .same "Nigeria Tax Act 2025 s. 147: VAT 'at the rate of 7.5%' on all taxable supplies from 2026-01-01 (VAT Act Cap. V1 repealed, s. 195 (j)); the 2025 family applies the standard rate only, as before (research ng.json entry 0; builder 3 read s. 147 in the gazette print)"
  | "1100 Withholding tax on dividends received by individuals (10 %, final)" =>
    .replace [NgGlobal.divWht, interestWht26]
  | "1200 Companies income tax" => .replace [Other.corporate]
  | "4400 Stamp duty on conveyances or transfers on sale of any property (75 kobo per N50 of the consideration, on the vendee)" => .replace [Other.stampConveyance]
  | "1200 Tertiary education tax (3 % of assessable profit)" => .repealed "TETFund Act ss. 1-3 (3) deleted by the Nigeria Tax Act 2025 s. 196 (5) from 2026-01-01; replaced by the development levy of 4 % of assessable profits (NTA s. 59 (1)), not modelled for 2026 (grade C)"
  | "5123 customs import duties" =>
    .same "WTO IDB 2026 MFN applied rates equal to IDB 2025 on all 50 national lines of the 22 pack headings (C566) (research errata 2026-11-22, reviewer H3, B; the 2025 tariff rules reused for 2026 events)"
  | "6000 Sector levies on company profit (NITDA, NASENI, Police Trust Fund) (reviewer F3)" => .replace [NgGlobal.F3Company5.family26, retainedPoliceCharge]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Police Trust Fund duration: Act5/2025 section2 extends PrincipalAct section2(2) from six to twelve years, commencement16July2025, officialNASSgazette read. Companyrate/base and subsequent2026 changes: carried forward, 2026 unverified", "Nigeria 2026: kernel 2.10.0 dated model; family statuses in NgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NgGlobal.F3Company5.notes26 g ++ NgGlobal.nhiaNotes g ++ Corporate.unsupported g }

def modelBase26 : GlobalModel :=
  let m0 := NgGlobal.model.forYear plan
  { m0 with route := fun g => route26Meta g (m0.route g) }

/-- Property rates on a home (2 Dec 2026). Constitution of the Federal Republic of Nigeria 1999, Fourth Schedule,
paragraph 1 (j) (nass.gov.ng, read 2 Dec 2026): a function of a local government council is the «assessment of
privately owned houses or tenements for the purpose of levying such rates as may be prescribed by the House of
Assembly of a State». The charge (a land use charge or a tenement rate) is therefore each State's law, and no
State's law was read: the rate is an input without a default, `localRates.propertyTax`, entered as a percent of the
property's value (on the line, in the household or on the asset) and applied to the asset's assessed value, else its
market value. A State law that rates the annual value, or gives reliefs before the rate, has to be converted into
that percent by whoever supplies it. Without the rate nothing is booked and the line is listed. -/
def propertyRates : LocalTax :=
  { key := "propertyTax", name := "Property rates (State law)", base := .assets [.home, .realEstate, .land],
    unit := .percent,
    statute := "Constitution of the Federal Republic of Nigeria 1999, Fourth Schedule para. 1 (j): rates on privately owned houses or tenements as prescribed by the House of Assembly of the State" }

def propertyRates26 : Family := propertyRates.family

def model : GlobalModel :=
  { modelBase26 with
    families := modelBase26.families ++ [propertyRates26],
    unsupported := fun args g => modelBase26.unsupported args g ++ propertyRates.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end NgGlobal.Y2026

namespace NgGlobal
open TaxKernel TaxKernel.Global

/-- Nigeria with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end NgGlobal

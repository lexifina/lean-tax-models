import LkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Sri Lanka 2025: value added tax (5111), Social Security Contribution Levy (5113); excise not modelled

Source: Value Added Tax Act, No. 14 of 2002, IRD consolidated text "incorporating amendments up to 2025" (26 Dec 2025;
each amendment with its Act and effective date), and the Value Added Tax (Amendment) Act, No. 4 of 2025 (certified
11 Apr 2025) itself (ird.gov.lk `publications/Value Added Tax_Acts/`; `lk/law/lk_vat_cons2025.pdf`,
`lk/law/lk_vat_04_2025.pdf`, sha256 in `SHA256SUMS`).
* **s. 2 (1) (ix)**: "for any taxable period commencing on or after January 1, 2024 at the rate of eighteen per centum
  (of which the tax fraction is 9/59)" (s. 2 (3) of Act 16 of 2024).
* **s. 10 (viii)**: registration where taxable supplies in the twelve months exceed sixty million rupees (or fifteen
  million in a taxable period): threshold 60 000 000.
* **First Schedule Part III** (taxable periods from 1 Jan 2024; Act 32 of 2023, as amended by Act 4 of 2025 s. 14):
  (a) (i) wheat and wheat flour, (iii) prescribed pharmaceuticals, (vi) kerosene; (b) (i) educational services,
  (ii) public passenger transport (not air, water, tourist or taxi), (iii) electricity, (viii) financial services
  (accounts, currency exchange, loans, securities; life insurance only), (ix) healthcare services other than hospital
  room charges, (x) Special Commodity Levy articles, (xii) locally made rice, rice flour and bread, (xiii) unprocessed
  local agricultural and fishing products, (xxv) liquid milk and yoghurt from local fresh milk.
* Residential letting is not in Part III (Part II item (xi) (e) already excluded lease or rent from 1 Jan 2023):
  standard-rated.

**Social Security Contribution Levy** (gap-closing session): Act No. 25 of 2022 and its amending Acts No. 15 of 2023, No. 15
of 2024 and No. 24 of 2025, read in lexifina/sri-lanka-law `act/2022/025`, `act/2023/015`, `act/2024/015`, `act/2025/024`
(official source parliament.lk act details G6262, G6303, G6336, G6407).
* **s. 3 (1)**: 2.5 % of the liable turnover of every taxable person (s. 2: importers, manufacturers, service providers,
  wholesalers and retailers) for every quarter from 1 October 2022. **Second Schedule**: liable turnover = 100 % of
  imports, 85 % of a manufacturer's turnover, 100 % of services (financial services: value addition), 50 % of wholesale
  and retail turnover (25 % for a manufacturer's registered distributor). s. 3 (3): turnover excludes VAT.
* **s. 4 (1) (c)** (Act No. 15 of 2024 s. 2, periods from 1 January 2024): registration once the turnover of four
  consecutive quarters exceeds Rs 60 million; s. 5 (1) (c): cancellation at or below it. Modelled: a company with annual
  turnover above Rs 60 million pays 2.5 % of the share of its turnover set by `company.sector` (manufacturing 85 %,
  commercialTrading 50 %, telecom and tourism 100 %); other or absent sectors are listed (grade C), as are financial
  services (value addition basis) and the First Schedule exemptions (exports, fuel from 1 July 2025 by Act No. 24 of
  2025 s. 2 (2), electricity generation, and others).
* Classification: a multi-stage cumulative turnover tax: OECD 5113 (Interpretative Guide §63), not 5126.
-/

namespace LkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Value added tax", standard := 1800, threshold := 60000000,
    classOf := fun gd => match gd with
      | .food | .medicines | .health | .education | .transport | .electricity | .financial | .heatingOil => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act No. 14 of 2002 s. 2 (1) (ix) (18 %), s. 10 (viii) (Rs 60 million), First Schedule Part III"


/-- `company.sector` (string or array) and `flags`. -/
def sectorsOf (g : CanonGlobal) : List String :=
  (match (g.raw.getObjValD TaxKernel.K.«company».name).getObjValD TaxKernel.K.«sector».name with
   | Lean.Json.str s => [s]
   | Lean.Json.arr a => a.toList.filterMap fun j => match j with | Lean.Json.str s => some s | _ => none
   | _ => []) ++ g.company.flags
/-- SSCL Act No. 25 of 2022 Second Schedule: liable share of turnover (bp) by sector; `none` when the sector is absent or its
share is not read from the company's facts (financial services, exempt or mixed activities). -/
def ssclShareBp (g : CanonGlobal) : Option Int :=
  let s := sectorsOf g
  if s.any (fun x => ["bank", "insurer", "petroleum", "utilities", "shipping", "agriculture", "mining"].contains x) then none
  else if s.contains "manufacturing" then some 8500
  else if s.contains "commercialTrading" then some 5000
  else if s.any (fun x => ["telecom", "tourism"].contains x) then some 10000
  else none
def ssclEffectiveDate (g : CanonGlobal) : String :=
  let d := TaxKernel.K.«date».str g.raw
  if d != "" then d else if g.year == 2026 then "2026-07-01" else "2025-07-01"

/-- SSCL Act No. 25 of 2022 ss. 4 (1) (c), 5 (1) (c) (Act No. 15 of 2024): Rs 60,000,000 from 2024-01-01 prior to 2026-07-01;
ss. 4 (1) (d), 5 (1) (d) inserted by SSCL (Amendment) Act, No. 10 of 2026 ss. 2 (2), 3 (3): Rs 36,000,000 on or after 2026-07-01. -/
def ssclThreshold (g : CanonGlobal) : Int :=
  if g.year == 2026 && ssclEffectiveDate g >= "2026-07-01" then 36000000 else 60000000

/-- s. 3 (1): 2.5 % of the liable turnover; registration threshold Rs 60 million prior to 2026-07-01, Rs 36 million from 2026-07-01. -/
def ssclCharges (g : CanonGlobal) : List Charge :=
  let thr := ssclThreshold g
  if g.entity != .company || g.company.turnover ≤ thr then [] else
  match ssclShareBp g with
  | none => []
  | some sh =>
    let thrCite := if thr == 36000000 then "ss. 4 (1) (d), 5 (1) (d) as inserted by Act No. 10 of 2026 ss. 2-3 (Rs 36 million from 2026-07-01)"
                   else "ss. 4 (1) (c), 5 (1) (c) as amended by Act No. 15 of 2024 (Rs 60 million)"
    [charge .salesTax "Social Security Contribution Levy (2.5 % of the liable turnover)" g.company.turnover
      (fun t => divR .down (t * sh) BP) (fun b => divR .down (250 * b) BP) (bearer := .entity)
      (statute := s!"Social Security Contribution Levy Act, No. 25 of 2022 s. 3 (1), Second Schedule (liable turnover {sh / 100} %), {thrCite}")]

def familiesLegacy : List Family :=
  [{ name := "5111 Value added tax", covers := [.vat, .salesTax],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ ssclCharges g }]

def lkDateForYear (y : Int) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ((y == 2025 && ys == "2025") || (y == 2026 && ys == "2026"))
    && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def lkDate (date : String) : Bool := lkDateForYear 2025 date

def lkLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

def lkRate (good : Good) (sub date : String) : Option Int :=
  match good, sub with
  | .other, "lkOrdinaryDomestic" => some 1800
  | .food, "lkProcessedConfectionery" => some 1800
  | .food, "lkWheatFlour" => some 0
  | .food, "lkInfantMilkPowder" => some 0
  | .food, "lkLocalRiceBread" => some 0
  | .food, "lkUnprocessedLocalProduce" => some 0
  | .food, "lkLocalFreshMilkYoghurt" => some (if date >= "2025-04-11" then 0 else 1800)
  | .medicines, "lkPrescribedTherapeuticDrug" => some 0
  | .medicines, "lkNonPrescriptionNonExemptDrug" => some 1800
  | .health, "lkQualifiedHealthcare" => some 0
  | .health, "lkHospitalRoomCharge" => some 1800
  | .education, "lkEducationalService" => some 0
  | .transport, "lkPublicLandPassengerFare" => some 0
  | .transport, "lkDomesticAirFare" => some 1800
  | .transport, "lkDomesticWaterFare" => some 1800
  | .transport, "lkTaxiFare" => some 1800
  | .electricity, "lkElectricitySupply" => some 0
  | .insurance, "lkLifeInsurance" => some 0
  | .insurance, "lkCropLivestockInsurance" => some 0
  | .insurance, "lkPropertyInsurance" => some 1800
  | .clothing, "lkLocalHandloomTextile" => some 0
  | .rent, "lkResidentialLease" => some 1800
  | _, _ => none

/-- Official IRD2025 consolidation (convenience text, amendments dated) VAT2/10,
FirstSchedulePartIII; Act4/2025ss1/14 adds processed local-fresh-milk yoghurt
exemption from11April2025. https://www.ird.gov.lk/en/publications/Value%20Added%20Tax_Acts/VAT_Act_No_14[E]_2002_(Consolidation_2025).pdf
https://www.ird.gov.lk/en/publications/Value%20Added%20Tax_Acts/VAT_Act_No_04-2025_E.pdf
No inputcredit, financial-service value-addition or SSCL determination added. -/
def lkBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "lk")
def lkBusinessActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)).startsWith "lk"
def lkBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let date := lkLineDate line g
    if s.amount < 0 || TaxKernel.K.«imported».bool line false || !lkDateForYear g.year date then none else
    let bp ← lkRate s.good (TaxKernel.K.«sub».str line) date
    some (divR .down (s.amount*bp) (BP+bp))
def lkBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && lkDateForYear g.year (TaxKernel.K.«date».str g.raw) && (lkBasketAmounts g).all (·.isSome)
def lkSmall (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let period := TaxKernel.K.«vatTaxablePeriodSupplies».int co (-1)
  let annual := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  let nextp := TaxKernel.K.«vatNextTaxablePeriodSupplies».int co (-1)
  let nexta := TaxKernel.K.«vatNext12MonthTaxableSupplies».int co (-1)
  ["lkSmall2025", "lkSmall2026", "lkSmall"].contains (TaxKernel.K.«vatRegime».str co)
  && period >= isum (g.company.sales.map (·.net)) && period >= 0 && period <= 15000000
  && annual >= period && annual <= 60000000 && nextp >= 0 && nextp <= 15000000
  && nexta >= nextp && nexta <= 60000000
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false
  && TaxKernel.K.«vatNoCommercialImportExport».bool co false
  && !TaxKernel.K.«vatLiabilityEstablished».bool co false
def lkBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let date := lkLineDate line g
    if s.net < 0 || s.exported || !lkDateForYear g.year date then none else
    let bp ← lkRate s.good (TaxKernel.K.«sub».str line) date
    some (if lkSmall g then 0 else divR .down (s.net*bp) BP)
def lkBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  (g.year == 2025 || g.year == 2026) && lkDateForYear g.year (TaxKernel.K.«date».str g.raw) && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (lkSmall g || (["lkRegistered2025", "lkRegistered2026", "lkRegistered"].contains (TaxKernel.K.«vatRegime».str co) && TaxKernel.K.«vatLiabilityEstablished».bool co false))
  && (lkBusinessAmounts g).all (·.isSome)
def lkStatute : String := "VATAct14/2002ss2/10andFirstScheduleIII;Act4/2025ss1/14yoghurtexemptfrom11Apr2025;qualified2025registered/smallfacts https://www.ird.gov.lk/en/publications/Value%20Added%20Tax_Acts/VAT_Act_No_04-2025_E.pdf"
def families : List Family :=
  familiesLegacy.map fun family =>
    { family with
      run := fun es g rs =>
        let old := family.run es g rs
        old.filter (fun c => c.oecd != .vat ||
          !((c.isEvent .basket && lkBasketActive g) ||
            (c.isEvent .supplies && g.entity == .company && lkBusinessActive g))) ++
        (if lkBasketActive g && lkBasketReady g && !g.consumption.isEmpty then
          [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
            (fun _ => isum ((lkBasketAmounts g).map (·.getD 0)))
            (eventTag := some .basket) (bearer := .consumer) (statute := lkStatute)] else []) ++
        (if g.entity == .company && lkBusinessActive g && lkBusinessReady g && !g.company.sales.isEmpty then
          [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
            (fun _ => isum ((lkBusinessAmounts g).map (·.getD 0)))
            (eventTag := some .supplies) (bearer := .consumer) (statute := lkStatute)] else []) }


def absent : List Absent :=
  []

def notes : List String := ["LK 5111: VAT Act No. 14 of 2002, IRD consolidation to 2025 + Amendment Act No. 4 of 2025 (rate 18 % from 1 Jan 2024; First Schedule Part III)"]

def unsupportedLegacy (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["food is modelled as exempt: rice, bread, wheat flour, unprocessed local produce and fish, local liquid milk and Special Commodity Levy articles are exempt (First Schedule Part III (a) (i), (b) (x), (xii), (xiii), (xxv)); processed food is taxable at 18 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .medicines) then ["only pharmaceuticals bought on a physician's prescription (and ayurvedic preparations) are exempt (Part III (a) (iii)-(iv)); applied to the whole class"] else [])
  ++ (if g.consumption.any (fun s => s.good == .transport) then ["public passenger transport other than air, water, tourist and taxi services is exempt (Part III (b) (ii)); applied to the whole class"] else [])
  ++ (if g.consumption.any (fun s => s.good == .insurance) then ["only life, Agrahara and crop/livestock insurance are exempt (Part III (b) (viii) (I)); insurance is modelled as taxable"] else [])
  ++ (if g.entity == .company && g.company.turnover > ssclThreshold g && (ssclShareBp g).isNone then ["5113 SSCL: the liable share of turnover (Second Schedule) depends on the activity: company.sector absent or not one of manufacturing, commercialTrading, telecom, tourism (financial services: value addition basis): not booked (grade C)"] else [])
  ++ (if g.entity == .company && g.company.turnover > ssclThreshold g then ["5113 SSCL: First Schedule exemptions (exports, fuel from 1 July 2025, electricity generation, healthcare, education and others) and the 25 % share for registered distributors not applied; imports (100 %) not in the company facts"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (lkBasketActive g && !lkBasketReady g) || (g.entity == .company && lkBusinessActive g && !g.company.sales.isEmpty && !lkBusinessReady g) then
    ["5111 grade C: qualified2025domestic categories/dates and establishedregistered or complete four-test small-status facts required; inputs/exports/crossingdates unpriced"] else []) ++
  (unsupportedLegacy args g).filter (fun n => !(lkBasketActive g && lkBasketReady g &&
    (["food is modelled", "only pharmaceuticals", "public passenger transport", "only life,"].any (fun p => n.startsWith p))))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1180 } == 180
#guard vat.embedded { good := .rent, amount := 1180 } == 180
#guard vat.embedded { good := .electricity, amount := 1180 } == 0
#guard vat.net { turnover := 60000000, sales := [{ good := .other, net := 60000000 }] } == 0
#guard (ssclCharges { id := "t", household := { id := "t" }, entity := .company, company := { turnover := 100000000, flags := ["manufacturing"] } }).map (·.due) == [2125000]
#guard (ssclCharges { id := "t", household := { id := "t" }, entity := .company, company := { turnover := 100000000, flags := ["commercialTrading"] } }).map (·.due) == [1250000]
#guard (ssclCharges { id := "t", household := { id := "t" }, entity := .company, company := { turnover := 60000000, flags := ["manufacturing"] } }).length == 0
#guard (ssclCharges { id := "t", household := { id := "t" }, entity := .company, company := { turnover := 100000000 } }).length == 0
#guard (ssclCharges { id := "t", year := 2026, household := { id := "t" }, entity := .company, company := { turnover := 50000000, flags := ["manufacturing"] } }).map (·.due) == [1062500]
#guard (ssclCharges { id := "t", year := 2026, household := { id := "t" }, entity := .company, company := { turnover := 36000000, flags := ["manufacturing"] } }).length == 0

end LkGlobal.Consumption

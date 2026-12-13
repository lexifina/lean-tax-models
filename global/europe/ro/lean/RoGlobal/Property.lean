import RoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RO 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (taxe notariale / impozit pe transferul proprietăților (Codul fiscal art. 111: 1 %/3 % on the seller)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Codul fiscal Titlul IX (impozitul pe clădiri, București)): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)

* **4400 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, Romania, Corporate - Other taxes, accessed 2025-06-17 (an archived copy; `law/pwc_corpother_wb2025.txt`): property transfer tax: none; notary fees only (PwC WWTS Corporate - Other taxes, 2025-06-17 (an archived copy))

* **4100 Recurrent property tax (pass 6 note, grade C)**: Codul fiscal Titlul IX (impozitul pe clădiri, București): impozit pe clădiri / teren set by the local council (Codul fiscal art. 457-465 ranges); București rates not read (pass 6 note (PwC WWTS 2025 captures on disk))


## 4100 Impozit pe clădiri rezidențiale, persoane fizice (rate as input) (gap pass, grade C)
Source: Codul fiscal (Legea 227/2015) art. 457 (0,08-0,2 % of the taxable value of residential buildings of individuals).
* rate as input: localRates.propertyTax {rate, source, date, municipality}; no rate given: grade C note per item


## 4100 Impozit pe clădiri rezidențiale (local-tax framework pass, grade B, framework (local rate input))
Source: EC Taxes in Europe Database (TEDB), tax 497, situation 01/01/2025 (rest-api/tax/rate and legalBase, harvested 2026-11-21).
* rate: 'For residential buildings: 0.08-0.2% from the taxable value of the building. For non-residential buildings: from 0.2% to 1.3%'
* worked case: home with taxable value 250 000 RON, example rate 0,1 %: 250 RON
-/

namespace RoGlobal.Property
open TaxKernel TaxKernel.Global

/-- A case entity from its JSON (local-tax framework pass guards). -/
def lfwG (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

/-- Impozit pe clădiri rezidențiale (kernel 2.8.0 `LocalTax`, local-tax framework pass). -/
def lfw4100P0 : LocalTax :=
  { key := "propertyTax",   name := "Impozit pe clădiri rezidențiale",   base := .assets [.home, .realEstate],   unit := .percent,   minNum := 8,   minDen := 100,   maxNum := 2,   maxDen := 10,   statute := "Codul fiscal art. 457 alin. (1) (0,08-0,2 % of the taxable value of residential buildings)" }

/-- 2025 fix (builder 5, FIXES_2025 ro / research reviewer G): impozitul special pe bunurile imobile și mobile de valoare
mare, Codul fiscal Titlul X^1 (Legea 296/2023 art. III pct. 65, from 1.1.2024; OUG 43/2024), in force in 2025
(Codul fiscal captures 2.5.2025 and 25.11.2025, `ro/law/cf_wb2025*.txt`). Art. 500^1 (1) a), art. 500^2 a): natural
persons owning on 31 December of the previous year a residential building whose art. 457 taxable value exceeds
2 500 000 lei: 0,3 % of the excess; (1) b), art. 500^2 b): natural and legal persons owning a car registered in
Romania whose acquisition value exceeds 375 000 lei: 0,3 % of the excess, for 5 years from the fiscal year of handover.
State budget (art. 500^3 (4)). OECD: 4100 for the buildings (gross recurrent tax on immovable property, not a net
wealth tax: the 4200 'not levied' entry stands) and 5200 for the cars. The asset's `assessed` value stands for the
art. 457 value. Explicit acquisition value and handover year replace the earlier proxies; see the current owner review below. -/
def hvBase (a : Asset) : Int := a.assessed
def hvBuilding (b : Int) : Int := divR .down (3 * pos (b - 2500000)) 1000
def hvCar (v : Int) : Int := divR .down (3 * pos (v - 375000)) 1000

/- Fiscal Code500^1(1)(a), both2025/2026: "situate în România" and
"la data de 31 decembrie a anului fiscal anterior"; (b):
"autoturisme înmatriculate/înregistrate în România".
Official year versions, hashes and remaining scope limitations:
global/owners/RO/HIGH_VALUE_SCOPE_REVIEW.md. -/
def hvHomeInScope (g : CanonGlobal) (i : Nat) : Bool :=
  let j := assetJson g i
  let country := (TaxKernel.K.«country».str j).toUpper
  let prior := match j.getObjVal? TaxKernel.K.«roOwnedPreviousDec31».name with
    | .ok (.bool b) => b
    | .ok _ => false
    | .error _ => true
  (country == "" || country == "RO") && prior

/-- The same order as CanonGlobal.vehicles: asset vehicles, then company vehicles. -/
def hvVehicleInputs (g : CanonGlobal) : List Lean.Json :=
  (g.assets.zipIdx.filterMap fun (a, i) =>
    if a.kind == .vehicle then some (assetJson g i) else none)
  ++ (if g.entity == .company then (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList else [])

def hvCarInScope (g : CanonGlobal) (i : Nat) : Bool :=
  let j := ((hvVehicleInputs g)[i]?).getD Lean.Json.null
  let country := (TaxKernel.K.«registrationCountry».str j).toUpper
  country == "" || country == "RO"

/- Code 500^1–500^3, official 2025/2026 editions: the building base is the
assessment communicated by the local authority; the car base is acquisition value,
and its five fiscal years start with handover. Quotes, dates, hashes and scope:
global/owners/RO/HIGH_VALUE_BASIS_REVIEW.md. Current-year per-property rounding
follows the official Form216 instructions/assistance, HIGH_VALUE_ROUNDING_REVIEW.md. -/
def hvNat? (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && decide (numToInt n ≥ 0) then some (numToInt n) else none
  | _ => none

def hvVehicleInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  ((hvVehicleInputs g)[i]?).getD Lean.Json.null

/-- Ordinary full ownership unless a different ownership share is stated. -/
def hvWholeOwnership (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«roOwnershipSharePct».name with
  | .error _ => true
  | .ok _ => hvNat? j "roOwnershipSharePct" == some 100

/- OPANAF3738/2024 as amended by917/2026, official D216 validation and
assistance fields: ROUND per property, Math.round for nonnegative amounts.
Year branches and original scripts: owners/RO/HIGH_VALUE_ROUNDING_REVIEW.md. -/
def hvExactAmount (year : Nat) (rate threshold value : Int) : Except String (Int × Int) :=
  let numerator := rate * pos (value - threshold)
  if year == 2025 || year == 2026 then .ok (value, (numerator + 500) / 1000)
  else if numerator % 1000 != 0 then
    .error "fractional-RON special tax: applicable rounding provision not read"
  else .ok (value, numerator / 1000)

/- OPANAF3738/2024 instructions10.1.3/10.1.4, retained by917/2026:
apply the supplied building ownership share to the positive whole-building excess.
Source/year/precision limits: owners/RO/HIGH_VALUE_SHARE_REVIEW.md. -/
def hvBuildingAllocated (g : CanonGlobal) (j : Lean.Json) (value : Int) : Except String Int := do
  let excess := pos (value - 2500000)
  if g.year != 2025 && g.year != 2026 then
    if hvWholeOwnership j then return excess
    else throw "joint or partial ownership: allocation is not computed"
  let (num, den) ← match j.getObjVal? TaxKernel.K.«roOwnershipSharePct».name with
    | .error _ => .ok (100, 1)
    | .ok (.num n) =>
      let den := (10 : Int) ^ n.exponent
      if n.exponent > 2 ∨ n.mantissa ≤ 0 ∨ n.mantissa > 100 * den then
        .error "building ownership percentage must be greater than0 and at most100, with at most2decimal places"
      else .ok (n.mantissa, den)
    | .ok _ => .error "building ownership percentage must be numeric"
  let numerator := excess * num
  let denominator := 100 * den
  if numerator % denominator != 0 then
    throw "fractional allocated building base is not computed"
  return numerator / denominator

/- Code500^1(1)(a) refers to residential buildings as defined by453(f),
not an asset-label-only classification. Both-year source/conditions:
owners/RO/HIGH_VALUE_CLASSIFICATION_REVIEW.md. -/
def hvBuildingRecord (g : CanonGlobal) (a : Asset) : Bool :=
  a.kind == .home || ((g.year == 2025 || g.year == 2026) && a.kind == .realEstate)

def hvResidential (g : CanonGlobal) (j : Lean.Json) : Except String Bool := do
  if g.year != 2025 && g.year != 2026 then return true
  match j.getObjVal? TaxKernel.K.«roMixedUse».name with
  | .error _ => pure ()
  | .ok (.bool false) => pure ()
  | .ok (.bool true) => throw "mixed-use building classification/apportionment is not computed"
  | .ok _ => throw "roMixedUse must be a boolean classification fact"
  match j.getObjVal? TaxKernel.K.«roResidential».name with
  | .error _ =>
    if TaxKernel.K.«kind».str j == "home" then return true
    else throw "realEstate requires an explicit roResidential classification fact"
  | .ok (.bool b) => return b
  | .ok _ => throw "roResidential must be a boolean classification fact"

def hvHomeAmount (rate : Int) (g : CanonGlobal) (i : Nat) : Except String (Int × Int × Int) := do
  if g.entity == .company || !hvHomeInScope g i then return (0, 0, 0)
  let j := assetJson g i
  let residential ← hvResidential g j
  if !residential then return (0, 0, 0)
  let value ← match hvNat? j "assessed" with
    | none => .error "assessed must supply the local authority's art.457 taxable value as a nonnegative integer in RON; market value is not a substitute"
    | some v => .ok v
  if value ≤ 2500000 then return (value, 0, 0)
  let allocated ← hvBuildingAllocated g j value
  let (_, due) ← hvExactAmount g.year rate 0 allocated
  return (value, allocated, due)

def hvCarAmount (rate : Int) (g : CanonGlobal) (i : Nat) : Except String (Int × Int) :=
  if !hvCarInScope g i then .ok (0, 0) else
  let j := hvVehicleInput g i
  match hvNat? j "roAcquisitionValue" with
  | none => .error "roAcquisitionValue must supply the car's acquisition cost/price as a nonnegative integer in RON; market value is not a substitute"
  | some value =>
    if value ≤ 375000 then .ok (value, 0)
    else if !hvWholeOwnership j then .error "joint or partial ownership: allocation is not computed"
    else match hvNat? j "roHandoverYear" with
      | none => .error "roHandoverYear must supply the fiscal year of handover into the taxpayer's ownership; first registration is not a substitute"
      | some year =>
        if year == 0 then .error "roHandoverYear must be positive"
        else if g.year < year || year + 4 < g.year then .ok (value, 0)
        else hvExactAmount g.year rate 375000 value

def hvFamily (rate : Int) (citation : String) : Family :=
  { name := "4100 Impozitul special pe bunurile de valoare mare", covers := [.propertyRecurrent, .useOfGoods],
    run := fun _ g _ =>
      (g.assets.zipIdx.filterMap fun (a, i) =>
        if !hvBuildingRecord g a then none else
        match hvHomeAmount rate g i with
        | .error _ => none
        | .ok (base, allocated, due) => if due == 0 then none else
          some (charge .propertyRecurrent "Impozitul special pe bunurile de valoare mare (clădiri rezidențiale)" base
            (fun b => if g.year == 2025 || g.year == 2026 then allocated else b) (fun _ => due)
            (event := s!"asset {i + 1}") (statute := citation ++
              (if g.year == 2025 || g.year == 2026 then "; building: art.457 whole assessment, supplied ownership share of excess; OPANAF3738/2024,917/2026"
               else "; building: local authority's art.457 taxable value, ordinary full ownership"))))
      ++ (g.vehicles.zipIdx.filterMap fun (v, i) =>
        if v.kind != .car then none else
        match hvCarAmount rate g i with
        | .error _ => none
        | .ok (base, due) => if due == 0 then none else
          some (charge .useOfGoods "Impozitul special pe bunurile de valoare mare (autoturisme)" base id (fun _ => due)
            (event := s!"vehicle {i + 1}") (statute := citation ++ "; car: acquisition value, five fiscal years from handover"))) }

def hvF : Family := hvFamily 3
  "Codul fiscal art.500^1, 500^2, 500^3: 2025, 0.3% above 2500000 lei for buildings and 375000 lei for cars; full fiscal year"

def hvNotes (g : CanonGlobal) : List String :=
  let rate := if g.year == 2026 then 9 else 3
  let calculationNote := if g.year == 2025 || g.year == 2026 then
    "Valuation, car ownership allocation, fractional allocated building bases, filing and collection are not derived. Building roOwnershipSharePct is applied to the positive whole-building excess before tax; integral allocated RON bases are supported. home supplies the ordinary residential default unless an explicit roResidential fact says otherwise; realEstate requires roResidential. Mixed-use or malformed classification facts are unpriced. Per-property principal rounds to whole RON with exact halves up, under official Form216 validation/assistance (OPANAF3738/2024,917/2026); independently rounded amounts are summed."
    else "Valuation, joint ownership allocation, fractional-RON tax rounding, filing and collection are not derived."
  (if (g.entity != .company && g.assets.any (hvBuildingRecord g)) || g.vehicles.any (fun v => v.kind == .car) then
    ["High-value special tax: Romanian building situs, previous-31-December ownership, Romanian car registration and ordinary full ownership are assumed unless contrary facts are stated. Building assessed is the authority's art.457 value; cars require roAcquisitionValue and, above the threshold, roHandoverYear. Market value and first registration are not substitutes. " ++ calculationNote ++ " Missing or unsupported facts are listed per record as not computed."] else [])
  ++ (g.assets.zipIdx.filterMap fun (a, i) =>
    if !hvBuildingRecord g a then none else
    match hvHomeAmount rate g i with
    | .ok _ => none
    | .error why => some s!"High-value building {i + 1}: {why} (not computed)")
  ++ (g.vehicles.zipIdx.filterMap fun (v, i) =>
    if v.kind != .car then none else
    match hvCarAmount rate g i with
    | .ok _ => none
    | .error why => some s!"High-value car {i + 1}: {why} (not computed)")

/- Code455(1),457(1)/(2),461(1), both official editions; 2026 also457(1^1).
Original words, dates, hashes and conditions: owners/RO/RESIDENTIAL_PROPERTY_REVIEW.md.
The municipal assessment and local rates are case facts, never market-value proxies. -/
/- HG1/2016, TitleIX point11(n), both2025/2026: "prin majorare când fracțiunile în bani sunt de 50 de bani sau mai mari".
Local budget principal only; full source/version/conditions: owners/RO/LOCAL_ROUNDING_REVIEW.md. -/
def residentialRoundedTax (numerator denominator : Int) : Int :=
  (2 * numerator + denominator) / (2 * denominator)

/- HCGMB356/20.12.2024 and514/23.12.2025, art.1/annex1 point1.2:
"clădirile rezidenţiale ... proprietatea persoanelor fizice", "0,1%", separately read for2025/2026.
Municipiul București, sector budget; sources/conditions: owners/RO/BUCHAREST_RESIDENTIAL_REVIEW.md. -/
/-- L057 (reviewer D6 2026-12-12): the place a local rate or item names, as this model declares places: `bucharest` (the
spellings above, any case), `unstated` (`""`), or `other` (the name as given, kept for the messages; two `other` places
are the same only if their names are). The rules below test the type, not the text. -/
inductive RoPlace where
  | unstated | bucharest | other (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

def RoPlace.ofName (s : String) : RoPlace :=
  if s == "" then .unstated
  else if ["bucharest", "bucuresti", "bucurești", "bucureşti"].contains s.toLower then .bucharest else .other s

-- provenance: regression (the typed reading selects the same names as the text test it replaces)
#guard ["Bucharest", "BUCUREȘTI", "bucurești", "bucureşti", "", "Cluj-Napoca", "Sector 1"].all fun s =>
  (RoPlace.ofName s == .bucharest) == ["bucharest", "bucuresti", "bucurești", "bucureşti"].contains s.toLower

def residentialBucharestName (s : String) : Bool := RoPlace.ofName s == .bucharest

def residentialBucharest (g : CanonGlobal) (it : LocalItem) : Bool :=
  (g.year == 2025 || g.year == 2026) && residentialBucharestName it.region

def residentialCouncilTax (g : CanonGlobal) (it : LocalItem) (prior : Bool := false) : LocalTax :=
  let t : LocalTax := if prior then { lfw4100P0 with key := "propertyTax2025" } else lfw4100P0
  if !residentialBucharest g it then t else
  let oldYear := prior || g.year == 2025
  let r : LocalRateDecl :=
    { municipality := it.region
      num := 1
      den := 10
      source := (if oldYear then "HCGMB356/20.12.2024 art.1, annex1 point1.2" else "HCGMB514/23.12.2025 art.1, annex1 point1.2")
      date := (if oldYear then "2025-01-01" else "2026-01-01") }
  { t with byRegion := [r] }

def residentialCouncilRateValid (r : LocalRateDecl) : Bool :=
  r.num * 10 == r.den && (match RoPlace.ofName r.municipality with | .unstated | .bucharest => true | .other _ => false)

def residentialCalculation (g : CanonGlobal) (it : LocalItem) : Except String (Option Charge) := do
  let j := it.record
  let municipal := residentialBucharest g it
  let country := (TaxKernel.K.«country».str j).toUpper
  if country != "" && country != "RO" then return none
  if municipal then
    for key in ["roFinancialLeasing", "roPublicPropertyUse", "roPropertySpecialRelief", "roUnfinishedConstruction", "roMixedUse"] do
      let special ← match j.getObjVal? key with
        | .error _ => .ok false
        | .ok (.bool b) => .ok b
        | .ok _ => .error s!"{key} must be a boolean for the ordinary municipal route"
      if special then throw "special tenure, relief, mixed use or construction status: ordinary municipal rate is not computed"
  if TaxKernel.K.«roFinancialLeasing».bool j || TaxKernel.K.«roPublicPropertyUse».bool j ||
      TaxKernel.K.«roPropertySpecialRelief».bool j || TaxKernel.K.«roUnfinishedConstruction».bool j then
    throw "special tenure, relief or construction-status case: ordinary residential ownership is not computed"
  let owned ← match j.getObjVal? TaxKernel.K.«roOwnedPreviousDec31».name with
    | .error _ => .ok true
    | .ok (.bool b) => .ok b
    | .ok _ => .error "roOwnedPreviousDec31 must be a boolean dated ownership fact"
  if !owned then return none
  if g.entity == .company then throw "art.457 is the natural-person residential route; company buildings need a separate rule"
  let residential ← match j.getObjVal? TaxKernel.K.«roResidential».name with
    | .error _ => .ok (TaxKernel.K.«kind».str j == "home")
    | .ok (.bool b) => .ok b
    | .ok _ => .error "roResidential must be a boolean classification fact"
  if !residential || TaxKernel.K.«roMixedUse».bool j then
    throw "residential classification not established; mixed/nonresidential property is not computed by art.457"
  if !hvWholeOwnership j then throw "joint or partial ownership: statutory allocation is not computed"
  let value ← match hvNat? j "assessed" with
    | some v => .ok v
    | none => .error "assessed must supply the current-year art.457 taxable value as a nonnegative integer in RON; market value is not a substitute"
  let item : LocalItem := { it with base := value, relieved := value, missing := none }
  let tax := residentialCouncilTax g item
  let (r, how) ← match tax.resolve g item with
    | .rate r how => .ok (r, how)
    | .outOfRange _ _ => .error "localRates.propertyTax is outside the art.457 statutory rate range"
    | .unknown why => .error why
  if municipal && !residentialCouncilRateValid r then
    throw "supplied rate or municipality conflicts with the published ordinary Bucharest rate"
  if g.year == 2026 then
    let priorTax := residentialCouncilTax g item true
    let prior ← match priorTax.resolve g item with
      | .rate r _ => .ok r
      | _ => .error "2026 requires localRates.propertyTax2025 for the same property/municipality to check art.457(1^1)"
    if municipal && !residentialCouncilRateValid prior then
      throw "supplied2025 rate or municipality conflicts with the published ordinary Bucharest rate"
    if !municipal && (match RoPlace.ofName r.municipality, RoPlace.ofName prior.municipality with
        | .unstated, _ | _, .unstated => false
        | a, b => a != b) then
      throw "current and 2025 local-rate municipalities differ"
    if r.num * prior.den < prior.num * r.den then
      throw "2026 local rate is below the supplied 2025 rate; art.457(1^1) prohibits this rate"
  if (value * r.num) % (r.den * 100) != 0 && (lfw4100P0.items g).length != 1 then
    throw "fractional multi-property claim aggregation is not computed"
  return some (charge lfw4100P0.oecd lfw4100P0.name value id (fun _ => residentialRoundedTax (value * r.num) (r.den * 100))
    (event := it.event) (level := lfw4100P0.level)
    (statute := lfw4100P0.statute ++ "; HG1/2016 TitleIX point11(n): single-property principal rounds fractions below50bani down and50bani or more up; art.455(1),461(1): Romanian situs and previous31December ownership; supplied statutory assessment" ++
      (if g.year == 2026 then (if municipal then "; art.457(1^1): current rate equals the published2025 Bucharest rate" else "; art.457(1^1): current rate not below supplied2025rate") else "") ++ "; " ++ r.note lfw4100P0.unit how))

/- Code460(1),(5),(6),(10), both2025/2026; HCGMB356/2024 and514/2025 art.1/annex1 point1.3:
"clădirile rezidenţiale ... persoanele juridice", "0,2%" read separately in each council decision.
Full source/version/hash and flag conditions: owners/RO/COMPANY_RESIDENTIAL_REVIEW.md. -/
def companyResidentialSelected (g : CanonGlobal) (it : LocalItem) : Bool :=
  g.entity == .company && (g.year == 2025 || g.year == 2026) &&
    TaxKernel.K.«roCompanyBuildingValuationCurrent».bool it.record

def companyResidentialCalculation (g : CanonGlobal) (it : LocalItem) : Except String (Option Charge) := do
  let j := it.record
  let country := (TaxKernel.K.«country».str j).toUpper
  if country != "" && country != "RO" then return none
  if !residentialBucharest g it then
    throw "company residential rate requires explicit Bucharest asset region; other municipal decisions are not computed"
  for key in ["roFinancialLeasing", "roPublicPropertyUse", "roPropertySpecialRelief", "roUnfinishedConstruction", "roMixedUse"] do
    let special ← match j.getObjVal? key with
      | .error _ => .ok false
      | .ok (.bool b) => .ok b
      | .ok _ => .error s!"{key} must be a boolean for the ordinary company residential route"
    if special then throw "special tenure, relief, mixed use or construction status: ordinary company residential tax is not computed"
  let owned ← match j.getObjVal? TaxKernel.K.«roOwnedPreviousDec31».name with
    | .error _ => .ok true
    | .ok (.bool b) => .ok b
    | .ok _ => .error "roOwnedPreviousDec31 must be a boolean dated ownership fact"
  if !owned then return none
  let residential ← match j.getObjVal? TaxKernel.K.«roResidential».name with
    | .error _ => .ok (TaxKernel.K.«kind».str j == "home")
    | .ok (.bool b) => .ok b
    | .ok _ => .error "roResidential must be a boolean classification fact"
  if !residential then throw "company residential classification is not established; other building classes are not computed"
  if !hvWholeOwnership j then throw "joint or partial company ownership: statutory allocation is not computed"
  let value ← match hvNat? j "assessed" with
    | some v => .ok v
    | none => .error "assessed must supply the applicable art.460(5) taxable value as a nonnegative integer in RON; market value is not a substitute"
  let published : LocalRateDecl :=
    { municipality := it.region
      num := 1
      den := 5
      source := (if g.year == 2025 then "HCGMB356/20.12.2024 art.1, annex1 point1.3" else "HCGMB514/23.12.2025 art.1, annex1 point1.3")
      date := (if g.year == 2025 then "2025-01-01" else "2026-01-01") }
  let tax : LocalTax := { lfw4100P0 with byRegion := [published] }
  let item : LocalItem := { it with base := value, relieved := value, missing := none }
  let (r, how) ← match tax.resolve g item with
    | .rate r how => .ok (r, how)
    | .outOfRange _ _ => .error "localRates.propertyTax is outside the art.460(1) residential rate range"
    | .unknown why => .error why
  if r.num * 5 != r.den || (match RoPlace.ofName r.municipality with | .other _ => true | _ => false) then
    throw "supplied rate or municipality conflicts with the published ordinary Bucharest company residential rate"
  if (value * r.num) % (r.den * 100) != 0 && (lfw4100P0.items g).length != 1 then
    throw "fractional multi-property company claim aggregation is not computed"
  return some (charge tax.oecd tax.name value id (fun _ => residentialRoundedTax (value * r.num) (r.den * 100))
    (event := it.event) (level := tax.level)
    (statute := "Codul fiscal art.455(1),(3),460(1),(5),(6),(10),461(1): ordinary company residential ownership; supplied applicable statutory assessment and explicit current valuation status; " ++
      published.source ++ "; HG1/2016 TitleIX point11(n): single-property principal rounds exact halves up; " ++ r.note tax.unit how))

def residentialResult (g : CanonGlobal) (it : LocalItem) : Except String (Option Charge) :=
  if companyResidentialSelected g it then companyResidentialCalculation g it else residentialCalculation g it

def residentialCharges (g : CanonGlobal) : List Charge :=
  (lfw4100P0.items g).filterMap fun it =>
    match residentialResult g it with
    | .ok result => result
    | .error _ => none

def residentialNotes (g : CanonGlobal) : List String :=
  (if (lfw4100P0.items g).isEmpty then [] else
    [if (lfw4100P0.items g).any (companyResidentialSelected g) then
      "4100 company residential local tax: roCompanyBuildingValuationCurrent=true explicitly states that the supplied art.460(5) assessment satisfies the five-year update and timely filing requirements of art.460(6). Only explicit Bucharest region and ordinary full residential ownership are computed, using the separately published 0.2% rates for 2025/2026. Stale valuations, notification-dependent rates, special tenure, relief, individual additional assessments, mixed use, partial ownership, other municipalities, bonuses and fractional multi-property claims remain unpriced. Romanian situs and prior 31 December ownership are assumed unless contrary facts are supplied. Company profit is separately supplied; no expense deduction is inferred."
     else if (lfw4100P0.items g).any (residentialBucharest g) then
      "4100 residential local tax: asset region explicitly identifies Bucharest; HCGMB356/2024 and514/2025 supply the ordinary0.1% rate separately for2025/2026 and the2026 prior-rate comparison. Supplied rates must agree with those declarations. Other municipalities still require applicable localRates.propertyTax and, in2026,propertyTax2025. Current-year statutory assessed value is required; market value is not a substitute. Ordinary full personal ownership, Romanian situs and previous31December ownership are assumed unless contrary facts are stated. Special tenure, relief, mixed use, unfinished construction, additional quotas, individual increased assessments, bonuses and fractional multi-property claims are not computed. Single-property principal uses HG1/2016 TitleIX11(n) rounding."
     else "4100 residential local tax: ordinary full personal ownership, Romanian situs and previous31December ownership are assumed unless contrary facts are stated. home supplies residential classification; realEstate requires roResidential. assessed must be the applicable statutory value for the case year; localRates.propertyTax must be the applicable municipality rate. In2026 localRates.propertyTax2025 supplies the comparable prior rate. Municipal valuation, construction status, reliefs, joint ownership, special tenure, quotas, bonuses and multi-property fractional claim aggregation are not derived. Single-property ordinary principal tax is rounded under HG1/2016 TitleIX point11(n), with50bani rounded up. No municipality rate is certified by the model."])
  ++ (lfw4100P0.items g).filterMap (fun it =>
    match residentialResult g it with
    | .ok _ => none
    | .error why => some s!"4100 residential {it.event}: {why} (not computed; grade C)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4100 Impozit pe clădiri rezidențiale (local rate input, framework pass)", covers := [.propertyRecurrent],
     run := fun args g prev =>
       residentialCharges g },
   hvF]

def absent : List Absent :=
  [{ oecd := .transactions, why := "property transfer tax: none; notary fees only" }]

def notes : List String := ["RO 4100 local-tax framework pass: Impozit pe clădiri rezidențiale (framework (local rate input), B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  hvNotes g ++
  residentialNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.1,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).map (·.due)) == [250]
#guard (lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.5,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).isEmpty && (lfw4100P0.unknown (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}],\"localRates\":{\"propertyTax\":{\"rate\":0.5,\"source\":\"worked case (example rate, not a decision)\",\"date\":\"2025-01-01\",\"municipality\":\"(case input)\"}}}")).length == 1
#guard (lfw4100P0.charges (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":300000,\"assessed\":250000}]}")).isEmpty

-- 2025 fix guards (builder 5): 0,3 % above 2 500 000 lei and 375 000 lei
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hvBuilding 3000000 == 1500
#guard hvBuilding 2500000 == 0
#guard hvCar 500000 == 375
#guard hvCar 375000 == 0
#guard ((hvF.run [] (lfwG "{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"assets\":[{\"kind\":\"home\",\"value\":3000000,\"assessed\":3000000}]}") []).map (·.due)) == [1500]

end RoGlobal.Property

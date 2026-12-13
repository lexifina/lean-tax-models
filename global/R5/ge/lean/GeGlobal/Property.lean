import TaxKernel.Global
import R5Common
import GeGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Georgia 2025: property tax of natural persons on buildings (4100)

Tax Code of Georgia, official English consolidation on matsne.gov.ge (document 1043717, publication 99), read from the
an archived copy of 21/12/2025 (`law/matsne_1043717_en_art200-206.txt`):
* art. 201(1)(c.a): a natural person pays property tax on any real estate (incl. unfinished construction, buildings or
  their parts), yachts, helicopters and airplanes owned.
* art. 202(5): "The annual tax rate on taxable property of a natural person shall be differentiated according to income
  earned by the taxpayer's family during the tax year": (a) family income up to GEL 100 000: at least 0.05 % but not
  more than 0.2 % of the market value at the end of the tax year; (b) GEL 100 000 and more: at least 0.8 % but not more
  than 1 %. (6)-(7): family income = all income incl. gross salary, economic activity, other income.
* art. 206(1)(a): exempt "a natural person's taxable property (except land) if the person's family income received during
  the year preceding the tax year does not exceed GEL 40 000".
The rate inside each band is set by the municipality (local council decision): the statutory maximum (0.2 % / 1 %) is
used, the municipal decisions are not read. Family income is the household's income of the year (the exemption looks at
the preceding year: taken equal). Assets: `home` and `realEstate` at market value; land (art. 203-204, per-hectare and
per-m² rates) and enterprises' property (art. 202(1): up to 1 % of average net book value) are not computed.
**Grade B** (statute read; municipal rate and prior-year income assumptions).

Pass 3h: land tax (property tax on land), art. 203 (payer: the possessor of land on 1 April), art. 204(2): non-agricultural
land "the basic tax rate shall be fixed at GEL 0.24 per m2 of land per year", multiplied by a territorial coefficient set
by the local council, "not exceed 1.5": taken at the maximum, GEL 0.36 per m². The art. 206(1)(a) income exemption
excludes land ("except land"). Agricultural land (art. 204(1): GEL per ha by municipality and land category) is not
computed. Input: land asset `"areaM2"`. Same an archived copy (`law/matsne_1043717_en_art200-206.txt`).
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

/-- Tax Code art. 202(6)-(7): family income for property-tax threshold/band:
includes all income (gross wages, self-employment, pensions, investment/other incomes, non-exempt disposal gains)
plus 25 % of small-business gross revenue (art. 202(6)(დ.ა)) or net profit of ordinary businessRevenue (art. 202(6)(ა));
excludes gains on a residential dwelling owned > 2 years (art. 202(7)(ა.ბ)). -/
def businessFamilyInc (hRaw : Lean.Json) : Int :=
  isum ((TaxKernel.K.«adults».arr hRaw).toList.map fun a =>
    let rev := pos (TaxKernel.K.«businessRevenue».int a)
    if rev == 0 then 0
    else if TaxKernel.K.«simplifiedRegime».bool a false && rev ≤ 500000 then divR .down (rev * 2500) BP
    else pos (rev - pos (TaxKernel.K.«businessCosts».int a)))

/-- True when a natural person is explicitly marked non-resident (`resident: false` or `taxResident: false`).
Under Tax Code art. 202(7)(ბ), family income of a non-resident Georgian citizen is determined solely by Georgian-source income. -/
def isNonResidentNp (g : CanonGlobal) : Bool :=
  !TaxKernel.K.«resident».bool g.raw true || !TaxKernel.K.«resident».bool g.household.raw true ||
  !TaxKernel.K.«taxResident».bool g.raw true || !TaxKernel.K.«taxResident».bool g.household.raw true

def disposalFamilyInc (g : CanonGlobal) (nonRes : Bool := false) : Int :=
  let rawDs := (TaxKernel.K.«disposals».arr g.raw).toList
  isum (g.disposals.zipIdx.map fun (d, i) =>
    if nonRes && TaxKernel.K.«foreign».bool (rawDs.getD i Lean.Json.null) false then 0
    else if (d.kind == .home || d.mainHome) && disposalHeldOver g d i 24 then 0
    else pos d.gain)

/-- Tax Code art. 202(6)-(7): optional household-concept incomes and benefits included in family income without
regard to PIT exemptions (art. 202(6)); excludes employer company-car benefit (art. 202(7)(ა.ვ)), intra-family
child wages already inside parent's selfEmployment (`childEmployedByParent`), and `wagesForWorkAbroad` for non-residents (art. 202(7)(ბ)). -/
def conceptFamilyInc (hRaw : Lean.Json) (nonRes : Bool := false) : Int :=
  isum ((TaxKernel.K.«adults».arr hRaw).toList.map fun a =>
    pos (TaxKernel.K.«farmIncome».int a) + pos (TaxKernel.K.«terminationPayment».int a)
      + pos (TaxKernel.K.«employerHousingValue».int a) + pos (TaxKernel.K.«employeeShareBenefit».int a)
      + pos (TaxKernel.K.«employerPensionContribution».int a)
      + pos (TaxKernel.K.«retirementLumpSum».int a) + (if nonRes then 0 else pos (TaxKernel.K.«wagesForWorkAbroad».int a)))
  + isum ((TaxKernel.K.«children».arr hRaw).toList.map fun c =>
    (if TaxKernel.K.«childEmployedByParent».bool c false then 0 else pos (TaxKernel.K.«childEarnings».int c))
      + pos (TaxKernel.K.«childInvestmentIncome».int c))

/-- Tax Code art. 202(6)(ბ), 202(7)(ა.ა), (ა.ე), (ბ): gifts and inheritances from non-family members (`unrelated`) are
included in family income unless exempt (`estateTaxExempt`) or foreign for a non-resident; family transfers excluded. -/
def transferFamilyInc (g : CanonGlobal) (nonRes : Bool := false) : Int :=
  let rawTs := (TaxKernel.K.«transfers».arr g.raw).toList
  isum (g.transfers.zipIdx.map fun (t, i) =>
    let tJ := rawTs.getD i Lean.Json.null
    if t.relation == .unrelated && !TaxKernel.K.«estateTaxExempt».bool tJ false && !(nonRes && TaxKernel.K.«foreign».bool tJ false) then
      pos t.statutoryValue
    else 0)

/-- Tax Code art. 202(6)(ბ): natural-person gambling winnings (regardless of PIT exemptions) and operator GGR
included in family income. -/
def gamblingFamilyInc (g : CanonGlobal) : Int :=
  isum ((TaxKernel.K.«gambling».arr g.raw).toList.map fun j =>
    if TaxKernel.K.«role».str j == "operator" then pos (pos (TaxKernel.K.«stakes».int j) - pos (TaxKernel.K.«winnings».int j))
    else pos (TaxKernel.K.«winnings».int j))

def familyIncome (g : CanonGlobal) : Int :=
  let h := g.household
  let nonRes := isNonResidentNp g
  isum (h.adults.map fun a => a.wages + a.selfEmployment + a.pension)
    + h.interest + h.dividends + h.rentalIncome + h.capitalGains
    + isum ((g.incomes.filter fun inc => !(nonRes && inc.foreign)).map (·.amount))
    + businessFamilyInc h.raw
    + conceptFamilyInc h.raw nonRes
    + disposalFamilyInc g nonRes
    + transferFamilyInc g nonRes
    + gamblingFamilyInc g

/-- art. 202(5) band maximum (bp) by family income; 0 when exempt under art. 206(1)(a). -/
def propRateBp (income : Int) : Int :=
  if income ≤ 40000 then 0 else if income < 100000 then 20 else 100

def propTax (income value : Int) : Int := divR .down (pos value * propRateBp income) BP

/-- art. 202(9): months owned during the tax year (0..12, default 12 when absent). -/
def assetMonthsOf (g : CanonGlobal) (i : Nat) : Nat :=
  let m := intField ((TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null) "months" 12
  (min 12 (max 0 m)).toNat

/-- art. 202(9): prorate annual property tax by months owned / 12 (identical to full-year tax when months == 12). -/
def prorateMonths (annual : Int) (months : Nat) : Int :=
  if months == 12 then annual else divR .down (annual * (months : Int)) 12

/-- art. 204(2): GEL 0.24 per m² × coefficient 1.5 (maximum), in tetri then down to GEL. -/
def landTaxM2 (area : Int) : Int := divR .down (pos area * 36) 100

/-- True when `assets[i]` is explicitly situated outside Georgia (`foreign: true` or `situs` ≠ `"GE"`).
Georgian property tax (arts. 201-204) is a local municipal tax levied on property/land located in Georgia. -/
def isForeignJson (j : Lean.Json) : Bool :=
  let s := TaxKernel.K.«situs».str j
  TaxKernel.K.«foreign».bool j false || (s != "" && s != "GE")

def isForeignAsset (g : CanonGlobal) (i : Nat) : Bool :=
  isForeignJson ((TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null)

def landAreaOf (g : CanonGlobal) (i : Nat) : Int := intField ((TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null) "areaM2"

/-- Tax Code art. 206(1)(ჩ) (`z`, unchanged in 2025 and 2026): property within a Free Industrial Zone is exempt
from property tax (including land). -/
def isFizCo (g : CanonGlobal) : Bool := g.company.flags.contains "fiz"

/-- Tax Code art. 206(1)(ჰ³) (`gg3`, unchanged in 2025 and 2026): HS heading 8903 (yachts/cutters/pleasure boats)
exempt from property tax for all taxpayers. -/
def isExemptBoatJson (j : Lean.Json) : Bool :=
  TaxKernel.K.«kind».str j == "boat" || TaxKernel.K.«vehicleKind».str j == "boat"

def isExemptBoatAsset (g : CanonGlobal) (i : Nat) : Bool :=
  isExemptBoatJson ((TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null)

def landCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company && isFizCo g then [] else
  (g.assets.zipIdx.filter fun (a, i) => a.kind == .land && !isForeignAsset g i && landAreaOf g i > 0).map fun (_, i) =>
    charge .propertyRecurrent "ქონების გადასახადი მიწაზე (land tax)" (landAreaOf g i) pos landTaxM2 (event := s!"land {i + 1}")
      (level := .local) (statute := "Tax Code art. 203, 204(2) (GEL 0.24 per m² × territorial coefficient, maximum 1.5)")

/-- Tax Code art. 201(1)(ა), 202(1) (identical in 2025 and 2026): enterprise fixed assets (buildings, business assets,
vehicles) taxed at up to 1 % of average annual net book value (no natural-person income threshold). -/
def enterpriseAssetKind (k : AssetKind) : Bool :=
  k == .home || k == .realEstate || k == .business || k == .vehicle

def enterprisePropTax (value : Int) : Int := divR .down (pos value * 100) BP

/-- Tax Code art. 202(3¹) (identical in 2025 and 2026): leasing company leased-out taxable property taxed at
maximum 0.6 % (`60 bp`) of initial book value, vs 1 % (`100 bp`) for ordinary enterprises (art. 202(1)). -/
def isLeasingCo (g : CanonGlobal) : Bool :=
  g.company.flags.contains "leasing" || TaxKernel.K.«sector».str (g.raw.getObjValD TaxKernel.K.«company».name) == "leasing"

def enterprisePropRateBp (g : CanonGlobal) : Int :=
  if isLeasingCo g then 60 else 100

def enterprisePropTaxFor (g : CanonGlobal) (value : Int) : Int :=
  divR .down (pos value * enterprisePropRateBp g) BP

def enterprisePropStatute (g : CanonGlobal) (m : Nat) : String :=
  if isLeasingCo g then
    s!"Tax Code art. 201(1)(ა), 202(3¹) (leasing company leased-out property, maximum 0.6 % of initial book value), 205(8) ({m}/12); 2025 and 2026"
  else
    s!"Tax Code art. 201(1)(ა), 202(1) (enterprise taxable fixed assets, maximum 1 % of average annual net book value), 205(8) ({m}/12); 2025 and 2026"

def companyVehicleCharges (g : CanonGlobal) : List Charge :=
  if isFizCo g then [] else
  let vs := (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  (vs.zipIdx.filter fun (j, _) => !isForeignJson j && !isExemptBoatJson j && TaxKernel.K.«value».int j (-1) > 0).map fun (j, k) =>
    let v := TaxKernel.K.«value».int j 0
    let m := (min 12 (max 0 (TaxKernel.K.«months».int j 12))).toNat
    charge .propertyRecurrent "ქონების გადასახადი (საწარმო)" v pos (fun x => prorateMonths (enterprisePropTaxFor g x) m)
      (event := s!"company vehicle {k + 1}")
      (level := .local)
      (statute := enterprisePropStatute g m)

def enterprisePropertyCharges (g : CanonGlobal) : List Charge :=
  if isFizCo g then [] else
  ((g.assets.zipIdx.filter fun (a, i) => enterpriseAssetKind a.kind && !isForeignAsset g i && !isExemptBoatAsset g i && a.value > 0).map fun (a, i) =>
    let m := assetMonthsOf g i
    charge .propertyRecurrent "ქონების გადასახადი (საწარმო)" a.value pos (fun v => prorateMonths (enterprisePropTaxFor g v) m) (event := s!"property {i + 1}")
      (level := .local)
      (statute := enterprisePropStatute g m))
  ++ companyVehicleCharges g

def property : Family :=
  { name := "4100 ქონების გადასახადი (property tax)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then enterprisePropertyCharges g ++ landCharges g else
      let y := familyIncome g
      ((g.assets.zipIdx.filter fun (a, i) => !isForeignAsset g i && (a.kind == .home || a.kind == .realEstate || a.kind == .business)).map fun (a, i) =>
        let m := assetMonthsOf g i
        charge .propertyRecurrent "ქონების გადასახადი" a.value pos (fun v => prorateMonths (propTax y v) m) (event := s!"property {i + 1}")
          (statute := s!"Tax Code art. 201(1)(c.a)/(c.c), 202(5) (maximum {propRateBp y} bp), 202(9) ({m}/12), 206(1)(a) (exempt to GEL 40 000)"))
      ++ landCharges g }

def propertyUnsupported (g : CanonGlobal) : List String :=
  let hasCoVeh := (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList.any (fun j => !isForeignJson j && !isExemptBoatJson j && TaxKernel.K.«value».int j (-1) > 0)
  let hasDomEnt := g.assets.zipIdx.any (fun (a, i) => !isForeignAsset g i && !isExemptBoatAsset g i && enterpriseAssetKind a.kind && a.value > 0) || hasCoVeh
  let hasDomNp := g.assets.zipIdx.any (fun (a, i) => !isForeignAsset g i && (a.kind == .home || a.kind == .realEstate || a.kind == .business))
  let hasDomLand := g.assets.zipIdx.any (fun (a, i) => !isForeignAsset g i && a.kind == .land)
  (if g.entity == .company && isFizCo g then
    if hasDomEnt || hasDomLand then
      ["FIZ property tax exemption (art. 206(1)(ჩ)): assumes property is located in the Free Industrial Zone and not leased out (art. 206(2))"]
    else []
   else if g.entity == .company && hasDomEnt then
    if isLeasingCo g then
      ["enterprise property tax (art. 201(1)(ა), 202(3¹)): leasing-company rate taken at 0.6 % maximum on initial book value"]
    else
      ["enterprise property tax (art. 201(1)(ა), 202(1)): municipal rate taken at 1 % maximum on asset value as average annual net book value; pre-2005 real-estate revaluation multipliers (art. 202(1)(ა)-(დ)) not separately adjusted"]
   else if g.entity == .company && g.company.assets > 0 && g.assets.isEmpty then
    ["enterprise property tax (art. 202(1): up to 1 % of average net book value of fixed assets): supply taxable fixed assets in assets[] (company.assets balance-sheet total includes non-taxable assets)"]
   else [])
  ++ (if g.entity != .company && hasDomNp then
    ["property tax: municipal rate taken at the art. 202(5) maximum (0.2 % / 1 %); the exemption test uses this year's family income"] else [])
  ++ (if hasDomLand && !(g.entity == .company && isFizCo g) then ["land tax: non-agricultural land at the maximum coefficient (GEL 0.36 per m²) when areaM2 is given; agricultural land (art. 204(1)) not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propTax 40000 800000 == 0
#guard propTax 60000 800000 == 1600
#guard propTax 120000 800000 == 8000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTaxM2 600 == 216
#guard enterprisePropTax 500000 == 5000

-- provenance: statute (Tax Code art. 205(8): months/12 share of the annual tax; floor(123457*7/12)=72016)
#guard prorateMonths 123457 7 == 72016
-- provenance: statute (art. 202(3¹): leasing company 0.6 %; floor(1234567*60/10000)=7407; art. 202(1): 1 %, 12345)
#guard enterprisePropTaxFor { id := "t", year := 2026, entity := .company, household := { id := "t", year := 2026 }, company := { flags := ["leasing"] } } 1234567 == 7407
#guard enterprisePropTaxFor { id := "t", year := 2026, entity := .company, household := { id := "t", year := 2026 } } 1234567 == 12345
-- provenance: statute (art. 202(6)(დ.ა), law/ge_gitlaw_3591_art202_20261212.txt: simplified-regime business income 25 % of revenue up to GEL 500,000; floor(123457*2500/10000)=30864; 500000 -> 125000; 500001 - 1 costs -> 500000)
#guard (match Lean.Json.parse "{\"adults\":[{\"businessRevenue\":123457,\"simplifiedRegime\":true}]}" with | .ok j => businessFamilyInc j | .error _ => -1) == 30864
#guard (match Lean.Json.parse "{\"adults\":[{\"businessRevenue\":500000,\"simplifiedRegime\":true,\"businessCosts\":1}]}" with | .ok j => businessFamilyInc j | .error _ => -1) == 125000
#guard (match Lean.Json.parse "{\"adults\":[{\"businessRevenue\":500001,\"simplifiedRegime\":true,\"businessCosts\":1}]}" with | .ok j => businessFamilyInc j | .error _ => -1) == 500000

end GeGlobal

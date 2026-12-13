import KzGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead
import KzGlobal.FamilyIds

/-!
# Kazakhstan 2026: oil MET, excess profit tax, ст. 337 п. 2 подп. 13), PE net-income tax, bulk-wine excise, environmental fee

Model fixes by (30 Nov 2026) for the tax-code search's KZ rows of `modelfix/REQUESTS.tsv`. Tax year
2026 only: wired into `KzGlobal.Y2026.plan` (`Y2026/Model.lean`); the 2025 model is unchanged.

Source: Налоговый кодекс Республики Казахстан of 18 July 2025 No. 214-VIII, in force 1 January 2026
(adilet.zan.kz/rus/docs/K2500000214, Russian text; held copy `global/y2026/workB/fetch/kz/tc2025.html.txt`,
read 30 Nov 2026). МРП 2026 = 4 325 тенге (Budget Law 2026 art. 7).

## Rules
* **НДПИ на нефть (5120; OECD lists KZ MET under 5120)**, ст. 774-778. Object: the physical volume of hydrocarbons
  extracted (ст. 774 п. 1). Base: its value (ст. 775): oil sold to a Kazakh refinery at the refinery's actual purchase
  price (ст. 776 п. 1 подп. 1)); oil tolled at a Kazakh refinery or used for own production needs at the production
  cost of extraction "увеличенной на 20 процентов" (подп. 2)); oil handed over in kind for MET, rent tax, royalty or the
  PSA share at the Government's transfer price (подп. 3)); commodity hydrocarbons at the world price (п. 2).
  Rate, ст. 778 п. 1 подп. 1) "с 1 января 2026 года по 31 декабря 2026 года включительно", by annual production: to
  250 000 t 5 %, to 500 000 t 7 %, to 1 000 000 t 8 %, to 2 000 000 t 9 %, to 3 000 000 t 10 %, to 4 000 000 t 11 %,
  to 5 000 000 t 12 %, to 7 000 000 t 13 %, to 10 000 000 t 15 %, "свыше 10 000 000 тонн" 18 %; one rate for the
  contract's planned annual production applied to the whole base (ст. 777 п. 2). For oil sold or handed over on the
  domestic market (incl. in kind) or used for own production needs (ст. 774 п. 2 подп. 1)-4)) "к установленным
  ставкам применяется понижающий коэффициент 0,5" (ст. 778 п. 1, after the 2026 table). The 2027 volume x price table
  (п. 1 подп. 2), rows 9-10) and its "выравнивающий коэффициент" apply from 1 January 2027, not in 2026.
  ст. 778 п. 2: low-profitability fields pay a Government rate (input `metOilRateBp`). Raw gas (ст. 774 п. 2 подп.
  5)-8)) is not modelled (noted); ст. 774 п. 6 exempts raw gas reinjected for oil recovery.
* **Налог на сверхприбыль (1200)**, ст. 798-808, per subsoil-use contract. Object (ст. 800): the part of net income
  above 25 % of the EPT deductions. Net income (ст. 801): EPT taxable income minus the contract's CIT (ст. 805), and
  for a non-resident's PE minus its net-income tax (ст. 801 п. 2, 806). EPT taxable income (ст. 802 п. 1): gross
  annual income (ст. 803) minus EPT deductions (ст. 804) "с учетом уменьшения на суммы ... статьей 337"; the excess of
  deductions over gross income of earlier years is carried forward (п. 2). Sliding scale (ст. 807, 808): net income up
  to 25 % of the deductions 0; 25-30 % 10 %; 30-40 % 20 %; 40-50 % 30 %; 50-60 % 40 %; 60-70 % 50 %; above 70 % 60 %.
  Level 7's limit is the net income above 70 % of the deductions (ст. 807 п. 2 подп. 2)); the ст. 808 table cites it as
  "подпунктом 2) пункта 2 статьи 761" (the 2017 Code's number) and is read as ст. 807 п. 2 подп. 2). Not payers (ст.
  799 п. 2): the PSA contracts of ст. 755 п. 1, solid-mineral, groundwater, therapeutic-mud and underground-structure
  contracts: the input `eptPayer` / `eptGrossIncome` states that the contract is subject.
* **ст. 337 п. 2 подп. 13)** (in force throughout 2026: ст. 848 п. 2 подп. 1) "до 1 января 2027 года", подп. 3) "до 1
  января 2029 года"): taxable income is reduced by "вознаграждение по договору банковского вклада, полученное
  организацией устойчивости, 100 процентов голосующих акций которой принадлежат Национальному Банку, в рамках
  программы рефинансирования ипотечных жилищных займов". Order (ст. 345 п. 2): taxable income (ст. 236) minus the ст.
  337 reductions minus losses carried forward (ст. 339-344); the reduction cannot create a loss.
* **КПН на чистый доход постоянного учреждения (1200)**, ст. 357 п. 1 подп. 4), ст. 689 п. 1: 15 % of the net income
  = taxable income after the reductions and losses minus the CIT computed on it. A treaty rate is an input.
* **Акциз на вино наливом (виноматериал) (5121)**, ст. 537 п. 6 подп. 1) row 10 "Вино наливом (виноматериал) (кроме
  реализуемого или используемого для производства этилового спирта и алкогольной продукции) 187 теңге /литр"; row 11
  (for making ethyl alcohol and alcoholic products) "1 теңге /литр".
* **Плата за негативное воздействие на окружающую среду (5200; OECD: KZ "Emissions into the environment", 5220)**,
  ст. 636-640: object the actual emissions and discharges within the permit norms (ст. 638); rates in МРП per tonne
  (ст. 639 п. 1): stationary-source air emissions ст. 639 п. 2 (Category I other than life-support objects in
  2026-2027, Categories II and III) and п. 4 (life-support Category I objects; the same figures); wastewater
  discharges п. 7 and п. 9 (the same figures). Coefficients (ст. 640): 0 within the norms of a complex environmental
  permit (п. 2); 2026-2027 (п. 3): for the 50 largest Category I emitters, natural-monopoly utilities and power
  producers 0,6 (п. 4 rates) and 0,86 (п. 9 rates), other payers 2 (п. 2, 5, 7, 10, 13 rates); for other objects,
  natural-monopoly utilities and power producers 0,3 (п. 4) and 0,43 (п. 9); otherwise 1. Not modelled (noted): flares
  (п. 5), mobile sources (п. 6), waste burial (п. 10-12), sulphur (п. 13), radioactive waste (ст. 640 п. 7).

* **НДС при электронной торговле иностранной компании физическим лицам (5111)**, ст. 826-827: the foreign company
  computes VAT "путем применения ставки налога, установленной пунктом 1 статьи 503" (16 %) to the value of goods and
  services sold electronically to individuals (ст. 827 п. 1), whatever the domestic rate of the good (medicines 5 %
  domestically, ст. 503 п. 2). Not computed (ст. 826 п. 4): 1) the part above the customs value or weight norm on which
  customs duties and taxes were paid as the combined customs payment; 2) where the value "включена в размер облагаемого
  импорта, определяемый в соответствии со статьей 509 ... и не подлежит возврату в соответствии с главой 51". As
  written, п. 4 подп. 2) covers only imports taxed under ст. 509 (EAEU import VAT by offset, Chapter 51); import VAT
  paid under Chapter 52 (ст. 518) does not meet it (the 2017 Code's art. 779 п. 4 подп. 2) cited the import rules), so
  the model charges ст. 827 VAT on such goods and notes the import VAT, which the basket does not hold.

* **Налог на имущество юридических лиц (4100)**, ст. 590-592: base the average annual book value of the taxable
  objects (ст. 591 п. 1, 3: one thirteenth of the values on the first day of each month and of the next period); rate
  (ст. 592) 1,5 % (п. 1); 0,5 % for individual entrepreneurs, the simplified-declaration regime and social
  entrepreneurs (п. 2); 0,1 % for the organisations of п. 3 (non-profit organisations, social-sphere organisations,
  organisations of persons with disabilities, libraries, state reservoirs, irrigation works, drinking water, runways
  and airport terminals outside Astana and Almaty, technology parks, the international exhibition organiser), but
  1,5 % on objects leased out except for п. 3 подп. 1)-3), 10) (п. 4); 0 % (п. 5) for the legal persons of "подпунктом
  9) пункта 2 статьи 15" (autonomous educational organisations; the Kazakh text cites a non-existent подп. 19)), SEZ
  participants, investment-agreement holders, the official development assistance operator and SEZ managers.

* **Земельный налог (4100) of legal persons**, ст. 577-579, 582-583: settlement land per m² (ст. 577: column 3, land
  other than the housing fund, e.g. Алматы 28,95, Астана 19,30; column 4, the housing fund, e.g. 0,96; other towns of
  regional significance 85 % and of district significance 75 % of the regional centre's rate); industrial land in a
  settlement at the ст. 577 rates (ст. 579 п. 1); in a settlement, land occupied by aerodromes at the ст. 578 per-hectare
  rates by bonitet and land occupied by airports other than aerodromes at the ст. 577 rates (ст. 579 п. 3, Russian text;
  the Kazakh text cites ст. 578 for both); industrial land outside settlements per hectare by bonitet (ст. 578 п. 1,
  48,25 at 0 points to 5 790 above 100; 47 points reads 2 340,22 as printed); a condominium's land share: dwellings at
  column 4, non-residential premises at column 3 (ст. 583 п. 9, Russian text; the Kazakh text cites column 4 for both);
  the local zoning adjustment of up to 50 % (ст. 582 п. 1, input) and the coefficients 0 and 0,1 (ст. 582 п. 2-3,
  input). Agricultural land (ст. 576) is not modelled.

## Inputs (all in the line's `company` object unless said otherwise; absent = no change to any line)
* `nbkMortgageRefinancingDepositInterest` (KZT): ст. 337 п. 2 подп. 13) deposit interest (the payer is the National
  Bank's stability organisation).
* `nonResidentPe` (bool, or the company flag `nonResidentPe`): the company is a non-resident's permanent establishment;
  `peNetIncomeTaxRateBp` (default 1500): a treaty rate on the PE's net income.
* MET on oil, per contract: either the company object itself or each element of `metOilContracts` (array) with
  `metOilAnnualTonnes` (planned annual production, sets the rate), `metOilCommodityValue` (KZT, world-price value of
  commodity hydrocarbons, ст. 776 п. 2) or `metOilCommodityTonnes` x `metOilWorldPricePerTonne`,
  `metOilRefineryValue` (KZT, ст. 776 п. 1 подп. 1)), `metOilOwnUseCost` (KZT, production cost of tolled and own-use
  oil before the 20 % uplift), `metOilInKindValue` (KZT, ст. 776 п. 1 подп. 3)), `metOilRateBp` (ст. 778 п. 2 rate).
* EPT, per contract: the company object (when `eptPayer` is set, as a bool or company flag, or `eptGrossIncome` is
  given) or each element of `eptContracts`, with `eptGrossIncome` (ст. 803; default the company's turnover or
  `revenue`), `eptDeductions` (ст. 804; default gross income minus profit), `eptReductions337`,
  `eptLossCarryforward` (ст. 802 п. 2), `eptContractCit` (ст. 805; default the company's CIT for the company object,
  20 % of the EPT taxable income for a listed contract), `eptPeNetIncomeTax` (ст. 806; default the PE charge for the
  company object).
* Property tax of a legal person: `propertyTaxBase` (KZT, average annual book value, ст. 591), `propertyTaxCategory`
  (entrepreneur | simplified | socialEntrepreneur | npo | socialSphere | disabledOrg | library | reservoir |
  irrigation | drinkingWater | runway | techPark | expo | autonomousEducation | sez | investmentAgreement | odaOperator |
  sezManager), `propertyLeasedOut` (bool, ст. 592 п. 4).
* Land tax of a legal person: `landPlots` [{`kind` settlement | housing | industrialInSettlement | airport | aerodrome |
  industrialOutside | condoDwelling | condoNonResidential, `areaM2`, `settlement` (Almaty, Shymkent, Astana, Aktau,
  Aktobe, Atyrau, Zhezkazgan, Kokshetau, Karaganda, Konaev, Kostanay, Kyzylorda, Uralsk, UstKamenogorsk, Pavlodar,
  Petropavlovsk, Semey, Taldykorgan, Taraz, Turkestan, AlmatyRegionCity, AlmatyRegionDistrictCity, AkmolaRegionCity,
  AkmolaRegionDistrictCity, otherRegionCity, otherDistrictCity (with `regionalCentre`), Posyolok, Village), `bonitet`
  (per-hectare kinds), `rateAdjustBp` (5000-15000, default 10000), `landTaxCoefficient` (zero | tenth)}].
* Foreign e-commerce: a `consumption` item with `foreignEcom: true` (bought electronically from a foreign company),
  optionally `customsCombinedPaymentPaid: true` (ст. 826 п. 4 подп. 1)), `eaeuImportVatPaid: true` and
  `eaeuImportVatArt509: true` (подп. 2) as written).
* Bulk wine: a `consumption` item, or a `company.sales` item, with `"good": "wineBulk"` (or `"wineMaterial"`),
  `quantity` in thousandths of a litre, and `forAlcoholProduction: true` for row 11.
* Environmental fee: `envEmissions`: [{`medium`: "air" | "water", `pollutant`: key below, `kg`: kilograms (or
  `tonnes`)}], with the company booleans `envTop50`, `envLifeSupport`, `envUtility` (natural monopoly supplying
  communal services or power producer), `envComplexPermit`. Air keys: SOx, NOx, dustAsh, lead, H2S, phenols,
  hydrocarbons, formaldehyde, CO, methane, soot, ironOxides, ammonia, chromium6, copperOxides, benzapyrene (per kg).
  Water keys: nitrites, zinc, copper, BOD, ammonium, oilProducts, nitrates, ironTotal, sulphates, suspendedSolids,
  surfactants, chlorides, aluminium.
-/

namespace KzGlobal.Y2026.Subsoil
open TaxKernel TaxKernel.Global

/-- МРП on 1 January 2026 (Budget Law 2026 art. 7). -/
def mrp26 : Int := 4325

def emptyObj : Lean.Json := Lean.Json.mkObj []

/-- The line's company object (empty when absent). -/
def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => emptyObj

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

/-- A boolean of the company object or one of the company's flags. -/
def flagged (g : CanonGlobal) (k : String) : Bool := boolField (cj g) k || g.company.flags.contains k

/-! ## ст. 337 п. 2 подп. 13) and the PE net-income tax: the 2026 corporate family -/

def refiInterest (g : CanonGlobal) : Int := pos (TaxKernel.K.«nbkMortgageRefinancingDepositInterest».int (cj g))

/-- The company with the ст. 337 п. 2 подп. 13) reduction (taken before losses, ст. 345 п. 2). -/
def company26 (g : CanonGlobal) : Company :=
  if refiInterest g == 0 then g.company
  else { g.company with exemptIncome := g.company.exemptIncome + refiInterest g }

def citStatute26 : String := "Налоговый кодекс 2025 (No. 214-VIII) ст. 357 п. 2: 20 % (general rate, as in 2025)"

def refiStatute : String :=
  "; ст. 337 п. 2 подп. 13) (вознаграждение по договору банковского вклада организации устойчивости Национального Банка по программе рефинансирования ипотечных займов; в силе в 2026: ст. 848 п. 2 подп. 1), 3)): уменьшение налогооблагаемого дохода до переноса убытков (ст. 345 п. 2)"

def isPe (g : CanonGlobal) : Bool := flagged g "nonResidentPe"

def peRateBp (g : CanonGlobal) : Int := TaxKernel.K.«peNetIncomeTaxRateBp».int (cj g) 1500

def peName : String := "КПН на чистый доход постоянного учреждения нерезидента"

/-- ст. 689 п. 1: taxable income after the reductions and losses, minus the CIT on it. -/
def peNetIncome (co : Company) : Int :=
  pos (KzGlobal.Corporate.cit.taxableProfit co - KzGlobal.Corporate.cit.citTax co)

def peCharges (g : CanonGlobal) (co : Company) : List Charge :=
  if !isPe g then [] else
  [charge .cit peName (peNetIncome co) id (fun b => divR .halfUp (peRateBp g * b) BP)
    (statute := "Налоговый кодекс 2025 ст. 357 п. 1 подп. 4), ст. 689 п. 1: 15 % от чистого дохода постоянного учреждения (налогооблагаемый доход после уменьшений и убытков минус КПН с него)"
      ++ (if peRateBp g == 1500 then "" else s!"; treaty rate {peRateBp g} bp (input peNetIncomeTaxRateBp)"))]

/-- The 2026 corporate family: `Y2026.Consumption.corporate` with the ст. 337 п. 2 подп. 13) reduction and the PE
net-income tax (both only on their inputs). -/
def corporate26 : Family :=
  { name := "1200 corporate income tax and withholding", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let co := company26 g
      [KzGlobal.Corporate.cit.citCharge co (if refiInterest g == 0 then citStatute26 else citStatute26 ++ refiStatute)]
      ++ peCharges g co
      ++ g.company.paymentsAbroad.zipIdx.map fun (p, i) => KzGlobal.Y2026.Consumption.whtCharge26 p i }

def corpFamilies : List Family := [corporate26]

/-! ## НДПИ на нефть, ст. 774-778 (2026) -/

/-- ст. 778 п. 1 подп. 1): the rate (bp) for the contract's planned annual production (tonnes). -/
def metRateBp (t : Int) : Int :=
  if t ≤ 250000 then 500 else if t ≤ 500000 then 700 else if t ≤ 1000000 then 800
  else if t ≤ 2000000 then 900 else if t ≤ 3000000 then 1000 else if t ≤ 4000000 then 1100
  else if t ≤ 5000000 then 1200 else if t ≤ 7000000 then 1300 else if t ≤ 10000000 then 1500 else 1800

def metKeys : List String :=
  ["metOilAnnualTonnes", "metOilCommodityValue", "metOilCommodityTonnes", "metOilRefineryValue", "metOilOwnUseCost",
   "metOilInKindValue"]

def hasMet (j : Lean.Json) : Bool := metKeys.any fun k => intField j k != 0

def metContracts (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else
  let xs := (TaxKernel.K.«metOilContracts».arr (cj g)).toList
  if xs.isEmpty then (if hasMet (cj g) then [cj g] else []) else xs

def metName : String := "Налог на добычу полезных ископаемых (нефть)"

/-- ст. 776 п. 2: commodity hydrocarbons at the world price. -/
def metCommodityValue (j : Lean.Json) : Int :=
  pos (TaxKernel.K.«metOilCommodityValue».int j)
    + pos (TaxKernel.K.«metOilCommodityTonnes».int j) * pos (TaxKernel.K.«metOilWorldPricePerTonne».int j)

/-- ст. 776 п. 1: refinery sales at the purchase price, tolled and own-use oil at cost + 20 %, oil in kind at the
transfer price (the volumes of ст. 774 п. 2 подп. 1)-4), which take the 0,5 coefficient). -/
def metDomesticValue (j : Lean.Json) : Int :=
  pos (TaxKernel.K.«metOilRefineryValue».int j) + pos (TaxKernel.K.«metOilInKindValue».int j)
    + divR .halfUp (12 * pos (TaxKernel.K.«metOilOwnUseCost».int j)) 10

def metRate (j : Lean.Json) : Int := TaxKernel.K.«metOilRateBp».int j (metRateBp (TaxKernel.K.«metOilAnnualTonnes».int j))

def metStatute (j : Lean.Json) : String :=
  s!"Налоговый кодекс 2025 ст. 774-777, ст. 778 п. 1 подп. 1) (2026 scale by annual production: {TaxKernel.K.«metOilAnnualTonnes».int j} t -> {metRate j} bp"
    ++ (if TaxKernel.K.«metOilRateBp».hasEntry j then ", rate input (ст. 778 п. 2)" else "") ++ ")"

def metCharges (g : CanonGlobal) : List Charge :=
  (metContracts g).zipIdx.flatMap fun (j, i) =>
    let r := metRate j
    (if metCommodityValue j == 0 then [] else
      [charge .goodsOther metName (metCommodityValue j) id (fun b => divR .halfUp (r * b) BP)
        (event := s!"contract {i + 1} commodity hydrocarbons") (statute := metStatute j ++ "; ст. 776 п. 2 (мировая цена)")])
    ++ (if metDomesticValue j == 0 then [] else
      [charge .goodsOther metName (metDomesticValue j) id (fun b => divR .halfUp (r * b) (2 * BP))
        (event := s!"contract {i + 1} domestic market and own needs")
        (statute := metStatute j ++ "; ст. 776 п. 1 (себестоимость + 20 %); понижающий коэффициент 0,5 (ст. 778 п. 1, ст. 774 п. 2 подп. 1)-4))")])

def met : Family :=
  { name := "5120 налог на добычу полезных ископаемых (нефть, 2026)", covers := [],
    run := fun _ g _ => metCharges g }

/-! ## Налог на сверхприбыль, ст. 798-808 -/

def eptName : String := "Налог на сверхприбыль"

/-- ст. 808 levels 2-6: lower and upper bound of net income in bp of the EPT deductions, and the rate (bp). -/
def eptLevels : List (Int × Int × Int) :=
  [(2500, 3000, 1000), (3000, 4000, 2000), (4000, 5000, 3000), (5000, 6000, 4000), (6000, 7000, 5000)]

/-- ст. 807 п. 2: the tax on net income `ni` with deductions `d` (level 1, to 25 %, untaxed; level 7, above 70 %, 60 %). -/
def eptTax (ni d : Int) : Int :=
  let n := pos ni * BP
  let dd := pos d
  let lv := eptLevels.foldl (fun acc (lo, hi, r) => acc + r * min (pos (n - lo * dd)) ((hi - lo) * dd)) 0
  divR .halfUp (lv + 6000 * pos (n - 7000 * dd)) (BP * BP)

def eptShortcut (g : CanonGlobal) : Bool :=
  g.entity == .company && (TaxKernel.K.«eptContracts».arr (cj g)).toList.isEmpty
    && (flagged g "eptPayer" || TaxKernel.K.«eptGrossIncome».hasEntry (cj g))

def eptContracts (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else
  let xs := (TaxKernel.K.«eptContracts».arr (cj g)).toList
  if !xs.isEmpty then xs else if eptShortcut g then [cj g] else []

/-- The due of the earlier charges of a tax. -/
def dueOf (prev : List Charge) (name : String) : Int :=
  (prev.filter fun c => c.oecd == .cit && c.tax == name).foldl (fun s c => s + c.due) 0

structure EptFigures where
  gross : Int
  deductions : Int
  taxable : Int
  cit : Int
  peTax : Int
  net : Int
  taxObject : Int
  tax : Int
  deriving Repr

def eptFigures (g : CanonGlobal) (prev : List Charge) (single : Bool) (j : Lean.Json) : EptFigures :=
  let gross := if TaxKernel.K.«eptGrossIncome».hasEntry j then TaxKernel.K.«eptGrossIncome».int j
    else if g.company.turnover != 0 then g.company.turnover else TaxKernel.K.«revenue».int j
  let d := if TaxKernel.K.«eptDeductions».hasEntry j then TaxKernel.K.«eptDeductions».int j else pos (gross - g.company.profit)
  let ti := pos (gross - d - pos (TaxKernel.K.«eptReductions337».int j) - pos (TaxKernel.K.«eptLossCarryforward».int j))
  let cit := if TaxKernel.K.«eptContractCit».hasEntry j then TaxKernel.K.«eptContractCit».int j
    else if single then dueOf prev KzGlobal.Corporate.cit.name else divR .halfUp (2000 * ti) BP
  let pe := if TaxKernel.K.«eptPeNetIncomeTax».hasEntry j then TaxKernel.K.«eptPeNetIncomeTax».int j
    else if single && isPe g then dueOf prev peName else 0
  let ni := pos (ti - cit - pe)
  { gross, deductions := d, taxable := ti, cit, peTax := pe, net := ni,
    taxObject := pos (ni * BP - 2500 * pos d) / BP, tax := eptTax ni d }

def eptCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let single := eptShortcut g
  (eptContracts g).zipIdx.map fun (j, i) =>
    let f := eptFigures g prev single j
    ({ oecd := .cit, tax := eptName, event := s!"contract {i + 1}", base := f.net, relieved := f.taxObject,
       gross := f.tax, due := f.tax,
       statute := s!"Налоговый кодекс 2025 ст. 800-808 (чистый доход {f.net} = налогооблагаемый доход {f.taxable} - КПН по контракту {f.cit} - налог на чистый доход ПУ {f.peTax}; вычеты {f.deductions}; шкала ст. 808: до 25 % вычетов 0, 25-30 % 10 %, 30-40 % 20 %, 40-50 % 30 %, 50-60 % 40 %, 60-70 % 50 %, свыше 70 % 60 % (уровень 7: ст. 807 п. 2 подп. 2), cited in ст. 808 as ст. 761))" } : Charge)

def ept : Family :=
  { name := "1200 налог на сверхприбыль (2026)", covers := [],
    run := fun _ g prev => eptCharges g prev }

/-! ## Акциз на вино наливом (виноматериал), ст. 537 п. 6 подп. 1) rows 10-11 -/

def bulkWineGoods : List String := ["wineBulk", "wineMaterial"]

def bulkWineCharges (g : CanonGlobal) : List Charge :=
  let cons := (TaxKernel.K.«consumption».arr g.raw).toList.map fun j => (j, Bearer.consumer)
  let sales := (TaxKernel.K.«sales».arr (cj g)).toList.map fun j => (j, Bearer.entity)
  (cons ++ sales).filterMap fun (j, b) =>
    if bulkWineGoods.contains (TaxKernel.K.«good».str j) then
      let prod := TaxKernel.K.«forAlcoholProduction».bool j
      let rate : Int := if prod then 1 else 187
      some (charge .excise "Акциз (вино наливом (виноматериал))" (TaxKernel.K.«quantity».int j) id
        (fun q => divR .halfUp (rate * q) 1000) (event := TaxKernel.K.«good».str j) (bearer := b)
        (statute := if prod then "Налоговый кодекс 2025 ст. 537 п. 6 подп. 1) стр. 11 (вино наливом для производства этилового спирта и алкогольной продукции, 1 теңге/литр)"
          else "Налоговый кодекс 2025 ст. 537 п. 6 подп. 1) стр. 10 (вино наливом (виноматериал), 187 теңге/литр)"))
    else none

def bulkWine : Family :=
  { name := "5121 акциз на вино наливом (2026)", covers := [],
    run := fun _ g _ => bulkWineCharges g }

/-! ## Плата за негативное воздействие на окружающую среду, ст. 636-640 (2026) -/

/-- ст. 639 п. 2 and п. 4 (2026-2027): МРП per tonne, in hundredths. -/
def airRates : List (String × Int) :=
  [("SOx", 2000), ("NOx", 2000), ("dustAsh", 1000), ("lead", 398600), ("H2S", 12400), ("phenols", 33200),
   ("hydrocarbons", 32), ("formaldehyde", 33200), ("CO", 32), ("methane", 2), ("soot", 2400), ("ironOxides", 3000),
   ("ammonia", 2400), ("chromium6", 79800), ("copperOxides", 59800)]

/-- ст. 639 п. 2 row 16: бенз(а)пирен 996,6 МРП per kilogram (hundredths). -/
def benzapyrenePerKg : Int := 99660

/-- ст. 639 п. 7 and п. 9 (2026-2027): МРП per tonne, in hundredths. -/
def waterRates : List (String × Int) :=
  [("nitrites", 134000), ("zinc", 268000), ("copper", 2680400), ("BOD", 800), ("ammonium", 6800),
   ("oilProducts", 53600), ("nitrates", 200), ("ironTotal", 26800), ("sulphates", 80), ("suspendedSolids", 200),
   ("surfactants", 5400), ("chlorides", 20), ("aluminium", 5400)]

/-- ст. 640 п. 2-3 (2026-2027): the coefficient in hundredths. -/
def envCoef (g : CanonGlobal) (water : Bool) : Int :=
  if flagged g "envComplexPermit" then 0
  else if flagged g "envLifeSupport" && flagged g "envUtility" then
    (if flagged g "envTop50" then (if water then 86 else 60) else (if water then 43 else 30))
  else if flagged g "envTop50" && !flagged g "envLifeSupport" then 200
  else 100

def envKg (j : Lean.Json) : Int := if TaxKernel.K.«kg».hasEntry j then pos (TaxKernel.K.«kg».int j) else 1000 * pos (TaxKernel.K.«tonnes».int j)

def envItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«envEmissions».arr (cj g)).toList

/-- The rate (hundredths of МРП) and the kilograms it is set for. -/
def envRate (j : Lean.Json) : Option (Int × Int) :=
  let p := TaxKernel.K.«pollutant».str j
  if TaxKernel.K.«medium».str j == "water" then (List.lookup p waterRates).map (fun r => (r, 1000))
  else if p == "benzapyrene" then some (benzapyrenePerKg, 1)
  else (List.lookup p airRates).map (fun r => (r, 1000))

def envName : String := "Плата за негативное воздействие на окружающую среду"

def envCharges (g : CanonGlobal) : List Charge :=
  (envItems g).filterMap fun j =>
    let water := TaxKernel.K.«medium».str j == "water"
    (envRate j).map fun (r, per) =>
      let c := envCoef g water
      charge .useOfGoods envName (envKg j) id (fun q => divR .halfUp (c * r * mrp26 * q) (100 * 100 * per))
        (event := s!"{TaxKernel.K.«medium».str j} {TaxKernel.K.«pollutant».str j}")
        (statute := s!"Налоговый кодекс 2025 ст. 638, ст. 639 п. {if water then "7 (9)" else "2 (4)"} ({r} сотых МРП за {if per == 1 then "кг" else "тонну"}, МРП 4 325), ст. 640 п. 2-3 (коэффициент {c} сотых)")

def envFee : Family :=
  { name := "5200 плата за негативное воздействие на окружающую среду (2026)", id := some KzGlobal.FamilyIds.fam52002026, covers := [],
    run := fun _ g _ => envCharges g }

/-! ## НДС при электронной торговле иностранной компании физическим лицам, ст. 826-827 -/

def rawCons (g : CanonGlobal) : List Lean.Json := (TaxKernel.K.«consumption».arr g.raw).toList

def isEcom (j : Lean.Json) : Bool := TaxKernel.K.«foreignEcom».bool j

def hasEcom (g : CanonGlobal) : Bool := (rawCons g).any isEcom

/-- ст. 826 п. 4: not computed on the combined customs payment part, or (as written) on art. 509 taxable import. -/
def ecomExcluded (j : Lean.Json) : Bool :=
  TaxKernel.K.«customsCombinedPaymentPaid».bool j || (TaxKernel.K.«eaeuImportVatPaid».bool j && TaxKernel.K.«eaeuImportVatArt509».bool j)

def ecomName : String := "НДС при электронной торговле товарами, оказании услуг в электронной форме физическим лицам (иностранная компания)"

/-- ст. 827 п. 1: 16 % (ст. 503 п. 1) on the value; the household's tax-inclusive amount holds 16/116. -/
def ecomCharges (g : CanonGlobal) : List Charge :=
  let items := (g.consumption.zip (rawCons g)).filter fun (_, j) => isEcom j
  if items.isEmpty then [] else
  let base := isum (items.map fun (s, _) => s.amount)
  let due := isum (items.map fun (s, j) => if ecomExcluded j then 0 else divR .down (pos s.amount * 1600) (BP + 1600))
  [charge .vat ecomName base id (fun _ => due) (event := "foreign e-commerce") (bearer := .consumer)
    (statute := "Налоговый кодекс 2025 ст. 826 п. 1-2, 4; ст. 827 п. 1 (ставка ст. 503 п. 1, 16 %)")]

/-- The 2026 consumption family: as `Y2026.Consumption.consumption`, with foreign e-commerce items taken out of the
domestic basket and charged under ст. 827 (excises unchanged, on every item). -/
def consumption26 : Family :=
  { name := "5111 НДС, 5121 акцизы", covers := [.vat, .excise],
    run := fun args g prev =>
      if !hasEcom g || g.consumption.length != (rawCons g).length then
        KzGlobal.Y2026.Consumption.consumption.run args g prev
      else
        let keep := (g.consumption.zip (rawCons g)).filter fun (_, j) => !isEcom j
        let g' := { g with consumption := keep.map (·.1),
                           raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Lean.Json.arr (keep.map (·.2)).toArray) }
        ((KzGlobal.Y2026.Consumption.consumption.run args g' prev).filter fun c => c.oecd != .excise)
        ++ ecomCharges g
        ++ KzGlobal.Y2026.Consumption.excise26.charges g.consumption }

def consFamilies : List Family := [consumption26]

/-! ## Налог на имущество юридических лиц, ст. 590-592 -/

def propCat (g : CanonGlobal) : String := TaxKernel.K.«propertyTaxCategory».str (cj g)

/-- ст. 592: the rate (bp) for the category. -/
def propRateBp (g : CanonGlobal) : Int :=
  let c := propCat g
  let leased := TaxKernel.K.«propertyLeasedOut».bool (cj g)
  if ["autonomousEducation", "sez", "investmentAgreement", "odaOperator", "sezManager"].contains c then 0
  else if ["npo", "socialSphere", "disabledOrg", "expo"].contains c then 10
  else if ["library", "reservoir", "irrigation", "drinkingWater", "runway", "techPark"].contains c then
    (if leased then 150 else 10)
  else if ["entrepreneur", "simplified", "socialEntrepreneur"].contains c then 50
  else 150

def propBase (g : CanonGlobal) : Int := if g.entity != .company then 0 else pos (TaxKernel.K.«propertyTaxBase».int (cj g))

def propName : String := "Налог на имущество юридических лиц"

def propCharges (g : CanonGlobal) : List Charge :=
  if propBase g == 0 then [] else
  let r := propRateBp g
  [charge .propertyRecurrent propName (propBase g) id (fun b => divR .halfUp (r * b) BP) (level := .local)
    (statute := s!"Налоговый кодекс 2025 ст. 590, 591 п. 1, 3 (среднегодовая балансовая стоимость), ст. 592 ({r} bp" ++
      (if propCat g == "" then ", п. 1" else s!", category {propCat g}") ++ ")")]

def propertyTax : Family :=
  { name := "4100 налог на имущество юридических лиц (2026)", id := some KzGlobal.FamilyIds.fam410020262, covers := [],
    run := fun _ g _ => propCharges g }

/-! ## Земельный налог юридических лиц, ст. 577-579, 582-583 -/

/-- ст. 577: settlement, tiyn per m² on land other than the housing fund (column 3) and on the housing fund (column 4). -/
def settlementRates : List (String × Int × Int) :=
  [("Almaty", 2895, 96), ("Shymkent", 917, 58), ("Astana", 1930, 96), ("Aktau", 965, 58), ("Aktobe", 675, 58),
   ("Atyrau", 820, 58), ("Zhezkazgan", 820, 58), ("Kokshetau", 579, 58), ("Karaganda", 965, 58), ("Konaev", 917, 58),
   ("Kostanay", 627, 58), ("Kyzylorda", 868, 58), ("Uralsk", 579, 58), ("UstKamenogorsk", 965, 58), ("Pavlodar", 965, 58),
   ("Petropavlovsk", 579, 58), ("Semey", 868, 58), ("Taldykorgan", 917, 58), ("Taraz", 917, 58), ("Turkestan", 779, 39),
   ("AlmatyRegionCity", 675, 39), ("AlmatyRegionDistrictCity", 579, 39), ("AkmolaRegionCity", 579, 39),
   ("AkmolaRegionDistrictCity", 502, 39), ("Posyolok", 96, 13), ("Village", 48, 9)]

/-- ст. 578 п. 1: tiyn per hectare for bonitet points 0..100 and (index 101) "свыше 100". -/
def bonitetRates : List Int :=
  [
   4825, 9167, 13510, 17852, 22195, 26537, 30880, 35222, 39565, 43907, 48250, 53075,
   59241, 65408, 71568, 77735, 83901, 90067, 96229, 102396, 108466, 113870, 118907, 123935,
   128773, 134029, 139066, 144107, 149145, 154188, 159225, 164629, 169303, 174076, 178847, 183620,
   188387, 193158, 197931, 202702, 207475, 212686, 217819, 222861, 227898, 232941, 237979, 234022,
   248057, 253100, 258234, 263445, 269023, 274595, 280172, 285746, 291324, 296896, 302473, 308047,
   313625, 318836, 324775, 332549, 336461, 342305, 348925, 353995, 359839, 365681, 371525, 376929,
   382964, 389053, 395167, 401279, 407388, 413502, 419615, 425723, 431934, 437145, 443257, 449366,
   455480, 461592, 467701, 473815, 479927, 486036, 492150, 497554, 505448, 513432, 521422, 529409,
   537399, 545383, 553373, 561359, 569350, 579000
  ]

def bonitetRate (b : Int) : Int := if b > 100 then 579000 else bonitetRates.getD (Int.toNat (max 0 b)) 0

def landItems (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«landPlots».arr (cj g)).toList

/-- The ст. 577 rate in ten-thousandths of a tenge per m² (column 4 when `housing`). -/
def settlementRate (j : Lean.Json) (housing : Bool) : Option Int :=
  let s := TaxKernel.K.«settlement».str j
  match List.lookup s settlementRates with
  | some (c3, c4) => some (100 * (if housing then c4 else c3))
  | none =>
    if s == "otherRegionCity" || s == "otherDistrictCity" then
      (List.lookup (TaxKernel.K.«regionalCentre».str j) settlementRates).map fun (c3, _) =>
        if housing then 100 * (if s == "otherRegionCity" then 39 else 19)
        else c3 * (if s == "otherRegionCity" then 85 else 75)
    else none

def perHectareKinds : List String := ["aerodrome", "industrialOutside"]
def housingKinds : List String := ["housing", "condoDwelling"]
def settlementKinds : List String := ["settlement", "industrialInSettlement", "airport", "condoNonResidential"]

def landAdj (j : Lean.Json) : Int := max 5000 (min 15000 (TaxKernel.K.«rateAdjustBp».int j 10000))

def landCoefTenths (j : Lean.Json) : Int :=
  match TaxKernel.K.«landTaxCoefficient».str j with
  | "zero" => 0
  | "tenth" => 1
  | _ => 10

/-- The tax of one plot (tenge), or none when its kind or settlement is not read. -/
def landTax (j : Lean.Json) : Option Int :=
  let k := TaxKernel.K.«kind».str j
  let a := pos (TaxKernel.K.«areaM2».int j)
  let adj := landAdj j
  let c := landCoefTenths j
  if perHectareKinds.contains k then
    some (divR .halfUp (bonitetRate (TaxKernel.K.«bonitet».int j) * a * adj * c) (100 * 10000 * 10000 * 10))
  else if housingKinds.contains k || settlementKinds.contains k then
    (settlementRate j (housingKinds.contains k)).map fun r => divR .halfUp (r * a * adj * c) (10000 * 10000 * 10)
  else none

def landStatute (k : String) : String :=
  if k == "aerodrome" then "Налоговый кодекс 2025 ст. 579 п. 3 ч. 1 (аэродромы в черте населенного пункта: ставки ст. 578 за гектар по баллу бонитета), ст. 582"
  else if k == "industrialOutside" then "Налоговый кодекс 2025 ст. 578 п. 1 (за гектар по баллу бонитета), ст. 582"
  else if k == "airport" then "Налоговый кодекс 2025 ст. 579 п. 3 ч. 2 (аэропорты, кроме аэродромов: ставки ст. 577, русский текст), ст. 582"
  else if k == "condoNonResidential" then "Налоговый кодекс 2025 ст. 583 п. 9 подп. 2) (нежилое помещение: графа 3 таблицы ст. 577, русский текст), ст. 582"
  else if k == "condoDwelling" then "Налоговый кодекс 2025 ст. 583 п. 9 подп. 1) (жилище: графа 4 таблицы ст. 577), ст. 582"
  else if k == "housing" then "Налоговый кодекс 2025 ст. 577 (графа 4, жилищный фонд), ст. 582"
  else "Налоговый кодекс 2025 ст. 577 (графа 3), ст. 579 п. 1, ст. 582"

def landCharges (g : CanonGlobal) : List Charge :=
  (landItems g).zipIdx.filterMap fun (j, i) =>
    (landTax j).map fun t =>
      flatCharge .propertyRecurrent "Земельный налог (юридические лица)" t (event := s!"land plot {i + 1} ({TaxKernel.K.«kind».str j})")
        (level := .local) (base := pos (TaxKernel.K.«areaM2».int j)) (statute := landStatute (TaxKernel.K.«kind».str j))

def landTaxFamily : Family :=
  { name := "4100 земельный налог юридических лиц (2026)", id := some KzGlobal.FamilyIds.fam41002026, covers := [],
    run := fun _ g _ => landCharges g }

/-! ## Wiring -/

/-- The new 2026 families (after the 2025 families, so that the EPT sees the CIT). -/
def extra : List Family := [met, ept, bulkWine, envFee, propertyTax, landTaxFamily]

def unsupported (g : CanonGlobal) : List String :=
  (if (metContracts g).isEmpty then [] else
    ["5120 НДПИ: crude oil only (ст. 778 п. 1 подп. 1), 2026 scale); raw gas and associated gas (ст. 774 п. 2 подп. 5)-8)), solid minerals (ст. 780-781) and the advance-payment schedule are not modelled; the values of ст. 776 are the inputs' KZT figures"])
  ++ (if (metContracts g).any (fun j => TaxKernel.K.«metOilAnnualTonnes».int j == 0 && !TaxKernel.K.«metOilRateBp».hasEntry j) then
    ["5120 НДПИ: metOilAnnualTonnes not given: the first row of ст. 778 п. 1 подп. 1) (5 %) applied"] else [])
  ++ (if eptShortcut g && !TaxKernel.K.«eptDeductions».hasEntry (cj g) then
    ["1200 налог на сверхприбыль: EPT deductions (ст. 804) taken as gross income minus profit; capital expenditure (ст. 804 п. 1 подп. 2)) and the contract's own accounts are not represented"] else [])
  ++ (if (eptContracts g).isEmpty then [] else
    ["1200 налог на сверхприбыль: the contract is taken as subject to EPT (ст. 799 п. 2 exclusions: PSA contracts of ст. 755 п. 1, solid minerals, groundwater, underground structures are the input's)"])
  ++ (if isPe g && g.entity == .company then
    ["1200 ПУ нерезидента: the PE's aggregate annual income (ст. 688 п. 2) is the profit input; ст. 690 withholding on head-office income and treaty attribution are not modelled"] else [])
  ++ (if (rawCons g).any (fun j => isEcom j && TaxKernel.K.«eaeuImportVatPaid».bool j && !TaxKernel.K.«eaeuImportVatArt509».bool j) then
    ["5111 НДС, электронная торговля: ст. 826 п. 4 подп. 2) as written covers only taxable import under ст. 509 (offset method) not refundable under Chapter 51; EAEU import VAT paid under Chapter 52 (ст. 518) does not meet it, so ст. 827 VAT is charged; the import VAT paid by the importer is not in the basket"] else [])
  ++ (if (rawCons g).any (fun j => isEcom j && TaxKernel.K.«customsCombinedPaymentPaid».bool j) then
    ["5111 НДС, электронная торговля: ст. 826 п. 4 подп. 1): no ст. 827 VAT on the part covered by the combined customs payment; that payment is not modelled"] else [])
  ++ (if propBase g != 0 && propCat g != "" && propRateBp g == 150 && !TaxKernel.K.«propertyLeasedOut».bool (cj g) then
    [s!"4100 налог на имущество: category {propCat g} not read: ст. 592 п. 1 rate 1,5 % applied"] else [])
  ++ ((landItems g).filter (fun j => (landTax j).isNone)).map (fun j =>
      s!"4100 земельный налог: plot kind {TaxKernel.K.«kind».str j} / settlement {TaxKernel.K.«settlement».str j} not read (agricultural land, ст. 576, and other categories are not modelled)")
  ++ ((envItems g).filter (fun j => (envRate j).isNone)).map (fun j =>
      s!"5200 плата за эмиссии: pollutant {TaxKernel.K.«pollutant».str j} ({TaxKernel.K.«medium».str j}) not modelled (flares ст. 639 п. 5, mobile sources п. 6, waste п. 10-12, sulphur п. 13 and other pollutants)")

/-! ## Checks (hand figures from the statute) -/

-- ст. 778 п. 1 подп. 1) row bounds
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard metRateBp 250000 == 500
#guard metRateBp 250001 == 700
#guard metRateBp 7000000 == 1300
#guard metRateBp 10000000 == 1500
#guard metRateBp 10000001 == 1800
-- 12 Mt, 500 bn KZT commodity value: 18 % = 90 bn; domestic 100 bn at 18 % x 0,5 = 9 bn; own use cost 10 bn -> 12 bn x 9 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (1800 * 500000000000) BP == 90000000000
#guard metDomesticValue (Lean.Json.mkObj [("metOilOwnUseCost", Lean.toJson (10000000000 : Int))]) == 12000000000
-- EPT: net income 40 bn on deductions 50 bn (80 %): 0,25 + 1 + 1,5 + 2 + 2,5 + 3 bn = 10,25 bn
#guard eptTax 40000000000 50000000000 == 10250000000
#guard eptTax 12500000000 50000000000 == 0
#guard eptTax 15000000000 50000000000 == 250000000
#guard eptTax 35000000000 50000000000 == 7250000000
-- environmental fee: 1 tonne SOx 20 МРП = 86 500; x2 for a top-50 emitter; 1 tonne of oil products discharged 536 МРП
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (100 * 2000 * mrp26 * 1000) (100 * 100 * 1000) == 86500
#guard divR .halfUp (100 * 53600 * mrp26 * 1000) (100 * 100 * 1000) == 2318200

-- ст. 827: 116 000 holds 16 000; medicines bought from a foreign platform 105 000 hold 14 482 (5 000 domestically)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (116000 * 1600) (BP + 1600) == 16000
#guard divR .down (105000 * 1600) (BP + 1600) == 14482

-- property tax: 1 bn average book value: 1,5 % 15 m; simplified 0,5 % 5 m; NPO 0,1 % 1 m; autonomous education 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (150 * 1000000000) BP == 15000000
#guard divR .halfUp (10 * 1000000000) BP == 1000000

-- land tax: 1 000 m² in Almaty 28 950; 10 ha of aerodrome at 50 points 25 823; 1 000 m² in a town of regional
-- significance of the Kostanay region 5 330 (85 % of 6,27); bonitet 47 prints 2 340,22
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard landTax (Lean.Json.mkObj [("kind", Lean.toJson "settlement"), ("settlement", Lean.toJson "Almaty"), ("areaM2", Lean.toJson (1000 : Int))]) == some 28950
#guard landTax (Lean.Json.mkObj [("kind", Lean.toJson "aerodrome"), ("bonitet", Lean.toJson (50 : Int)), ("areaM2", Lean.toJson (100000 : Int))]) == some 25823
#guard landTax (Lean.Json.mkObj [("kind", Lean.toJson "settlement"), ("settlement", Lean.toJson "otherRegionCity"), ("regionalCentre", Lean.toJson "Kostanay"), ("areaM2", Lean.toJson (1000 : Int))]) == some 5330
#guard bonitetRates.length == 102
#guard bonitetRate 47 == 234022

end KzGlobal.Y2026.Subsoil

-- B6 statute tests: begin (tenge, 2026, company lines; ст. 577 and ст. 639 tables read in the saved adilet text law/kz_taxcode_adilet_20261211.txt, МРП 2026 4 325 (Закон № 239-VIII ст. 7 п. 4); expected values by arithmetic from the anchored tables (KzGlobal/Anchors.lean); not the model's output)
/- ст. 577 (per m²): Астана 19,30 (other land); Алматы 0,96 (housing fund); Поселки 0,13 (housing fund).
   1 000 m² each: 19 300; 960; 130. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 577 rows 1, 3, 29, via anchor anchor_KzGlobal_Y2026_Subsoil_settlementRates)
#guard KzGlobal.Y2026.Subsoil.settlementRate (Lean.Json.mkObj [("settlement", "Astana")]) false == some 193000
#guard KzGlobal.Y2026.Subsoil.landTax (Lean.Json.mkObj [("kind", "settlement"), ("settlement", "Astana"), ("areaM2", 1000)]) == some 19300
#guard KzGlobal.Y2026.Subsoil.landTax (Lean.Json.mkObj [("kind", "housing"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 960
#guard KzGlobal.Y2026.Subsoil.landTax (Lean.Json.mkObj [("kind", "housing"), ("settlement", "Posyolok"), ("areaM2", 1000)]) == some 130
/- ст. 639 п. 2 (2026-2027, МРП per tonne of emissions): Оксиды серы 20, Свинец 3 986, Метан 0,02; coefficient 1 (no
   ст. 640 п. 3 status). SOx 10 t: 20 x 10 x 4 325 = 865 000; lead 1 t: 3 986 x 4 325 = 17 239 450;
   methane 1 000 t: 0,02 x 1 000 x 4 325 = 86 500. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 639 п. 2 rows 1, 4, 10, via anchor anchor_KzGlobal_Y2026_Subsoil_airRates)
#guard (KzGlobal.Y2026.Subsoil.envCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("pollutant", "SOx"), ("tonnes", 10)], Lean.Json.mkObj [("pollutant", "lead"), ("tonnes", 1)], Lean.Json.mkObj [("pollutant", "methane"), ("tonnes", 1000)]])])] }).map (·.due) == [865000, 17239450, 86500]
/- ст. 639 п. 7 (2026-2027, МРП per tonne of discharges): Нитриты 1 340, Медь 26 804, Сульфаты 0,8.
   nitrites 2 t: 1 340 x 2 x 4 325 = 11 591 000; copper 1 t: 26 804 x 4 325 = 115 927 300; sulphates 100 t: 0,8 x 100 x 4 325 = 346 000. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 639 п. 7 rows 1, 3, 9, via anchor anchor_KzGlobal_Y2026_Subsoil_waterRates)
#guard (KzGlobal.Y2026.Subsoil.envCharges { id := "k", year := 2026, entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("envEmissions", Lean.Json.arr #[Lean.Json.mkObj [("medium", "water"), ("pollutant", "nitrites"), ("tonnes", 2)], Lean.Json.mkObj [("medium", "water"), ("pollutant", "copper"), ("tonnes", 1)], Lean.Json.mkObj [("medium", "water"), ("pollutant", "sulphates"), ("tonnes", 100)]])])] }).map (·.due) == [11591000, 115927300, 346000]
/- ст. 357 п. 1 подп. 4), ст. 689 п. 1: 15 % on the net income of a non-resident's permanent establishment = taxable income
   less the CIT on it (ст. 357 п. 2, 20 %). Profit 1 000 000: CIT 200 000, net income 800 000, PE tax 15 % = 120 000. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 357 п. 1 подп. 4) 15 %, ст. 689 п. 1, via anchor anchor_KzGlobal_Y2026_Subsoil_peRateBp)
#guard (KzGlobal.Y2026.Subsoil.peCharges { id := "k", year := 2026, entity := .company, household := default, company := { profit := 1000000, flags := ["nonResidentPe"] } } { profit := 1000000, flags := ["nonResidentPe"] }).map (·.due) == [120000]
/- The rates at their direct user envRate (ст. 639 п. 2, 7; МРП x 100 a tonne): SOx 2 000, свинец 398 600, медь (water) 2 680 400. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 639 п. 2, п. 7, via anchors anchor_KzGlobal_Y2026_Subsoil_airRates / anchor_KzGlobal_Y2026_Subsoil_waterRates)
#guard KzGlobal.Y2026.Subsoil.envRate (Lean.Json.mkObj [("pollutant", "SOx")]) == some (2000, 1000)
#guard KzGlobal.Y2026.Subsoil.envRate (Lean.Json.mkObj [("pollutant", "lead")]) == some (398600, 1000)
#guard KzGlobal.Y2026.Subsoil.envRate (Lean.Json.mkObj [("medium", "water"), ("pollutant", "copper")]) == some (2680400, 1000)
-- B6 statute tests: end

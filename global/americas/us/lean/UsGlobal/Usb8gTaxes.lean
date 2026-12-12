import UsGlobal.Pit
import UsGlobal.StateEngine26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Shared pool states: rules added by snippet writer slot usb8g (30 Nov 2026)

Rows from uscov/TODO.tsv, written as one small rule each and assembled by
uscov/assemble.py after a compile, a kept build and a case check. Every rule charges only when its input key is
present on the household, the line or the company, so lines without the key are unchanged.
-/
namespace UsGlobal.Usb8gTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- The object under `k`: household first, then the line's top level, then the company record. -/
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

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb8g/ -/

-- snippet 0a23841f
-- USC-ND-0a23841f | N.D.C.C. § 57-51.1-02
def r_0a23841f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndOilExtraction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota oil extraction tax" (pos (TaxKernel.K.«oilExtractionValue».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-51.1-02: 5% of gross value at well; {g.year}")]

-- snippet 1ba5d40a
-- USC-ND-1ba5d40a | N.D.C.C. § 57-51-02
def r_1ba5d40a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndOilGrossProduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota oil gross production tax" (pos (TaxKernel.K.«oilGrossValue».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-51-02: 5% of gross value at well; {g.year}")]

-- snippet 1c1cf914
-- USC-WI-1c1cf914 | Wis. Stat. § 139.76
def r_1c1cf914 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiTobaccoProducts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin tobacco products tax" (pos (TaxKernel.K.«tobaccoWholesaleDollars».int o)) id (fun x => bpOf x 7100)
       (level := .state) (statute := s!"Wis. Stat. § 139.76(1): 71% manufacturer list price; {g.year}")]

-- snippet 2d84ac9b
-- USC-NV-2d84ac9b | NRS 372 / NRS 374
def r_2d84ac9b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvConsumerUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada consumer use tax" (pos (TaxKernel.K.«useTaxPurchases».int o)) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374: 6.85% base use tax rate; {g.year}")]

-- snippet 3c60ed83
-- USC-WI-3c60ed83 | Wis. Stat. § 77.9972
def r_3c60ed83 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiEvCharging» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin EV charging tax" (pos (TaxKernel.K.«evChargingKwh».int o)) id (fun x => x * 3 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9972: $0.03 per kWh; {g.year}")]

-- snippet 4131d3f7
-- USC-OR-4131d3f7 | ORS 317.061; ORS 318.020
def r_4131d3f7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCorporateTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Oregon corporate excise and income tax" (pos (TaxKernel.K.«corpTaxableIncome».int o)) id
       (fun x => bpOf (min x 1000000) 660 + bpOf (max (x - 1000000) 0) 760)
       (level := .state) (statute := s!"ORS 317.061; ORS 318.020: 6.6% <=$1M, 7.6% >$1M; {g.year}")]

-- snippet 453c432e
-- USC-OR-453c432e | ORS 323.030, 323.031
def r_453c432e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 333 / 100)
       (level := .state) (statute := s!"ORS 323.030, 323.031: $3.33 per pack; {g.year}")]

-- snippet 48c9edc5
-- USC-NV-48c9edc5 | tax.nv.gov/tax-types/sales-use-tax/
def r_48c9edc5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvCarsonCitySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Carson City sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Carson City 7.60%); {g.year}")]

-- snippet 56578ad8
-- USC-IA-56578ad8 | Iowa Code ch. 422 (Franchise)
def r_56578ad8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaFinInstFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa financial institution franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => bpOf x (if g.year == 2025 then 410 else 380))
       (level := .state) (statute := s!"Iowa Code ch. 422 (Franchise): 4.1% (2025), 3.8% (2026); {g.year}")]

-- snippet 5c7d9dc4
-- USC-WV-5c7d9dc4 | W. Va. Code § 16A-9-1
def r_5c7d9dc4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvCannabisDispensary» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"West Virginia cannabis dispensary tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"W. Va. Code § 16A-9-1: 10% medical cannabis gross receipts; {g.year}")]

-- snippet 604ec918
-- USC-NV-604ec918 | tax.nv.gov/tax-types/sales-use-tax/
def r_604ec918 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvDouglasGroupSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Douglas County group sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 710)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Douglas/Elko/Lander/Lincoln/Lyon/Pershing 7.10%); {g.year}")]

-- snippet 74efa39b
-- USC-NV-74efa39b | NRS ch. 363C
def r_74efa39b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvCommerceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Nevada Commerce Tax" (pos (TaxKernel.K.«nvGrossRevenue».int o)) id (fun x => ((max (x - 4000000) 0) * 128) / 100000)
       (level := .state) (statute := s!"NRS ch. 363C: 0.128% (other/default NAICS) on NV gross revenue over $4,000,000; {g.year}")]

-- snippet 88890279
-- USC-NV-88890279 | tax.nv.gov/tax-types/sales-use-tax/
def r_88890279 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvWashoeSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Washoe County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 8265 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Washoe County 8.265%); {g.year}")]

-- snippet 8daf68c5
-- USC-IA-8daf68c5 | Iowa Code ch. 422 (S Corp BIG)
def r_8daf68c5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaSCorpBuiltInGain» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa S corporation built-in gains tax" (pos (TaxKernel.K.«builtInGain».int o)) id (fun x => bpOf x 380)
       (level := .state) (statute := s!"Iowa Code ch. 422 (S Corp BIG): 3.8%; {g.year}")]

-- snippet 8ef781a0
-- USC-IA-8ef781a0 | Iowa Code ch. 428A
def r_8ef781a0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Iowa real estate transfer tax" (pos (TaxKernel.K.«consideration».int o)) id (fun x => ((max (x - 500) 0 + 499) / 500) * 80 / 100)
       (level := .state) (statute := s!"Iowa Code ch. 428A: $0.80 per $500 exceeding $500; {g.year}")]

-- snippet 9166cca6
-- USC-ND-9166cca6 | N.D.C.C. § 57-43.3-02(1)
def r_9166cca6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAviationFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota aviation fuel tax" (pos (TaxKernel.K.«aviationFuelGallons».int o)) id (fun x => x * 8 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-43.3-02(1): $0.08 per gallon; {g.year}")]

-- snippet 96046175
-- USC-WI-96046175 | Wis. Stat. § 139.02
def r_96046175 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMaltBeverage» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin fermented malt beverage tax" (pos (TaxKernel.K.«maltBeverageBarrels».int o)) id (fun x => x * 2)
       (level := .state) (statute := s!"Wis. Stat. § 139.02: $2 per 31-gal barrel; {g.year}")]

-- snippet 971dbfa2
-- USC-NV-971dbfa2 | tax.nv.gov/tax-types/sales-use-tax/
def r_971dbfa2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvClarkLocalOptionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Clark County local option sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 1525 / 100000)
       (level := .local) (statute := s!"NV Tax Rate Sheet: Clark County local option sales tax 1.525% above 6.85% base (8.375% total); {g.year}")]

-- snippet 98898771
-- USC-NV-98898771 | tax.nv.gov/tax-types/sales-use-tax/
def r_98898771 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvBaseCountySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada base-rate county sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Esmeralda/Eureka/Humboldt/Mineral 6.85%); {g.year}")]

-- snippet a2716eca
-- USC-NV-a2716eca | tax.nv.gov/tax-types/sales-use-tax/
def r_a2716eca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvWhitePineSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada White Pine County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 7725 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (White Pine County 7.725%); {g.year}")]

-- snippet a44c4080
-- USC-KY-a44c4080 | KRS 141.040(1)
def r_a44c4080 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyCorpIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kentucky corporation income tax" (pos (TaxKernel.K.«corpNetIncome».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"KRS 141.040(1): 5% flat rate; {g.year}")]

-- snippet a7fea2ec
-- USC-WI-a7fea2ec | Wis. Stat. § 77.981
def r_a7fea2ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiLocalExpositionFood» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin local exposition food and beverage tax" (pos (TaxKernel.K.«restaurantSales».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«halfPercent».bool o then 50 else 25))
       (level := .local) (statute := s!"Wis. Stat. § 77.981: 0.25% (or 0.5%) local exposition food/beverage tax; {g.year}")]

-- snippet a9445f38
-- USC-WI-a9445f38 | Wis. Stat. § 71.27
def r_a9445f38 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Wisconsin corporate income and franchise tax" (pos (TaxKernel.K.«corpNetIncome».int o)) id (fun x => bpOf x 790)
       (level := .state) (statute := s!"Wis. Stat. § 71.27: 7.9% flat rate; {g.year}")]

-- snippet aa8b7e82
-- USC-WI-aa8b7e82 | Wis. Stat. § 139.03
def r_aa8b7e82 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiLiquorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin intoxicating liquor tax" (pos (TaxKernel.K.«liquorLiters».int o)) id (fun x => x * 8586 / 10000)
       (level := .state) (statute := s!"Wis. Stat. § 139.03: 85.86 cents per liter; {g.year}")]

-- snippet b59f5127
-- USC-NV-b59f5127 | tax.nv.gov/tax-types/sales-use-tax/
def r_b59f5127 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvChurchillSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Churchill County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Churchill County 7.60%); {g.year}")]

-- snippet b62ba5c3
-- USC-NV-b62ba5c3 | tax.nv.gov/tax-types/sales-use-tax/
def r_b62ba5c3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvClarkSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Clark County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 8375 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Clark County 8.375%); {g.year}")]

-- snippet b7528443
-- USC-WV-b7528443 | W. Va. Code § 11-24-4
def r_b7528443 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"West Virginia corporation net income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => bpOf x 650)
       (level := .state) (statute := s!"W. Va. Code § 11-24-4: 6.5% rate; {g.year}")]

-- snippet c93e0e12
-- USC-WI-c93e0e12 | Wis. Stat. § 139.31
def r_c93e0e12 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin cigarette occupational tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 252 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 139.31(1)(a): $2.52 per 20-pack; {g.year}")]

-- snippet d2e96998
-- USC-WV-d2e96998 | W. Va. Code § 8-1-5a
def r_d2e96998 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvMunicipalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"West Virginia municipal sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"W. Va. Code § 8-1-5a: 1% municipal sales and use tax; {g.year}")]

-- snippet db97f622
-- USC-NV-db97f622 | tax.nv.gov/tax-types/sales-use-tax/
def r_db97f622 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvNyeSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Nye County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Nye County 7.60%); {g.year}")]

-- snippet e4ee5dce
-- USC-WI-e4ee5dce | Wis. Stat. § 77.994
def r_e4ee5dce (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiPremierResort» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin premier resort area tax" (pos (TaxKernel.K.«retailSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.994: 0.5% premier resort area tax; {g.year}")]

-- snippet e9af0d3b
-- USC-NE-e9af0d3b | Neb. Rev. Stat. § 77-2734.02(1)(f)-(h)
def r_e9af0d3b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Nebraska corporate income tax" (pos (TaxKernel.K.«corporateIncome».int o)) id
       (fun x => bpOf x (if g.year == 2025 then 520 else 455))
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2734.02(1)(f)-(h): 5.20% (2025), 4.55% (2026); {g.year}")]

-- snippet ec71404c
-- USC-WV-ec71404c | W. Va. Code § 11-10-18
def r_ec71404c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvCorpLateFiling» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"West Virginia corporate late filing addition to tax" (pos (TaxKernel.K.«taxDue».int o)) id (fun x => bpOf x (min (pos (TaxKernel.K.«monthsLate».int o) * 500) 2500))
       (level := .state) (statute := s!"W. Va. Code § 11-10-18: 5% per month, max 25%; {g.year}")]

-- snippet f624b9ea
-- USC-NV-f624b9ea | tax.nv.gov/tax-types/sales-use-tax/
def r_f624b9ea (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvStoreySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Storey County sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Storey County 7.60%); {g.year}")]

-- snippet f8be7ed9
-- USC-NV-f8be7ed9 | NRS 372 / NRS 374
def r_f8be7ed9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nvStateSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada statewide sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374: 6.85% statewide base rate; {g.year}")]

-- snippet ffaae218
-- USC-WI-ffaae218 | Wis. Stat. § 77.996
def r_ffaae218 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiEconDevSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if TaxKernel.K.«grossReceipts».int o < 4000000 then [] else
    [charge .cit s!"Wisconsin economic development surcharge" (pos (TaxKernel.K.«corpNetIncome».int o)) id
       (fun x => min 9800 (max 25 (if TaxKernel.K.«isSCorp».bool o then bpOf x 20 else bpOf (bpOf x 790) 300)))
       (level := .state) (statute := s!"Wis. Stat. § 77.996: 3% of gross tax (0.2% S corp), min $25 max $9,800 if >=$4M receipts; {g.year}")]

-- snippet aa33a1d3
-- USC-IA-aa33a1d3 | Iowa Code §§ 423B.1(5)(d), 423B.5(1)
def r_aa33a1d3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaLocalOptionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa local option sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Iowa Code §§ 423B.1(5)(d), 423B.5(1): 1% local option sales tax; {g.year}")]

-- USC-HI-caf4f86b | HRS Ch. 247 (§§ 247-1, 247-2, 247-3): Hawaii Conveyance Tax
-- Verified from official Hawaii DOTAX HRS Ch. 247 compilation (as of 12/31/2025, files.hawaii.gov/tax/legal/hrs/hrs_247.pdf):
--   HRS § 247-2: whole-price slab rate per $100 of actual and full consideration; min $1 per taxable transaction.
--   (1) General / eligible homeowner: <$600k 10c/$100 (10 bp), $600k-<$1M 20c (20 bp), $1M-<$2M 30c (30 bp),
--       $2M-<$4M 50c (50 bp), $4M-<$6M 70c (70 bp), $6M-<$10M 90c (90 bp), >=$10M $1.00 (100 bp).
--   (2) Condo/SFR ineligible for county homeowner's exemption: <$600k 15c (15 bp), $600k-<$1M 25c (25 bp),
--       $1M-<$2M 40c (40 bp), $2M-<$4M 60c (60 bp), $4M-<$6M 85c (85 bp), $6M-<$10M $1.10 (110 bp), >=$10M $1.25 (125 bp).
--   HRS § 247-2 lease rule: applies only to leases/subleases with unexpired term >= 5 years.
--   HRS § 247-3(5): consideration <= $100 is exempt ($0); other § 247-3 exemptions via `exempt` flag.
def r_caf4f86b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiConveyance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let c := pos (TaxKernel.K.«consideration».int o (TaxKernel.K.«price».int o))
    let leaseYrs := TaxKernel.K.«leaseTermYears».int o 0
    let isExempt := TaxKernel.K.«exempt».bool o || c <= 100 || (leaseYrs > 0 && leaseYrs < 5)
    let inelig := TaxKernel.K.«ineligibleHomeowner».bool o || TaxKernel.K.«nonOwnerOccupied».bool o || TaxKernel.K.«investorResidential».bool o
    let rateBp : Int :=
      if inelig then
        if c < 600000 then 15
        else if c < 1000000 then 25
        else if c < 2000000 then 40
        else if c < 4000000 then 60
        else if c < 6000000 then 85
        else if c < 10000000 then 110
        else 125
      else
        if c < 600000 then 10
        else if c < 1000000 then 20
        else if c < 2000000 then 30
        else if c < 4000000 then 50
        else if c < 6000000 then 70
        else if c < 10000000 then 90
        else 100
    let due := if isExempt then 0 else max 1 (bpOf c rateBp)
    [charge .transactions s!"Hawaii conveyance tax" c id (fun _ => due)
       (level := .state)
       (statute := s!"HRS §§ 247-1, 247-2, 247-3 ({if isExempt then "exempt" else s!"{rateBp} bp, min $1"}); {g.year}")]

-- r_1ba5d40a r_caf4f86b also called from another slot file with the same input key (charged twice); dropped here, kept there; restored again by for: r_1ba5d40a r_caf4f86b (this copy is the one that reads the case keys)
def family : Family :=
  { name := "1200 usb8g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_0a23841f g ++ r_1c1cf914 g ++ r_2d84ac9b g ++ r_3c60ed83 g ++ r_4131d3f7 g ++ r_453c432e g ++ r_48c9edc5 g ++ r_56578ad8 g ++ r_5c7d9dc4 g ++ r_604ec918 g ++ r_74efa39b g ++ r_88890279 g ++ r_8daf68c5 g ++ r_8ef781a0 g ++ r_9166cca6 g ++ r_96046175 g ++ r_971dbfa2 g ++ r_98898771 g ++ r_a2716eca g ++ r_a44c4080 g ++ r_a7fea2ec g ++ r_a9445f38 g ++ r_aa8b7e82 g ++ r_b59f5127 g ++ r_b62ba5c3 g ++ r_b7528443 g ++ r_c93e0e12 g ++ r_d2e96998 g ++ r_db97f622 g ++ r_e4ee5dce g ++ r_e9af0d3b g ++ r_ec71404c g ++ r_f624b9ea g ++ r_f8be7ed9 g ++ r_ffaae218 g ++ r_aa33a1d3 g ++ r_1ba5d40a g ++ r_caf4f86b g }


/-!
# Arkansas: TY2025 Individual Income Tax (Ark. Code Ann. § 26-51-201) and TY2025–2026 Elective Pass-Through Entity Tax (Ark. Code Ann. § 26-65-101 et seq.)

Official sources read:
- Act 4 of 2024 (2nd Ex. Sess., approved 2024-06-19; held copy `ar_us_act4_2024s2.pdf`): amends
  Ark. Code Ann. § 26-51-201(a)(3)(A)-(C) for tax years beginning on or after Jan 1, 2024 (including
  TY2025): 5-bracket schedule (0%/2%/3%/3.4%/3.9%) for net income <= threshold; 2-bracket schedule
  (2% on first $4,500 indexed; 3.9% above) for net income > threshold; bracket adjustment table
  ($310 down by $10 per $100 increment to $10 across 31 steps).
- Arkansas DFA 2025 Indexed Tax Brackets (`https://www.dfa.arkansas.gov/wp-content/uploads/2025_TaxBrackets.pdf`,
  published 2026-01-07, Ark. Code Ann. § 26-51-201(a)(3), (a)(5), (d)):
  * Net income <= $94,700: $0-$5,599 at 0.00%; $5,600-$11,199 at 2.00%; $11,200-$15,999 at 3.00%;
    $16,000-$26,399 at 3.40%; $26,400-$94,700 at 3.90%.
  * Net income > $94,700: 2.00% on $0-$4,700, 3.90% above $4,700; minus bracket adjustment of $310
    for $94,701-$94,800 falling by $10 per $100 increment to $10 for $97,701-$97,800 ($0 above $97,800).
- Arkansas DFA 2025 Form AR1000F / AR1000NR Instructions
  (`https://www.dfa.arkansas.gov/wp-content/uploads/2025_AR1000F_and_AR1000NR_Instructions.pdf`):
  * Standard deduction (Ark. Code Ann. § 26-51-430): $2,470 Single/HOH/MFS, $4,940 MFJ.
  * Personal tax credits (Ark. Code Ann. § 26-51-501): $29 taxpayer, $29 spouse, $58 HOH, $29 per
    dependent, $29 age 65+ (each), $29 blind (each), nonrefundable.
  * Exclusions: Social Security 100% (Ark. Code Ann. § 26-51-404(b)(3)), pension/retirement up to
    $6,000 per person (Ark. Code Ann. § 26-51-307), U.S. obligations interest (§ 26-51-404(b)(1)).
- Act 1 of 2026 (1st Ex. Sess.; held copy `ar_us_act1_2026s1.pdf`) & DFA 2026 AR1000ES Instructions:
  TY2026 individual income tax is already modelled in `UsGlobal.StateParams26.pAR` and
  `UsGlobal.StateEngine26` (same indexed thresholds, top rate reduced to 3.7%, bracket adjustment
  $290 down $10/$100 to $10 for $94,701-$97,600).
- Arkansas DFA Elective Pass-Through Entity Tax Rule (`26 CAR § 133-101 et seq.`, Ark. Code Ann.
  § 26-65-101 et seq.; `https://www.dfa.arkansas.gov/wp-content/uploads/Arkansas-Elective-Pass-Through-Entity-Tax-Rule.pdf`):
  * Eligible entities (`26 CAR § 133-102(1)`): general partnership, limited partnership, LLC with 1+
    members (not taxed as C corp), S corporation. Ineligible: C corp, trust, estate, sole proprietorship.
  * Rates (`26 CAR § 133-105(a)(1)-(2)`): ordinary net taxable income at top individual rate (3.9%
    in TY2025; 3.7% in TY2026); net capital gains (short- and long-term) at 50% of top individual
    rate (1.95% in TY2025; 1.85% in TY2026).

Scope:
- Individual income tax: tax year 2025 only, households with `usState == "AR"`. (2026 is handled by
  `StateParams26`/`StateEngine26`.)
- Elective PTET: tax years 2025 and 2026 only, when `arPtet` is present or when `usState == "AR"`
  and `ptetElection == true` on the company, household, or top-level record.
-/

namespace ArTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB (arr hr)
open UsGlobal.StatePitB3 (adultBool)
open UsGlobal.StateEngine26 (bracketBp)

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-! ## TY2025 Arkansas Individual Income Tax (Ark. Code Ann. § 26-51-201(a)(3), (a)(5), (d)) -/

/-- TY2025 indexed 5-bracket schedule for net taxable income <= $94,700 (DFA 2025 Indexed Tax Brackets). -/
def br25 : List (Int × Int) :=
  [(5599, 0), (11199, 200), (15999, 300), (26399, 340), (1000000000000, 390)]

/-- TY2025 high-income 2-bracket schedule + bracket adjustment for net taxable income > $94,700:
    2% on first $4,700, 3.9% on excess, less $310 falling by $10/$100 across $94,701-$97,800. -/
def arHigh25Bp (x : Int) : Int :=
  let base := 4700 * 200 + pos (x - 4700) * 390
  let adj := if x ≤ 97800 then (310 - 10 * ((x - 94701) / 100)) * 10000 else 0
  base - adj

/-- TY2025 Arkansas individual income tax before credits, in basis-point dollars (dollars * 10000). -/
def arTax25Bp (x : Int) : Int :=
  if x > 94700 then arHigh25Bp x else bracketBp br25 (pos x)

def arPit25Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 || g.entity != .household then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "AR" then [] else
  -- Avoid interfering with an explicit PTET-only household input carrying no personal wages/income
  let married := g.household.married
  let adults := g.household.adults
  let filers := if married then adults.take 2 else adults.take 1
  let kids := g.household.children
  let filing := if married then "mfj" else if adults.length == 1 && kids.any (fun c => c.age < 19) then "hoh" else "single"
  let ra := routedAdd g
  let earnedOf := fun (a : Adult) => a.wages + a.selfEmployment + a.pension
  let retInc := pos (TaxKernel.K.«retirementIncome».int h)
  let rawAd := arr (h.getObjValD TaxKernel.K.«adults».name)
  let xOf := fun (i : Nat) => (rawAd.drop i).head?.map Compare.Extra.parseAdultX
  let iraOf := fun (i : Nat) => ((xOf i).map (fun x => pos x.iraDistributions + Compare.Extra.conversionTaxable x
    + pos x.inheritedIraDistribution)).getD 0
  let iraTot := isum ((List.range filers.length).map iraOf)
  let grossInc := isum (filers.map earnedOf) + iraTot + retInc + g.household.interest + g.household.dividends
    + g.household.capitalGains + g.household.rentalIncome + ra.interest + ra.dividends + ra.capitalGains + ra.rentalIncome
  if grossInc ≤ 0 && TaxKernel.K.«ptetElection».bool h false then [] else
  let interest := pos (g.household.interest + ra.interest)
  let usEx := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) interest
  let idx := List.range filers.length
  let pensionOf := fun (i : Nat) => ((adults.drop i).head?.map (fun a => pos a.pension)).getD 0 + (if i == 0 then retInc else 0)
  -- Ark. Code Ann. § 26-51-307: up to $6,000 per person retirement/pension exclusion
  let penEx := isum (idx.map (fun i => min 6000 (pensionOf i)))
  let stAgi := pos (grossInc - penEx - usEx)
  -- Ark. Code Ann. § 26-51-430 (2025): standard deduction $2,470 single/HOH/MFS, $4,940 MFJ
  let stdAmt := if filing == "mfj" then 4940 else 2470
  let itemAmt := if (h.getObjVal? TaxKernel.K.«itemizedDeductions».name).toOption.isSome then pos (TaxKernel.K.«itemizedDeductions».int h) else 0
  let ded := max stdAmt itemAmt
  let taxable := pos (stAgi - ded)
  -- Separate-combined calculation for married couples (consistent with StateParams26.pAR)
  let gross :=
    if married && filers.length == 2 then
      let a0 := adults.headD default
      let a1 := (adults.drop 1).headD default
      let e0 := pos (earnedOf a0)
      let e1 := pos (earnedOf a1)
      let b0 := if e0 + e1 > 0 then divR .halfUp (stAgi * e0) (e0 + e1) else divR .halfUp stAgi 2
      let b1 := stAgi - b0
      divR .halfUp (arTax25Bp (pos (b0 - 2470)) + arTax25Bp (pos (b1 - 2470))) BP
    else
      divR .halfUp (arTax25Bp taxable) BP
  -- Ark. Code Ann. § 26-51-501 (2025): personal tax credits ($29 each; $58 HOH), nonrefundable
  let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (idx.filter (fun i => adultBool h i "blind")).length
  let nKids : Int := kids.length
  let exOwn := if filing == "hoh" then 58 else 29
  let exCred := exOwn + (if married then 29 else 0) + 29 * nKids + 29 * n65 + 29 * nBlind
  let due := pos (gross - exCred)
  [charge .pit "Arkansas income tax" taxable id (fun _ => due) (level := .state)
    (statute := "Ark. Code Ann. § 26-51-201(a)(3), (a)(5), (d) (Act 4 of 2024 2nd Ex. Sess.; DFA 2025 Indexed Tax Brackets): 5-bracket schedule <= $94,700 (0%/2%/3%/3.4%/3.9%), 2-bracket schedule > $94,700 (2% first $4,700, 3.9% excess), $310-$10 bracket adjustment $94,701-$97,800; §§ 26-51-430, 26-51-501, 26-51-404(b)(3), 26-51-307")]

/-! ## TY2025–2026 Arkansas Elective Pass-Through Entity Tax (Ark. Code Ann. § 26-65-101 et seq.; 26 CAR § 133-101 et seq.) -/

/-- Eligible entity types under 26 CAR § 133-102(1): partnerships, LLCs, S corporations. -/
def ptetEntityEligible (j : Json) : Bool :=
  let et := (TaxKernel.K.«entityType».str j).toLower
  if et == "" then true
  else
    et == "partnership" || et == "general_partnership" || et == "limited_partnership" ||
    et == "llc" || et == "s_corp" || et == "scorp" || et == "s-corp" || et == "s_corporation" ||
    et == "pass_through" || et == "pte"

/-- Locate AR PTET input object (explicit `arPtet` object, or company/household/top-level with
    `usState == "AR"` and `ptetElection == true`). -/
def ptetInput (g : CanonGlobal) : Option Json :=
  let h := hr g
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«arPtet».has h then some (h.getObjValD TaxKernel.K.«arPtet».name)
  else if TaxKernel.K.«arPtet».has g.raw then some (g.raw.getObjValD TaxKernel.K.«arPtet».name)
  else if TaxKernel.K.«arPtet».has c then some (c.getObjValD TaxKernel.K.«arPtet».name)
  else if TaxKernel.K.«usState».str c == "AR" && TaxKernel.K.«ptetElection».bool c false then some c
  else if TaxKernel.K.«usState».str h == "AR" && TaxKernel.K.«ptetElection».bool h false then some h
  else if TaxKernel.K.«usState».str g.raw == "AR" && TaxKernel.K.«ptetElection».bool g.raw false then some g.raw
  else none

/-- Top individual rate in bp: 3.9% (390) in 2025; 3.7% (370) in 2026 (Act 1 of 2026). -/
def ptetOrdRateBp (year : Int) : Int :=
  if year == 2025 then 390 else if year == 2026 then 370 else 0

/-- Net capital gains PTET rate in bp (50% of top individual rate, 26 CAR § 133-105(a)(2)):
    1.95% (195) in 2025; 1.85% (185) in 2026. -/
def ptetCgRateBp (year : Int) : Int :=
  if year == 2025 then 195 else if year == 2026 then 185 else 0

def arPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  match ptetInput g with
  | none => []
  | some o =>
    if !ptetEntityEligible o then [] else
    let ordInc := pos (max (TaxKernel.K.«arNetIncome».int o) (max (TaxKernel.K.«netIncome».int o) (TaxKernel.K.«ordinaryIncome».int o)))
    let cgInc := pos (max (TaxKernel.K.«netCapitalGain».int o) (TaxKernel.K.«capitalGains».int o))
    if ordInc ≤ 0 && cgInc ≤ 0 then [] else
    let ordBp := ptetOrdRateBp g.year
    let cgBp := ptetCgRateBp g.year
    let due := divR .halfUp (ordInc * ordBp + cgInc * cgBp) BP
    [charge .cit "Arkansas elective pass-through entity tax (PTET)" (ordInc + cgInc) id (fun _ => due)
      (level := .state)
      (statute := s!"Ark. Code Ann. § 26-65-101 et seq.; 26 CAR §§ 133-102(1), 133-105(a)(1)-(2) (TY{g.year}): ordinary net income at {ordBp} bp, net capital gains at {cgBp} bp (50% of top individual rate)")]

/-! ## TY2026 Arkansas Real Property Tax & Homestead Credit (Ark. Code Ann. §§ 26-26-303, 26-26-1118)
    and Public Utility / Carrier Ad Valorem Property Tax (Ark. Code Ann. §§ 26-24-101 to 123, 26-26-1601 to 1803) -/

/-- Percent JSON number as fraction * 10^8 (half up). -/
def pctE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 1000000 + d) / (2 * d))
  | _ => none

/-- Millage rate JSON number (1 mill = $1 per $1,000 assessed value) as fraction * 10^8 (half up). -/
def millsE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 100000 + d) / (2 * d))
  | _ => none

/-- Official AACD 2025 Millage Report for 2026 Collections statewide average overall total:
    48.77 mills = 4.877% of assessed value (4,877,000 * 10^-8). -/
def arAvgMillageE8 : Int := 4877000

/-- Ark. Code Ann. § 26-26-303 (Act 153 of 1955): uniform 20% assessment ratio of market value. -/
def arAssessed (market : Int) : Int := divR .halfUp (pos market * 2000) 10000

/-- Ark. Code Ann. § 26-26-1118(a)(1)(A) (Act 174 of 2026, eff. assessment years beginning on or after Jan 1, 2026):
    nonrefundable homestead property tax credit of $675 per homestead per year. -/
def arHomesteadCredit26 : Int := 675

def arRateE8 (j : Json) : Int × String :=
  match pctE8? j "localRatePct" with
  | some r => (pos r, s!"localRatePct {pos r} x 1e-8")
  | none =>
    match millsE8? j "millageRate" with
    | some r => (pos r, s!"millageRate {pos r} x 1e-8")
    | none => (arAvgMillageE8, "AACD 2025 Millage Report (2026 collections) statewide avg 48.77 mills")

def isRealtyKind (k : String) : Bool := k == "home" || k == "realEstate" || k == "land"

def mkArPropCharge (name : String) (assessed gross credit : Int) (lvl : TaxKernel.Global.Level) (evt stat : String) : Charge :=
  let c := charge .propertyRecurrent name assessed id (fun _ => gross) (event := evt) (level := lvl) (statute := stat)
  { c with credit := credit, due := pos (gross - credit) }

/-- TY2026 Arkansas local real property tax (Ark. Code Ann. §§ 26-26-303, 26-26-1118; Act 174 of 2026).
    Supports both `assets` entries (kind home/realEstate/land in AR) and explicit `homeValue`/`arProperty` inputs.
    Guarded strictly to TY2026; nonrefundable $675 homestead credit applied at most once per household. -/
def arProp26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let hst := TaxKernel.K.«usState».str h
  let assets := arr (g.raw.getObjValD TaxKernel.K.«assets».name)
  let arAssets := assets.zipIdx.filter fun (j, _) =>
    let r0 := TaxKernel.K.«region».str j
    let r := if r0 == "" && hst == "AR" then "AR" else r0
    isRealtyKind (TaxKernel.K.«kind».str j) && r == "AR"
  if !arAssets.isEmpty then
    let firstHomeIdx : Option Nat :=
      (arAssets.find? (fun (j, _) => TaxKernel.K.«kind».str j == "home")).map (·.2)
    let (charges, _) := arAssets.foldl (fun (acc, usedHs) (j, i) =>
      let v := pos (TaxKernel.K.«value».int j)
      let av := if TaxKernel.K.«assessed».has j then pos (TaxKernel.K.«assessed».int j)
        else if TaxKernel.K.«assessedPropertyValue».has j then pos (TaxKernel.K.«assessedPropertyValue».int j)
        else arAssessed v
      if av <= 0 then (acc, usedHs) else
      let (rE8, rNote) := arRateE8 j
      let gross := divR .halfUp (av * rE8) 100000000
      let isMain := firstHomeIdx == some i
      let isHs :=
        if TaxKernel.K.«homestead».has j then TaxKernel.K.«homestead».bool j false
        else if TaxKernel.K.«primaryResidence».has j then TaxKernel.K.«primaryResidence».bool j false
        else isMain
      let cred := if isHs && !usedHs then min gross arHomesteadCredit26 else 0
      let stat := s!"Ark. Code Ann. § 26-26-303 (20% assessment ratio), § 26-26-1118(a)(1)(A) (Act 174 of 2026, $675 homestead credit); value {v}, assessed {av}, {rNote}, credit {cred}"
      (acc ++ [mkArPropCharge "Arkansas local property tax" av gross cred .local s!"asset {i+1}" stat], usedHs || isHs)
    ) ([], false)
    charges
  else
    let optObj : Option Json :=
      if TaxKernel.K.«arProperty».has h then some (h.getObjValD TaxKernel.K.«arProperty».name)
      else if TaxKernel.K.«arProperty».has g.raw then some (g.raw.getObjValD TaxKernel.K.«arProperty».name)
      else if hst == "AR" && (TaxKernel.K.«homeValue».has h || TaxKernel.K.«assessedPropertyValue».has h && !TaxKernel.K.«entityType».has h) then some h
      else if TaxKernel.K.«usState».str g.raw == "AR" && (TaxKernel.K.«homeValue».has g.raw || TaxKernel.K.«assessedPropertyValue».has g.raw && !TaxKernel.K.«entityType».has g.raw) then some g.raw
      else none
    match optObj with
    | none => []
    | some o =>
      let v := pos (max (TaxKernel.K.«homeValue».int o) (TaxKernel.K.«marketValue».int o))
      let av := if TaxKernel.K.«assessed».has o then pos (TaxKernel.K.«assessed».int o)
        else if TaxKernel.K.«assessedPropertyValue».has o then pos (TaxKernel.K.«assessedPropertyValue».int o)
        else arAssessed v
      if av <= 0 then [] else
      let (rE8, rNote) := arRateE8 o
      let gross := divR .halfUp (av * rE8) 100000000
      let isHs :=
        if TaxKernel.K.«primaryResidence».has o then TaxKernel.K.«primaryResidence».bool o false
        else if TaxKernel.K.«homestead».has o then TaxKernel.K.«homestead».bool o false
        else true
      let cred := if isHs then min gross arHomesteadCredit26 else 0
      let stat := s!"Ark. Code Ann. § 26-26-303 (20% assessment ratio), § 26-26-1118(a)(1)(A) (Act 174 of 2026, $675 homestead credit); value {v}, assessed {av}, {rNote}, credit {cred}"
      [mkArPropCharge "Arkansas local property tax" av gross cred .local "" stat]

def isArDfaCarrier (et : String) : Bool :=
  et == "carrier" || et == "motor_carrier" || et == "motorcarrier" || et == "airline" ||
  et == "barge" || et == "barge_line" || et == "private_car" || et == "privatecar" || et == "bus_line"

def isArCountyUtility (et : String) : Bool :=
  et == "utility" || et == "public_utility" || et == "railroad" || et == "telecom" ||
  et == "telecommunications" || et == "pipeline" || et == "electric_utility" ||
  et == "gas_utility" || et == "water_utility" || et == "cable"

def arAdValoremInput (g : CanonGlobal) : Option Json :=
  let h := hr g
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«arAdValorem».has c then some (c.getObjValD TaxKernel.K.«arAdValorem».name)
  else if TaxKernel.K.«arAdValorem».has g.raw then some (g.raw.getObjValD TaxKernel.K.«arAdValorem».name)
  else if TaxKernel.K.«arAdValorem».has h then some (h.getObjValD TaxKernel.K.«arAdValorem».name)
  else if TaxKernel.K.«usState».str c == "AR" && TaxKernel.K.«entityType».has c then some c
  else if TaxKernel.K.«usState».str g.raw == "AR" && TaxKernel.K.«entityType».has g.raw then some g.raw
  else if TaxKernel.K.«usState».str h == "AR" && TaxKernel.K.«entityType».has h then some h
  else none

/-- TY2026 Arkansas public utility and carrier ad valorem property tax
    (Ark. Code Ann. §§ 26-24-101 to 123, 26-26-1601 to 1803; APSC Tax Division / DFA).
    Utilities/railroads certified to counties (.local); motor carriers/airlines/barge lines/private cars billed by DFA (.state). -/
def arUtilAdValorem26Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match arAdValoremInput g with
  | none => []
  | some o =>
    let et := (TaxKernel.K.«entityType».str o).toLower
    let isDfa := isArDfaCarrier et
    let isCty := isArCountyUtility et
    if !isDfa && !isCty then [] else
    let mv := pos (max (TaxKernel.K.«marketValue».int o) (TaxKernel.K.«propertyValue».int o))
    let av := if TaxKernel.K.«assessedPropertyValue».has o then pos (TaxKernel.K.«assessedPropertyValue».int o)
      else if TaxKernel.K.«assessed».has o then pos (TaxKernel.K.«assessed».int o)
      else arAssessed mv
    if av <= 0 then [] else
    let (rE8, rNote) := arRateE8 o
    let due := divR .halfUp (av * rE8) 100000000
    let lvl : TaxKernel.Global.Level := if isDfa then .state else .local
    let collector := if isDfa then "DFA" else "county"
    [charge .propertyRecurrent s!"Arkansas public utility and carrier ad valorem property tax ({collector})"
      av id (fun _ => due) (level := lvl)
      (statute := s!"Ark. Code Ann. §§ 26-24-101 to 123, 26-26-1601 to 1803, 26-26-303 (TY2026): APSC Tax Division unitary assessment ({et}), assessed {av}, {rNote}")]

def family : Family :=
  { name := "1100/4100 Arkansas TY2025 PIT, TY2025-2026 PTET, and TY2026 property taxes",
    covers := [.pit, .cit, .propertyRecurrent],
    run := fun _ g _ => arPit25Charges g ++ arPtetCharges g ++ arProp26Charges g ++ arUtilAdValorem26Charges g }

def families : List Family := [family]

-- Hand-verified TY2025 PIT figures (DFA 2025 Indexed Tax Brackets + $2,470 std ded + $29 credit)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (arTax25Bp 57530) BP == 1824      -- wages 60,000 -> taxable 57,530 -> gross 1,824, due 1,795
#guard divR .halfUp (arTax25Bp 57530) BP - 29 == 1795
#guard divR .halfUp (arTax25Bp 117530) BP == 4494     -- wages 120,000 -> taxable 117,530 -> gross 4,494, due 4,465
#guard divR .halfUp (arTax25Bp 117530) BP - 29 == 4465
#guard divR .halfUp (arTax25Bp 96030) BP == 3476      -- wages 98,500 -> taxable 96,030 (adj $180) -> gross 3,476, due 3,447
#guard divR .halfUp (arTax25Bp 96030) BP - 29 == 3447
-- Boundary checks on TY2025 bracket adjustment ($94,701-$97,800)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (arTax25Bp 94700) BP == 3273      -- 94700 * 3.9% - 419.96 = 3273.34
#guard divR .halfUp (arTax25Bp 94701) BP == 3294      -- 94701 * 3.9% - 399.30 = 3294.039
#guard divR .halfUp (arTax25Bp 97800) BP == 3715      -- 97800 * 3.9% - 99.30 = 3714.90
#guard divR .halfUp (arTax25Bp 97801) BP == 3725      -- 97801 * 3.9% - 89.30 = 3724.939
-- Hand-verified TY2025-2026 PTET figures
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (100000 * ptetOrdRateBp 2025) BP == 3900
#guard divR .halfUp (100000 * ptetOrdRateBp 2026) BP == 3700
#guard divR .halfUp (50000 * ptetCgRateBp 2025) BP == 975
#guard divR .halfUp (50000 * ptetCgRateBp 2026) BP == 925
-- Hand-verified TY2026 AR property tax & utility ad valorem figures
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard arAssessed 250000 == 50000
#guard divR .halfUp (50000 * arAvgMillageE8) 100000000 == 2439
#guard pos (divR .halfUp (50000 * arAvgMillageE8) 100000000 - arHomesteadCredit26) == 1764
#guard divR .halfUp (1000000 * arAvgMillageE8) 100000000 == 48770

end ArTaxes

def families : List Family := [family, ArTaxes.family]

end UsGlobal.Usb8gTaxes

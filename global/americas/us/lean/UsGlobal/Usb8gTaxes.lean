import UsGlobal.Pit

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
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb8g/ -/

-- snippet 0a23841f
-- USC-ND-0a23841f | N.D.C.C. § 57-51.1-02
def r_0a23841f (g : CanonGlobal) : List Charge :=
  match input g "ndOilExtraction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota oil extraction tax" (pos (intField o "oilExtractionValue")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-51.1-02: 5% of gross value at well; {g.year}")]

-- snippet 1ba5d40a
-- USC-ND-1ba5d40a | N.D.C.C. § 57-51-02
def r_1ba5d40a (g : CanonGlobal) : List Charge :=
  match input g "ndOilGrossProduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota oil gross production tax" (pos (intField o "oilGrossValue")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-51-02: 5% of gross value at well; {g.year}")]

-- snippet 1c1cf914
-- USC-WI-1c1cf914 | Wis. Stat. § 139.76
def r_1c1cf914 (g : CanonGlobal) : List Charge :=
  match input g "wiTobaccoProducts" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin tobacco products tax" (pos (intField o "tobaccoWholesaleDollars")) id (fun x => bpOf x 7100)
       (level := .state) (statute := s!"Wis. Stat. § 139.76(1): 71% manufacturer list price; {g.year}")]

-- snippet 2d84ac9b
-- USC-NV-2d84ac9b | NRS 372 / NRS 374
def r_2d84ac9b (g : CanonGlobal) : List Charge :=
  match input g "nvConsumerUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada consumer use tax" (pos (intField o "useTaxPurchases")) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374: 6.85% base use tax rate; {g.year}")]

-- snippet 3c60ed83
-- USC-WI-3c60ed83 | Wis. Stat. § 77.9972
def r_3c60ed83 (g : CanonGlobal) : List Charge :=
  match input g "wiEvCharging" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin EV charging tax" (pos (intField o "evChargingKwh")) id (fun x => x * 3 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9972: $0.03 per kWh; {g.year}")]

-- snippet 4131d3f7
-- USC-OR-4131d3f7 | ORS 317.061; ORS 318.020
def r_4131d3f7 (g : CanonGlobal) : List Charge :=
  match input g "orCorporateTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Oregon corporate excise and income tax" (pos (intField o "corpTaxableIncome")) id
       (fun x => bpOf (min x 1000000) 660 + bpOf (max (x - 1000000) 0) 760)
       (level := .state) (statute := s!"ORS 317.061; ORS 318.020: 6.6% <=$1M, 7.6% >$1M; {g.year}")]

-- snippet 453c432e
-- USC-OR-453c432e | ORS 323.030, 323.031
def r_453c432e (g : CanonGlobal) : List Charge :=
  match input g "orCigaretteTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 333 / 100)
       (level := .state) (statute := s!"ORS 323.030, 323.031: $3.33 per pack; {g.year}")]

-- snippet 48c9edc5
-- USC-NV-48c9edc5 | tax.nv.gov/tax-types/sales-use-tax/
def r_48c9edc5 (g : CanonGlobal) : List Charge :=
  match input g "nvCarsonCitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Carson City sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Carson City 7.60%); {g.year}")]

-- snippet 56578ad8
-- USC-IA-56578ad8 | Iowa Code ch. 422 (Franchise)
def r_56578ad8 (g : CanonGlobal) : List Charge :=
  match input g "iaFinInstFranchise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa financial institution franchise tax" (pos (intField o "taxableIncome")) id (fun x => bpOf x (if g.year == 2025 then 410 else 380))
       (level := .state) (statute := s!"Iowa Code ch. 422 (Franchise): 4.1% (2025), 3.8% (2026); {g.year}")]

-- snippet 5c7d9dc4
-- USC-WV-5c7d9dc4 | W. Va. Code § 16A-9-1
def r_5c7d9dc4 (g : CanonGlobal) : List Charge :=
  match input g "wvCannabisDispensary" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"West Virginia cannabis dispensary tax" (pos (intField o "grossReceipts")) id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"W. Va. Code § 16A-9-1: 10% medical cannabis gross receipts; {g.year}")]

-- snippet 604ec918
-- USC-NV-604ec918 | tax.nv.gov/tax-types/sales-use-tax/
def r_604ec918 (g : CanonGlobal) : List Charge :=
  match input g "nvDouglasGroupSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Douglas County group sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 710)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Douglas/Elko/Lander/Lincoln/Lyon/Pershing 7.10%); {g.year}")]

-- snippet 74efa39b
-- USC-NV-74efa39b | NRS ch. 363C
def r_74efa39b (g : CanonGlobal) : List Charge :=
  match input g "nvCommerceTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Nevada Commerce Tax" (pos (intField o "nvGrossRevenue")) id (fun x => ((max (x - 4000000) 0) * 128) / 100000)
       (level := .state) (statute := s!"NRS ch. 363C: 0.128% (other/default NAICS) on NV gross revenue over $4,000,000; {g.year}")]

-- snippet 88890279
-- USC-NV-88890279 | tax.nv.gov/tax-types/sales-use-tax/
def r_88890279 (g : CanonGlobal) : List Charge :=
  match input g "nvWashoeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Washoe County sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 8265 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Washoe County 8.265%); {g.year}")]

-- snippet 8daf68c5
-- USC-IA-8daf68c5 | Iowa Code ch. 422 (S Corp BIG)
def r_8daf68c5 (g : CanonGlobal) : List Charge :=
  match input g "iaSCorpBuiltInGain" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Iowa S corporation built-in gains tax" (pos (intField o "builtInGain")) id (fun x => bpOf x 380)
       (level := .state) (statute := s!"Iowa Code ch. 422 (S Corp BIG): 3.8%; {g.year}")]

-- snippet 8ef781a0
-- USC-IA-8ef781a0 | Iowa Code ch. 428A
def r_8ef781a0 (g : CanonGlobal) : List Charge :=
  match input g "iaRealEstateTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Iowa real estate transfer tax" (pos (intField o "consideration")) id (fun x => ((max (x - 500) 0 + 499) / 500) * 80 / 100)
       (level := .state) (statute := s!"Iowa Code ch. 428A: $0.80 per $500 exceeding $500; {g.year}")]

-- snippet 9166cca6
-- USC-ND-9166cca6 | N.D.C.C. § 57-43.3-02(1)
def r_9166cca6 (g : CanonGlobal) : List Charge :=
  match input g "ndAviationFuel" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota aviation fuel tax" (pos (intField o "aviationFuelGallons")) id (fun x => x * 8 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-43.3-02(1): $0.08 per gallon; {g.year}")]

-- snippet 96046175
-- USC-WI-96046175 | Wis. Stat. § 139.02
def r_96046175 (g : CanonGlobal) : List Charge :=
  match input g "wiMaltBeverage" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin fermented malt beverage tax" (pos (intField o "maltBeverageBarrels")) id (fun x => x * 2)
       (level := .state) (statute := s!"Wis. Stat. § 139.02: $2 per 31-gal barrel; {g.year}")]

-- snippet 971dbfa2
-- USC-NV-971dbfa2 | tax.nv.gov/tax-types/sales-use-tax/
def r_971dbfa2 (g : CanonGlobal) : List Charge :=
  match input g "nvClarkLocalOptionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Clark County local option sales tax" (pos (intField o "taxableSales")) id (fun x => x * 1525 / 100000)
       (level := .local) (statute := s!"NV Tax Rate Sheet: Clark County local option sales tax 1.525% above 6.85% base (8.375% total); {g.year}")]

-- snippet 98898771
-- USC-NV-98898771 | tax.nv.gov/tax-types/sales-use-tax/
def r_98898771 (g : CanonGlobal) : List Charge :=
  match input g "nvBaseCountySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada base-rate county sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Esmeralda/Eureka/Humboldt/Mineral 6.85%); {g.year}")]

-- snippet a2716eca
-- USC-NV-a2716eca | tax.nv.gov/tax-types/sales-use-tax/
def r_a2716eca (g : CanonGlobal) : List Charge :=
  match input g "nvWhitePineSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada White Pine County sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 7725 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (White Pine County 7.725%); {g.year}")]

-- snippet a44c4080
-- USC-KY-a44c4080 | KRS 141.040(1)
def r_a44c4080 (g : CanonGlobal) : List Charge :=
  match input g "kyCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kentucky corporation income tax" (pos (intField o "corpNetIncome")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"KRS 141.040(1): 5% flat rate; {g.year}")]

-- snippet a7fea2ec
-- USC-WI-a7fea2ec | Wis. Stat. § 77.981
def r_a7fea2ec (g : CanonGlobal) : List Charge :=
  match input g "wiLocalExpositionFood" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin local exposition food and beverage tax" (pos (intField o "restaurantSales")) id
       (fun x => bpOf x (if boolField o "halfPercent" then 50 else 25))
       (level := .local) (statute := s!"Wis. Stat. § 77.981: 0.25% (or 0.5%) local exposition food/beverage tax; {g.year}")]

-- snippet a9445f38
-- USC-WI-a9445f38 | Wis. Stat. § 71.27
def r_a9445f38 (g : CanonGlobal) : List Charge :=
  match input g "wiCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Wisconsin corporate income and franchise tax" (pos (intField o "corpNetIncome")) id (fun x => bpOf x 790)
       (level := .state) (statute := s!"Wis. Stat. § 71.27: 7.9% flat rate; {g.year}")]

-- snippet aa8b7e82
-- USC-WI-aa8b7e82 | Wis. Stat. § 139.03
def r_aa8b7e82 (g : CanonGlobal) : List Charge :=
  match input g "wiLiquorTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin intoxicating liquor tax" (pos (intField o "liquorLiters")) id (fun x => x * 8586 / 10000)
       (level := .state) (statute := s!"Wis. Stat. § 139.03: 85.86 cents per liter; {g.year}")]

-- snippet b59f5127
-- USC-NV-b59f5127 | tax.nv.gov/tax-types/sales-use-tax/
def r_b59f5127 (g : CanonGlobal) : List Charge :=
  match input g "nvChurchillSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Churchill County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Churchill County 7.60%); {g.year}")]

-- snippet b62ba5c3
-- USC-NV-b62ba5c3 | tax.nv.gov/tax-types/sales-use-tax/
def r_b62ba5c3 (g : CanonGlobal) : List Charge :=
  match input g "nvClarkSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Clark County sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 8375 / 100000)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Clark County 8.375%); {g.year}")]

-- snippet b7528443
-- USC-WV-b7528443 | W. Va. Code § 11-24-4
def r_b7528443 (g : CanonGlobal) : List Charge :=
  match input g "wvCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"West Virginia corporation net income tax" (pos (intField o "taxableIncome")) id (fun x => bpOf x 650)
       (level := .state) (statute := s!"W. Va. Code § 11-24-4: 6.5% rate; {g.year}")]

-- snippet c93e0e12
-- USC-WI-c93e0e12 | Wis. Stat. § 139.31
def r_c93e0e12 (g : CanonGlobal) : List Charge :=
  match input g "wiCigaretteTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin cigarette occupational tax" (pos (intField o "cigarettePacks")) id (fun x => x * 252 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 139.31(1)(a): $2.52 per 20-pack; {g.year}")]

-- snippet d2e96998
-- USC-WV-d2e96998 | W. Va. Code § 8-1-5a
def r_d2e96998 (g : CanonGlobal) : List Charge :=
  match input g "wvMunicipalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"West Virginia municipal sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"W. Va. Code § 8-1-5a: 1% municipal sales and use tax; {g.year}")]

-- snippet db97f622
-- USC-NV-db97f622 | tax.nv.gov/tax-types/sales-use-tax/
def r_db97f622 (g : CanonGlobal) : List Charge :=
  match input g "nvNyeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Nye County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Nye County 7.60%); {g.year}")]

-- snippet e4ee5dce
-- USC-WI-e4ee5dce | Wis. Stat. § 77.994
def r_e4ee5dce (g : CanonGlobal) : List Charge :=
  match input g "wiPremierResort" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin premier resort area tax" (pos (intField o "retailSales")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.994: 0.5% premier resort area tax; {g.year}")]

-- snippet e9af0d3b
-- USC-NE-e9af0d3b | Neb. Rev. Stat. § 77-2734.02(1)(f)-(h)
def r_e9af0d3b (g : CanonGlobal) : List Charge :=
  match input g "neCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Nebraska corporate income tax" (pos (intField o "corporateIncome")) id
       (fun x => bpOf x (if g.year == 2025 then 520 else 455))
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2734.02(1)(f)-(h): 5.20% (2025), 4.55% (2026); {g.year}")]

-- snippet ec71404c
-- USC-WV-ec71404c | W. Va. Code § 11-10-18
def r_ec71404c (g : CanonGlobal) : List Charge :=
  match input g "wvCorpLateFiling" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"West Virginia corporate late filing addition to tax" (pos (intField o "taxDue")) id (fun x => bpOf x (min (pos (intField o "monthsLate") * 500) 2500))
       (level := .state) (statute := s!"W. Va. Code § 11-10-18: 5% per month, max 25%; {g.year}")]

-- snippet f624b9ea
-- USC-NV-f624b9ea | tax.nv.gov/tax-types/sales-use-tax/
def r_f624b9ea (g : CanonGlobal) : List Charge :=
  match input g "nvStoreySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Storey County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Storey County 7.60%); {g.year}")]

-- snippet f8be7ed9
-- USC-NV-f8be7ed9 | NRS 372 / NRS 374
def r_f8be7ed9 (g : CanonGlobal) : List Charge :=
  match input g "nvStateSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada statewide sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374: 6.85% statewide base rate; {g.year}")]

-- snippet ffaae218
-- USC-WI-ffaae218 | Wis. Stat. § 77.996
def r_ffaae218 (g : CanonGlobal) : List Charge :=
  match input g "wiEconDevSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "grossReceipts" < 4000000 then [] else
    [charge .cit s!"Wisconsin economic development surcharge" (pos (intField o "corpNetIncome")) id
       (fun x => min 9800 (max 25 (if boolField o "isSCorp" then bpOf x 20 else bpOf (bpOf x 790) 300)))
       (level := .state) (statute := s!"Wis. Stat. § 77.996: 3% of gross tax (0.2% S corp), min $25 max $9,800 if >=$4M receipts; {g.year}")]

-- snippet aa33a1d3
-- USC-IA-aa33a1d3 | Iowa Code §§ 423B.1(5)(d), 423B.5(1)
def r_aa33a1d3 (g : CanonGlobal) : List Charge :=
  match input g "iaLocalOptionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Iowa local option sales tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"Iowa Code §§ 423B.1(5)(d), 423B.5(1): 1% local option sales tax; {g.year}")]

def family : Family :=
  { name := "1200 usb8g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_0a23841f g ++ r_1ba5d40a g ++ r_1c1cf914 g ++ r_2d84ac9b g ++ r_3c60ed83 g ++ r_4131d3f7 g ++ r_453c432e g ++ r_48c9edc5 g ++ r_56578ad8 g ++ r_5c7d9dc4 g ++ r_604ec918 g ++ r_74efa39b g ++ r_88890279 g ++ r_8daf68c5 g ++ r_8ef781a0 g ++ r_9166cca6 g ++ r_96046175 g ++ r_971dbfa2 g ++ r_98898771 g ++ r_a2716eca g ++ r_a44c4080 g ++ r_a7fea2ec g ++ r_a9445f38 g ++ r_aa8b7e82 g ++ r_b59f5127 g ++ r_b62ba5c3 g ++ r_b7528443 g ++ r_c93e0e12 g ++ r_d2e96998 g ++ r_db97f622 g ++ r_e4ee5dce g ++ r_e9af0d3b g ++ r_ec71404c g ++ r_f624b9ea g ++ r_f8be7ed9 g ++ r_ffaae218 g ++ r_aa33a1d3 g }

def families : List Family := [family]

end UsGlobal.Usb8gTaxes

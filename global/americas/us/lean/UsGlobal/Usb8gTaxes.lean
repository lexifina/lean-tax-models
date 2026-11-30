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

-- snippet 2d84ac9b
-- USC-NV-2d84ac9b | NRS 372 / NRS 374
def r_2d84ac9b (g : CanonGlobal) : List Charge :=
  match input g "nvConsumerUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada consumer use tax" (pos (intField o "useTaxPurchases")) id (fun x => bpOf x 685)
       (level := .state) (statute := s!"NRS 372 / NRS 374: 6.85% base use tax rate; {g.year}")]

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

-- snippet 604ec918
-- USC-NV-604ec918 | tax.nv.gov/tax-types/sales-use-tax/
def r_604ec918 (g : CanonGlobal) : List Charge :=
  match input g "nvDouglasGroupSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Douglas County group sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 710)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Douglas/Elko/Lander/Lincoln/Lyon/Pershing 7.10%); {g.year}")]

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

-- snippet db97f622
-- USC-NV-db97f622 | tax.nv.gov/tax-types/sales-use-tax/
def r_db97f622 (g : CanonGlobal) : List Charge :=
  match input g "nvNyeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nevada Nye County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 760)
       (level := .local) (statute := s!"NRS 372 / NRS 374; NV Tax Rate Sheet (Nye County 7.60%); {g.year}")]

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

def family : Family :=
  { name := "1200 usb8g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_2d84ac9b g ++ r_48c9edc5 g ++ r_56578ad8 g ++ r_604ec918 g ++ r_88890279 g ++ r_8daf68c5 g ++ r_8ef781a0 g ++ r_971dbfa2 g ++ r_98898771 g ++ r_a2716eca g ++ r_a44c4080 g ++ r_b59f5127 g ++ r_b62ba5c3 g ++ r_db97f622 g ++ r_f624b9ea g ++ r_f8be7ed9 g }

def families : List Family := [family]

end UsGlobal.Usb8gTaxes

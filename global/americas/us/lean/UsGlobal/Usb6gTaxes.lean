import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.Global2.Basket

/-!
# MD, NC: rules added by builder usb6g (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb6gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb6g/ -/

-- snippet 00bd70cc
-- USC-MD-00bd70cc | Md. Code, Tax-Gen. § 12-105(b)(2)(i)-(iii)
def r_00bd70cc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCigarPipeExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cig := pos (TaxKernel.K.«cigarWholesale».int o)
    let prem := pos (TaxKernel.K.«premiumCigarWholesale».int o)
    let pipe := pos (TaxKernel.K.«pipeTobaccoWholesale».int o)
    [charge .excise s!"Maryland cigar and pipe tobacco excise tax" (cig + prem + pipe) id (fun _ => bpOf cig 7000 + bpOf prem 1500 + bpOf pipe 3000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(b)(2)(i)-(iii); {g.year}")]

-- snippet 02db6ebd
-- USC-NC-02db6ebd | N.C. Gen. Stat. § 105-164.4(a)(1b)
def r_02db6ebd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncAircraftSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina aircraft and jet engine sales tax" (pos (TaxKernel.K.«aircraftPrice».int o)) id (fun x => min (bpOf x 475) 2500)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1b); {g.year}")]

-- snippet 03ef1bc4
-- USC-MD-03ef1bc4 | Md. Code, Tax-Gen. § 9-305(a)(2)-(3), (5)
def r_03ef1bc4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdBaseMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (TaxKernel.K.«gasolineGallons».int o)
    let diesel := pos (TaxKernel.K.«dieselGallons».int o)
    [charge .excise s!"Maryland base motor fuel excise tax" (gas + diesel) id (fun _ => (gas * 2350 + diesel * 2425) / 10000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 9-305(a)(2)-(3), (5); {g.year}")]

-- snippet 054a6cc1
-- USC-MD-054a6cc1 | Md. Code, Tax-Gen. § 11-104(h)(2)
def r_054a6cc1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdMarinaDyedDiesel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland marina dyed diesel sales tax" (pos (TaxKernel.K.«marinaDyedDieselReceipts».int o * 945 / 1000)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(h)(2); {g.year}")]

-- snippet 131cac3d
-- USC-NC-131cac3d | N.C. Gen. Stat. § 105-537
def r_131cac3d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncArt46CountySalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«nonAdoptingCounty».bool o then 0 else pos (TaxKernel.K.«taxableSales».int o)
    [charge .salesTax s!"North Carolina Article 46 county sales tax" base id (fun x => bpOf x 25)
       (level := .local) (statute := s!"N.C. Gen. Stat. § 105-537; {g.year}")]

-- snippet 1467edce
-- USC-MD-1467edce | Md. Code, Tax-Gen. §§ 11-101(m)(14)-(15), 11-104(l)
def r_1467edce (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdItSoftwareSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !TaxKernel.K.«afterJun30».bool o then 0 else 300
    [charge .salesTax s!"Maryland IT and software services sales tax" (pos (TaxKernel.K.«itSoftwareServices».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. §§ 11-101(m)(14)-(15), 11-104(l); {g.year}")]

-- snippet 1b1a8ff8
-- USC-CO-1b1a8ff8 | Colo. Rev. Stat. § 39-13-102
def r_1b1a8ff8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coDocumentaryFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Colorado real estate documentary fee" (pos (TaxKernel.K.«consideration».int o)) id
       (fun x => if x <= 500 then 0 else bpOf x 1)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-13-102(2)(a)-(b); {g.year}")]

-- snippet 25af3e8d
-- USC-MD-25af3e8d | Md. Code, Tax-Gen. § 11-403.1
def r_25af3e8d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdMpuItServices» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || TaxKernel.K.«afterJun30».bool o
    let inStatePct := max (100 - pos (TaxKernel.K.«outOfStateUsePct».int o)) 0
    let base := if !afterJun30 || TaxKernel.K.«affiliatedGroupResale».bool o then 0 else pos (TaxKernel.K.«itSoftwareServices».int o) * inStatePct / 100
    [charge .salesTax s!"Maryland multiple points of use IT services sales tax" base id (fun x => bpOf x 300)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-403.1; {g.year}")]

-- snippet 27dd58c1
-- USC-MD-27dd58c1 | Md. Code, Tax-Gen. § 10-730(b), (f)(1)(viii)-(ix), (3)-(4); 2025 Md. Laws Ch. 604
def r_27dd58c1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdFilmProductionCreditCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«mdModifiedIncome».int o)
    let annualCap := if g.year == 2025 then 17500000 else 12000000
    let cred := min (min (pos (TaxKernel.K.«certifiedFilmCredit».int o)) 10000000) annualCap
    let due := max (bpOf inc 825 - cred) 0
    [charge .cit s!"Maryland corporate income tax after film production credit" inc id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 10-730(b), (f)(1)(viii)-(ix), (3)-(4); {g.year}")]

-- snippet 29d7f44b
-- USC-MD-29d7f44b | Md. Code, Tax-Gen. § 11-104(g)(1)-(2)
def r_29d7f44b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdAlcoholSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let alc := pos (TaxKernel.K.«alcoholPurchases».int o)
    let lab := pos (TaxKernel.K.«separateLaborMaterials».int o)
    [charge .salesTax s!"Maryland alcoholic beverage sales tax" (alc + lab) id (fun _ => bpOf alc 900 + bpOf lab 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(g)(1)-(2); {g.year}")]

-- snippet 2ff19b09
-- USC-MD-2ff19b09 | Md. Code, Tax-Gen. § 11-219(d)
def r_2ff19b09 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCyberCloudSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || TaxKernel.K.«afterJun30».bool o
    let base := if !afterJun30 || TaxKernel.K.«qualifiedCyberBusiness».bool o then 0 else pos (TaxKernel.K.«cloudComputingPurchase».int o)
    [charge .salesTax s!"Maryland cloud computing services sales tax" base id (fun x => bpOf x 300)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-219(d); {g.year}")]

-- snippet 2ff1d832
-- USC-NC-2ff1d832 | N.C. Gen. Stat. § 105-228.29
def r_2ff1d832 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncRealEstateExciseExemptCheck» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«willIntestacyGiftOrMerger».bool o
    let consid := if exempt then 0 else pos (TaxKernel.K.«consideration».int o)
    [charge .transactions s!"North Carolina real estate conveyance excise tax" consid id (fun x => if x == 0 then 0 else ((x + 499) / 500))
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-228.29; {g.year}")]

-- snippet 32ea6132
-- USC-NC-32ea6132 | N.C. Gen. Stat. § 105-122(d2)
def r_32ea6132 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSCorpFranchiseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (TaxKernel.K.«ncNetWorth».int o)
    [charge .other s!"North Carolina S-corporation franchise tax" nw id (fun x => 200 + bpOf (max (x - 1000000) 0) 15)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-122(d2); {g.year}")]

-- snippet 33271acc
-- USC-NC-33271acc | NCDOR Sales Tax Rate Notice (eff. July 1, 2026)
def r_33271acc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncMecklenburgAdditionalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year < 2026 || TaxKernel.K.«beforeJul1».bool o then 0 else 100
    [charge .salesTax s!"North Carolina Mecklenburg County additional local sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"NCDOR Sales Tax Rate Notice (eff. July 1, 2026); {g.year}")]

-- snippet 34583a56
-- USC-MD-34583a56 | Md. Code, Tax-Gen. § 11-104(j)(3)-(4)
def r_34583a56 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVapingAndPipesSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let vap := pos (TaxKernel.K.«vapingLiquidSmallContainer».int o)
    let pipes := pos (TaxKernel.K.«tobaccoPipes».int o)
    [charge .salesTax s!"Maryland vaping liquid and tobacco pipes sales tax" (vap + pipes) id (fun _ => bpOf vap 6000 + bpOf pipes 1200)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(j)(3)-(4); {g.year}")]

-- snippet 35c5907d
-- USC-NC-35c5907d | N.C. Gen. Stat. § 105-130.3
def r_35c5907d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCorporateIncomeTax2026» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 then 225 else 200
    [charge .cit s!"North Carolina corporate income tax" (pos (TaxKernel.K.«ncNetIncome».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-130.3; {g.year}")]

-- snippet 3669851a
-- USC-MD-3669851a | Md. Code, Tax-Gen. § 11-104(k)(1)-(2)
def r_3669851a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCannabisSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !TaxKernel.K.«afterJun30».bool o then 900 else 1200
    [charge .salesTax s!"Maryland cannabis sales tax" (pos (TaxKernel.K.«cannabisPurchases».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(k)(1)-(2); {g.year}")]

-- snippet 37c2fbb8
-- USC-NC-37c2fbb8 | N.C. Gen. Stat. § 105-164.13(13)
def r_37c2fbb8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncDrugSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«prescriptionOrInsulin».bool o then 0 else pos (TaxKernel.K.«drugPurchases».int o)
    let rate := 475 + pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"North Carolina drug sales tax" base id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.13(13); {g.year}")]

-- snippet 383fb186
-- USC-MD-383fb186 | Md. Code, Transp. § 13-809(c)(1)(i), (3)(iii); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_383fb186 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVehicleTitlingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := pos (TaxKernel.K.«vehicleFairMarketValue».int o)
    let m := TaxKernel.K.«month».int o
    let rate := if g.year == 2025 && m > 0 && m < 7 then 600 else 650
    let due := if fmv > 0 then max (bpOf fmv rate) 100 else 0
    [charge .excise s!"Maryland motor vehicle titling excise tax" fmv id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-809(c)(1)(i), (3)(iii); {g.year}")]

-- snippet 3b4d7359
-- USC-NC-3b4d7359 | N.C. Gen. Stat. § 105-113.80(b)
def r_3b4d7359 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWineExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let unfort := pos (TaxKernel.K.«unfortifiedWineLiters».int o)
    let fort := pos (TaxKernel.K.«fortifiedWineLiters».int o)
    [charge .excise s!"North Carolina wine excise tax" (unfort + fort) id (fun _ => (unfort * 2634 + fort * 2934) / 10000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.80(b); {g.year}")]

-- snippet 3bc4d835
-- USC-MD-3bc4d835 | Md. Code, Tax-Gen. § 7-203(b)(2)(i)-(iii), (v)-(viii)
def r_3bc4d835 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhFamilyExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«exemptFamilyRelation».bool o then 0 else pos (TaxKernel.K.«amount».int o)
    [charge .estate s!"Maryland collateral inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(b)(2)(i)-(iii), (v)-(viii); {g.year}")]

-- snippet 3d78f0e5
-- USC-MD-3d78f0e5 | Md. Code, Transp. § 13-809(a)(2)-(4); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_3d78f0e5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVehicleTradeInTitling» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (TaxKernel.K.«vehiclePurchasePrice».int o)
    let tradeIn := pos (TaxKernel.K.«tradeInValue».int o)
    let m := TaxKernel.K.«month».int o
    let preJuly2025 := g.year == 2025 && m > 0 && m < 7
    let rate := if preJuly2025 then 600 else 650
    -- O1B 12 Dec 2026: § 13-809(a)(3)(i) "less an allowance for trade–in" (no price limit in the current text);
    -- § 13-809(c)(3)(iii) "the minimum tax imposed under this section shall be $100" (applied from 1 July 2025).
    let allowTradeIn := min tradeIn price
    let floor := if TaxKernel.K.«privateUsedSale».bool o then (if TaxKernel.K.«trailerOrMotorcycle».bool o then 320 else 640) else 0
    let base := max (price - allowTradeIn) floor
    let minTax : Int := if preJuly2025 then 0 else 100
    [charge .excise s!"Maryland vehicle titling tax with trade-in allowance" base id (fun x => max (bpOf x rate) minTax)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-809(a)(2)-(4); {g.year}")]

-- snippet 3dc0ee50
-- USC-IA-3dc0ee50 | Iowa Code §§ 321.105A, 423.14(2)(a)
def r_3dc0ee50 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaNewRegistrationFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Iowa vehicle fee for new registration" (pos (TaxKernel.K.«purchasePrice».int o)) id
       (fun x => 10 + bpOf x 500)
       (level := .state) (statute := s!"Iowa Code §§ 321.105A, 423.14(2)(a); {g.year}")]

-- snippet 3f0ce858
-- USC-NC-3f0ce858 | N.C. Gen. Stat. § 105-164.4I
def r_3f0ce858 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncRepairServicesSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := 475 + pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"North Carolina repair and maintenance services sales tax" (pos (TaxKernel.K.«repairServices».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4I; {g.year}")]

-- snippet 402e0f19
-- USC-NC-402e0f19 | N.C. Gen. Stat. § 105-228.30(a)
def r_402e0f19 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncRealEstateExciseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let v := pos (TaxKernel.K.«realEstateTransferValue».int o)
    let units := if v > 0 then (v + 499) / 500 else 0
    [charge .transactions s!"North Carolina real estate excise conveyance tax" v id (fun _ => units)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-228.30(a); {g.year}")]

-- snippet 41400058
-- USC-CO-41400058 | Colo. Rev. Stat. §§ 39-26-106, 39-26-202
def r_41400058 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coStateSalesUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Colorado state sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 290)
       (level := .state) (statute := s!"Colo. Rev. Stat. §§ 39-26-106(1)(a)(II), 39-26-202(1)(b); {g.year}")]

-- snippet 451fbbb5
-- USC-MD-451fbbb5 | Md. Code, Tax-Gen. § 11-206(g)
def r_451fbbb5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVendingSnackSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || TaxKernel.K.«afterJun30».bool o
    let gross := pos (TaxKernel.K.«vendingSnackSales».int o - pos (TaxKernel.K.«exemptMilkFruitVegYogurt».int o))
    let base := if afterJun30 then gross * 945 / 1000 else 0
    [charge .salesTax s!"Maryland vending machine snack food sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-206(g); {g.year}")]

-- snippet 4b3ac7b2
-- USC-NC-4b3ac7b2 | N.C. Gen. Stat. § 105-187.3(a1)
def r_4b3ac7b2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCommercialHighwayUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := max (pos (TaxKernel.K.«commercialVehiclePrice».int o) - pos (TaxKernel.K.«tradeInValue».int o)) 0
    [charge .excise s!"North Carolina commercial vehicle highway use tax" netVal id (fun x => min (bpOf x 300) 2000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.3(a1); {g.year}")]

-- snippet 4d9f675f
-- USC-MD-4d9f675f | Md. Code, Tax-Gen. § 11-104(b)
def r_4d9f675f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVendingSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland vending machine sales tax" (pos (TaxKernel.K.«vendingGrossReceipts».int o * 945 / 1000)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(b); {g.year}")]

-- snippet 4e4d0ef9
-- USC-NC-4e4d0ef9 | S.L. 1991-594; Wake County Major Facilities Ordinance
def r_4e4d0ef9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeOccupancyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina Wake County room occupancy tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => bpOf x 600)
       (level := .local) (statute := s!"S.L. 1991-594; Wake County Major Facilities Ordinance; {g.year}")]

-- snippet 4ecc87ae
-- USC-NC-4ecc87ae | N.C. Gen. Stat. § 105-164.13B
def r_4ecc87ae (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncQualifyingFoodSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina local food sales tax" (pos (TaxKernel.K.«grocerySales».int o)) id (fun x => bpOf x 200)
       (level := .local) (statute := s!"N.C. Gen. Stat. § 105-164.13B; {g.year}")]

-- snippet 5066e8cb
-- USC-NC-5066e8cb | N.C. Gen. Stat. § 105-164.4(a)(7)
def r_5066e8cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSpirituousLiquorSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina spirituous liquor sales tax" (pos (TaxKernel.K.«liquorPurchases».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(7); {g.year}")]

-- snippet 50e3db8e
-- USC-NC-50e3db8e | N.C. Gen. Stat. § 105-187.90
def r_50e3db8e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncTransportationCommerce» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«sharedRide».bool o then 100 else 150
    [charge .excise s!"North Carolina transportation commerce tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"N.C. Gen. Stat. §§ 105-187.90, 105-187.91(a); {g.year}")]

-- snippet 513633e9
-- USC-MN-513633e9 | Minn. Stat. § 295.81
def r_513633e9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnCannabisTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«medical».bool o then 0 else 1500
    [charge .excise s!"Minnesota cannabis gross receipts tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Minn. Stat. § 295.81 subd. 2(a); {g.year}")]

-- snippet 540f072a
-- USC-ND-540f072a | N.D.C.C. Ch. 57-39.6
def r_540f072a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAlcoholGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota alcoholic beverage gross receipts tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.6-02; {g.year}")]

-- snippet 54af37ab
-- USC-MD-54af37ab | Md. Code, Tax-Gen. § 7-304(b)(1)(ii), (b)(2)
def r_54af37ab (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdEstateInhCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (TaxKernel.K.«estateAmount».int o)
    let inhPaid := pos (TaxKernel.K.«mdInheritanceTaxPaid».int o)
    let grossTax := bpOf (max (est - 5000000) 0) 1600
    let totGross := pos (TaxKernel.K.«totalGrossEstate».int o)
    let mdSitus := pos (TaxKernel.K.«mdSitusEstate».int o)
    let appTax := if TaxKernel.K.«nonresident».bool o && totGross > 0 then grossTax * mdSitus / totGross else grossTax
    let netTax := max (appTax - inhPaid) 0
    [charge .estate s!"Maryland estate tax net of inheritance tax" est id (fun _ => netTax)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-304(b)(1)(ii), (b)(2); {g.year}")]

-- snippet 5704a9e9
-- USC-MD-5704a9e9 | Md. Code, Tax-Gen. § 7-309(c)(2)-(4)
def r_5704a9e9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdEstateAgProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (TaxKernel.K.«estateAmount».int o)
    let ag := min (pos (TaxKernel.K.«qualifiedAgProperty».int o)) est
    let fullTax := bpOf (max (est - 5000000) 0) 1600
    let c2Tax := bpOf (max (est - min ag 5000000 - 5000000) 0) 1600
    let agTax :=
      if ag > 5000000 then
        min c2Tax (bpOf (max (est - ag - 5000000) 0) 1600 + bpOf (ag - 5000000) 500)
      else c2Tax
    let due := if TaxKernel.K.«ceasedFarmingWithin10Yrs».bool o then max (fullTax - agTax) 0 else agTax
    [charge .estate s!"Maryland agricultural estate tax" est id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-309(c)(2)-(4); {g.year}")]

-- snippet 590a8211
-- USC-ND-590a8211 | N.D.C.C. Ch. 57-40.2
def r_590a8211 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndWatercraftUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota watercraft use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1(1); {g.year}")]

-- snippet 597dac17
-- USC-NC-597dac17 | Wake County FY27 Fire Tax District Ordinance
def r_597dac17 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeFireDistrictPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«outsideFireTaxDistrict».bool o then 0 else pos (TaxKernel.K.«assessedValue».int o)
    [charge .propertyRecurrent s!"North Carolina Wake County fire tax district property tax" base id (fun x => x * 1225 / 1000000)
       (level := .local) (statute := s!"Wake County FY27 Fire Tax District Ordinance; {g.year}")]

-- snippet 59e89c83
-- USC-NC-59e89c83 | N.C. Gen. Stat. § 105-113.126
def r_59e89c83 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSportsWageringTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina interactive sports wagering tax" (pos (TaxKernel.K.«grossSportsWageringRevenue».int o)) id (fun x => bpOf x 1800)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.126; {g.year}")]

-- snippet 5ac4a093
-- USC-NC-5ac4a093 | N.C. Gen. Stat. § 153A-156; Wake County Budget
def r_5ac4a093 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCountyShortTermVehicleRentalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina county short-term vehicle lease gross receipts tax" (pos (TaxKernel.K.«shortTermVehicleRental».int o)) id (fun x => bpOf x 150)
       (level := .local) (statute := s!"N.C. Gen. Stat. § 153A-156; Wake County Budget; {g.year}")]

-- snippet 5b452f29
-- USC-NC-5b452f29 | N.C. Gen. Stat. § 105-113.80(a)
def r_5b452f29 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncMaltBeverageExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina malt beverage wholesale excise tax" (pos (TaxKernel.K.«beerGallons».int o)) id (fun x => x * 6171 / 10000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.80(a); {g.year}")]

-- snippet 5e629826
-- USC-MD-5e629826 | Md. Code, Transp. § 13-912(b)(1)-(3); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_5e629826 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdClassARegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (TaxKernel.K.«shippingWeightLbs».int o)
    let yrs := max (pos (TaxKernel.K.«years».int o)) 1
    let cents := if w <= 3500 then 8050 else if w <= 3700 then 8550 else 15150
    [charge .other s!"Maryland Class A passenger car registration fee" w id (fun _ => yrs * cents / 100)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-912(b)(1)-(3); {g.year}")]

-- snippet 5f5e7305
-- USC-NC-5f5e7305 | N.C. Gen. Stat. § 105-122(d2) (eff. taxable years beginning on or after Jan. 1, 2025: $1.50/$1,000
-- capped at $500 on first $1,000,000 + $1.50/$1,000 excess, minimum $200)
def r_5f5e7305 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCorporateFranchiseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (TaxKernel.K.«ncNetWorth».int o)
    [charge .other s!"North Carolina corporate franchise tax" nw id
       (fun x =>
         let firstM := min 500 (bpOf (min x 1000000) 15)
         let excess := bpOf (pos (x - 1000000)) 15
         max (firstM + excess) 200)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-122(d2); {g.year}")]

-- snippet 62088218
-- USC-MD-62088218 | Md. Code, Tax-Gen. § 7-309(b)(3)(i)6, (b)(9)
def r_62088218 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdEstateDsue» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (TaxKernel.K.«estateAmount».int o)
    let dsue := pos (TaxKernel.K.«mdDsue».int o)
    let taxable := max (est - (5000000 + dsue)) 0
    [charge .estate s!"Maryland estate tax with DSUE portability" taxable id (fun x => bpOf x 1600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-309(b)(3)(i)6, (b)(9); {g.year}")]

-- snippet 64a5e44e
-- USC-NC-64a5e44e | N.C. Gen. Stat. § 105-113.5
def r_64a5e44e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let cigs := pos (TaxKernel.K.«looseCigarettes».int o)
    [charge .excise s!"North Carolina cigarette excise tax" (packs * 20 + cigs) id (fun _ => (packs * 4500 + cigs * 225) / 10000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.5; {g.year}")]

-- snippet 699859a6
-- USC-NC-699859a6 | N.C. Gen. Stat. § 105-187.61
def r_699859a6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSolidWasteDisposalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina solid waste disposal tax" (pos (TaxKernel.K.«solidWasteTons».int o)) id (fun x => x * 2)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.61; {g.year}")]

-- snippet 6a009be8
-- USC-NC-6a009be8 | N.C. Gen. Stat. § 105-164.4(a)(9)
def r_6a009be8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncElectricityNaturalGasTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«electricityPurchases».int o) + pos (TaxKernel.K.«pipedNaturalGasPurchases».int o)
    [charge .salesTax s!"North Carolina electricity and piped natural gas sales tax" base id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(9); {g.year}")]

-- snippet 6b866ccd
-- USC-NC-6b866ccd | N.C. Gen. Stat. § 105-164.4(a)(1b)
def r_6b866ccd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncBoatSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina boat state sales tax" (pos (TaxKernel.K.«boatPrice».int o)) id (fun x => min (bpOf x 300) 1500)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1b); {g.year}")]

-- snippet 6ba19a1f
-- USC-MD-6ba19a1f | Md. Code, Tax-Gen. § 7-203(a)
def r_6ba19a1f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhPensionAnnuity» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«notFederallyEstateTaxable».bool o then 0 else pos (TaxKernel.K.«amount».int o)
    [charge .estate s!"Maryland inheritance tax on death benefit annuity" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(a); {g.year}")]

-- snippet 6c7092b1
-- USC-CO-6c7092b1 | Colo. Rev. Stat. § 39-26-704
def r_6c7092b1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSalesFoodEnergy» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (TaxKernel.K.«grossPurchases».int o - TaxKernel.K.«exemptFoodEnergy».int o) 0
    [charge .salesTax s!"Colorado sales tax after food and residential energy exemption" (pos taxable) id (fun x => bpOf x 290)
       (level := .state) (statute := s!"Colo. Rev. Stat. §§ 39-26-707(1)(e), 39-26-715(1)(a)(II); {g.year}")]

-- snippet 6ce5e4da
-- USC-IA-6ce5e4da | Iowa Code ch. 452A
def r_6ce5e4da (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«iaMotorFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let millsPerGal := if TaxKernel.K.«diesel».bool o then 325 else 300
    [charge .excise s!"Iowa motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * millsPerGal / 1000)
       (level := .state) (statute := s!"Iowa Code ch. 452A; {g.year}")]

-- snippet 6e653602
-- USC-MD-6e653602 | Md. Code, Tax-Gen. § 7-203(l)(2)-(3)
def r_6e653602 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhAgEasement» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«nieceOrNephew».bool o && TaxKernel.K.«perpetualAgEasement».bool o && !TaxKernel.K.«farmingCeasedWithin10Yrs».bool o
    let base := if exempt then 0 else pos (TaxKernel.K.«amount».int o)
    [charge .estate s!"Maryland agricultural easement inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(l)(2)-(3); {g.year}")]

-- snippet 6e909639
-- USC-MD-6e909639 | Md. Code, Tax-Gen. § 10-105(b)
def r_6e909639 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCorporateIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Maryland corporate income tax" (pos (TaxKernel.K.«mdModifiedIncome».int o)) id (fun x => bpOf x 825)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 10-105(b); {g.year}")]

-- snippet 724e63ee
-- USC-NC-724e63ee | N.C. Gen. Stat. § 105-130.4(i)
def r_724e63ee (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSingleSalesApportionedCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inc := pos (TaxKernel.K.«everywhereNetIncome».int o)
    let ncR := pos (TaxKernel.K.«ncReceipts».int o)
    let totR := pos (TaxKernel.K.«totalReceipts».int o)
    let appInc := if totR > 0 then inc * ncR / totR else inc
    let rate := if g.year == 2025 then 225 else 200
    [charge .cit s!"North Carolina apportioned corporate income tax" appInc id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-130.4(i); {g.year}")]

-- snippet 73263a70
-- USC-MD-73263a70 | Md. Code, Tax-Gen. § 7-203(k)(2)-(3)
def r_73263a70 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhDomesticPartner» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«registeredDomesticPartner».bool o || TaxKernel.K.«domesticPartnerJointResidence».bool o then 0 else pos (TaxKernel.K.«amount».int o)
    [charge .estate s!"Maryland inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(k)(2)-(3); {g.year}")]

-- snippet 73558879
-- USC-NC-73558879 | N.C. Gen. Stat. § 105-164.4(a)(1a)
def r_73558879 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncManufacturedHomeSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina manufactured home state sales tax" (pos (TaxKernel.K.«manufacturedHomePrice».int o)) id (fun x => bpOf x 475)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1a); {g.year}")]

-- snippet 736c148c
-- USC-MD-736c148c | Md. Code, Corps. & Ass'ns § 1-203.3(b)(1)(i)
def r_736c148c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdAnnualReportFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee := if TaxKernel.K.«exempt».bool o then 0 else if TaxKernel.K.«familyFarm».bool o then 100 else 300
    [charge .other s!"Maryland entity annual report filing fee" (pos (TaxKernel.K.«filings».int o)) id (fun x => x * fee)
       (level := .state) (statute := s!"Md. Code, Corps. & Ass'ns §§ 1-203(b)(3)(ii), 1-203.3; {g.year}")]

-- snippet 78c24c5b
-- USC-MD-78c24c5b | Md. Code, Tax-Gen. § 9-305(a)(1), (4)
def r_78c24c5b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdAviationFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland aviation motor fuel excise tax" (pos (TaxKernel.K.«aviationFuelGallons».int o)) id (fun x => x * 7 / 100)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 9-305(a)(1), (4); {g.year}")]

-- snippet 7b950f98
-- USC-NC-7b950f98 | N.C. Gen. Stat. § 105-187.5
def r_7b950f98 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncAlternateVehicleLeaseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let shortTerm := pos (TaxKernel.K.«shortTermVehicleRental».int o)
    let sub := pos (TaxKernel.K.«vehicleSubscription».int o)
    [charge .excise s!"North Carolina alternate vehicle lease gross receipts tax" (shortTerm + sub) id (fun _ => bpOf shortTerm 800 + bpOf sub 500)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.5; {g.year}")]

-- snippet 7c0da77e
-- USC-NC-7c0da77e | N.C. Gen. Stat. § 105-164.4(a)(4c)
def r_7c0da77e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncTelecomSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina telecommunications sales tax" (pos (TaxKernel.K.«telecomPurchases».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(4c); {g.year}")]

-- snippet 7e2bbc98
-- USC-MD-7e2bbc98 | Md. Code, Tax-Gen. § 11-104(a)(1)-(2)
def r_7e2bbc98 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdSalesUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland sales and use tax" (pos (TaxKernel.K.«taxablePrice».int o)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(a)(1)-(2); {g.year}")]

-- snippet 7e3dba9c
-- USC-CO-7e3dba9c | Colo. Rev. Stat. § 42-3-107
def r_7e3dba9c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSpecificOwnershipTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let yr := max 1 (TaxKernel.K.«serviceYear».int o)
    [charge .other s!"Colorado vehicle specific ownership tax" (pos (TaxKernel.K.«msrp».int o)) id
       (fun x =>
         let tv := x * 85 / 100
         if yr == 1 then bpOf tv 210
         else if yr == 2 then bpOf tv 150
         else if yr == 3 then bpOf tv 120
         else if yr == 4 then bpOf tv 90
         else if yr <= 9 then bpOf tv 45
         else 3)
       (level := .local) (statute := s!"Colo. Rev. Stat. § 42-3-107(9)(a), (10)(a); {g.year}")]

-- snippet 8659776e
-- USC-MD-8659776e | Md. Code, Tax-Gen. § 11-214.1(b)(1)-(2)
def r_8659776e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdBullionSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (TaxKernel.K.«bullionPurchase».int o)
    let afterJun30 := g.year >= 2026 || TaxKernel.K.«afterJun30».bool o
    let exempt := if afterJun30 then (amt > 1000 && TaxKernel.K.«atBaltimoreConventionCenter».bool o) else (amt > 1000)
    let base := if exempt then 0 else amt
    [charge .salesTax s!"Maryland precious metal bullion sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-214.1(b)(1)-(2); {g.year}")]

-- snippet 87ef64a4
-- USC-NC-87ef64a4 | Wake County FY27 Solid Waste Ordinance
def r_87ef64a4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeSolidWasteFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"North Carolina Wake County residential waste reduction fee" (pos (TaxKernel.K.«residentialHouseholds».int o)) id (fun x => x * 20)
       (level := .local) (statute := s!"Wake County FY27 Solid Waste Ordinance; {g.year}")]

-- snippet 888cd4d1
-- USC-HI-888cd4d1 | HRS Ch. 243
def r_888cd4d1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiLiquidFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Hawaii motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 16 / 100)
       (level := .state) (statute := s!"HRS § 243-4; {g.year}")]

-- snippet 8a77c9ec
-- USC-MD-8a77c9ec | Md. Code, Tax-Gen. § 7-203(g); Md. Code, Est. & Trusts § 5-601(c)
def r_8a77c9ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhSmallEstate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spouseSole := TaxKernel.K.«soleHeirSurvivingSpouse».bool o
    let threshold := if spouseSole then 100000 else 50000
    let estateVal := pos (TaxKernel.K.«regularEstate@amount».int o)
    let base := if estateVal <= threshold || spouseSole then 0 else estateVal
    [charge .estate s!"Maryland small-estate inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(g); Md. Code, Est. & Trusts § 5-601(c); {g.year}")]

-- snippet 8faa8729
-- USC-NC-8faa8729 | Wake County FY26 & FY27 Adopted Budget Ordinance
def r_8faa8729 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeCountyPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 then 5171 else 5371
    [charge .propertyRecurrent s!"North Carolina Wake County general fund property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * rate / 1000000)
       (level := .local) (statute := s!"Wake County FY26 & FY27 Adopted Budget Ordinance; {g.year}")]

-- snippet 8fb2eab5
-- USC-MD-8fb2eab5 | Md. Code, Tax-Gen. § 11-104(i)
def r_8fb2eab5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdLargePartyGratuity» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if TaxKernel.K.«partySize».int o > 10 then pos (TaxKernel.K.«largePartyMandatoryGratuity».int o) else 0
    [charge .salesTax s!"Maryland mandatory gratuity sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(i); {g.year}")]

-- snippet 8fe78a8d
-- USC-HI-8fe78a8d | HRS Ch. 237D
def r_8fe78a8d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiTransientAccommodations» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 then 1025 else 1100
    [charge .excise s!"Hawaii transient accommodations tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"HRS § 237D-2; {g.year}")]

-- snippet 91e0483a
-- USC-NC-91e0483a | N.C. Gen. Stat. § 105-164.8(b)(9)
def r_91e0483a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncRemoteSellerSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«remoteGrossSales».int o)
    let base := if gross > 100000 then gross else 0
    let rate := 475 + pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"North Carolina remote seller sales tax" base id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.8(b)(9); {g.year}")]

-- snippet 96578aed
-- USC-HI-96578aed | HRS Ch. 245
def r_96578aed (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let centsPerStick := if g.year == 2025 then 16 else 18
    [charge .excise s!"Hawaii cigarette excise tax" (pos (TaxKernel.K.«sticks».int o)) id (fun x => x * centsPerStick / 100)
       (level := .state) (statute := s!"HRS § 245-3(a); {g.year}")]

-- snippet 997fc55a
-- USC-MD-997fc55a | Md. Code, Tax-Gen. § 7-203(c)-(e)
def r_997fc55a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhGraveLifeCharity» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let graveTaxable := max (pos (TaxKernel.K.«graveUpkeep».int o) - 500) 0
    let otherTaxable := if TaxKernel.K.«nonEstateLifeInsurance».bool o || TaxKernel.K.«reciprocalCharity501c3».bool o then 0 else pos (TaxKernel.K.«otherBequest».int o)
    [charge .estate s!"Maryland inheritance tax" (graveTaxable + otherTaxable) id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(c)-(e); {g.year}")]

-- snippet 9f5fb938
-- USC-MD-9f5fb938 | Md. Code, State Gov't § 9-1E-12(b)(1)(ii)-(iv); 2025 Md. Laws Ch. 604, §§ 1, 37
def r_9f5fb938 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdSportsWageringTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (TaxKernel.K.«retailSportsWageringProceeds».int o)
    let mobile := pos (TaxKernel.K.«mobileSportsWageringProceeds».int o)
    let m := TaxKernel.K.«month».int o
    let mobRate := if g.year == 2025 && m > 0 && m < 6 then 1500 else 2000
    [charge .excise s!"Maryland sports wagering proceeds tax" (retail + mobile) id (fun _ => bpOf retail 1500 + bpOf mobile mobRate)
       (level := .state) (statute := s!"Md. Code, State Gov't § 9-1E-12(b)(1)(ii)-(iv); {g.year}")]

-- snippet a040678f
-- USC-NC-a040678f | N.C. Gen. Stat. § 105-113.35(a1)
def r_a040678f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncVaporExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina vapor product excise tax" (pos (TaxKernel.K.«vaporMilliliters».int o)) id (fun x => x * 5 / 100)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.35(a1); {g.year}")]

-- snippet a258ae01
-- USC-MD-a258ae01 | Md. Code, Tax-Gen. § 11-219(b)
def r_a258ae01 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCustomSoftwareSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || TaxKernel.K.«afterJun30».bool o
    let base := if !afterJun30 || TaxKernel.K.«optionalMaintenanceContract».bool o then 0 else pos (TaxKernel.K.«customSoftwarePurchase».int o)
    [charge .salesTax s!"Maryland custom computer software sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-219(b); {g.year}")]

-- snippet a74f36ac
-- USC-MD-a74f36ac | Md. Code, Transp. § 13-809(c)(2), (3)(i)
def r_a74f36ac (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdVehicleTitlingCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := pos (TaxKernel.K.«vehicleFairMarketValue».int o)
    let m := TaxKernel.K.«month».int o
    let rate := if g.year == 2025 && m > 0 && m < 7 then 600 else 650
    let gross := bpOf fmv rate
    let mdSalesPaid := pos (TaxKernel.K.«priorMdSalesTaxPaid».int o)
    let days := pos (TaxKernel.K.«newResidentDays».int o)
    let outPaid := if days > 0 && days <= 60 then pos (TaxKernel.K.«outOfStateVehicleTaxPaid».int o) else 0
    let due := max (gross - mdSalesPaid - outPaid) 0
    [charge .excise s!"Maryland vehicle titling differential tax" fmv id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-809(c)(2), (3)(i); {g.year}")]

-- snippet a9e30f24
-- USC-MD-a9e30f24 | Md. Code, Tax-Prop. § 12-103(c), (d)
def r_a9e30f24 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdStateRecordationTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let bond := pos (TaxKernel.K.«publicServiceBondDebt».int o)
    let merger := pos (TaxKernel.K.«foreignMergerPropertyValue».int o)
    let bondUnits := if bond > 0 then (bond + 499) / 500 else 0
    let mergerUnits := if merger > 0 then (merger + 499) / 500 else 0
    let due := (bondUnits * 55 + mergerUnits * 165) / 100
    [charge .transactions s!"Maryland state-set recordation tax" (bond + merger) id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Tax-Prop. § 12-103(c), (d); {g.year}")]

-- snippet b0b33916
-- USC-NC-b0b33916 | N.C. Gen. Stat. § 105-449.80; S.L. 2026-62
/-- N.C. Gen. Stat. § 105-449.80 rate in mills (tenths of a cent) per gallon, as the Secretary notifies it under
§ 105-449.80(c): NCDOR Motor Fuels Tax Rates (law/nc_dor_motor_fuels_tax_rates_20261211.txt) "01/01/26 - 12/31/26 41.0",
"01/01/25 - 12/31/25 40.3" (cents per gallon). -/
def ncMotorFuelMills (year : Nat) : Int := if year == 2025 then 403 else 410

/-- S.L. 2026-62 (signed 9 October 2026), as the NCDOR Excise Tax Division notice of 12 October 2026 states it
(law/nc_dor_motor_fuel_suspension_notice_20261211_body.txt): "Effective October 10, 2026, through November 30, 2026, the
motor fuel excise tax rate is zero cents (0¢) per gallon or gallon equivalent." As days of 2026 counted from 1 January = 0
(`dayOfYear?`): 10 October = 282 (first day of the suspension), 1 December = 334 (first day after it). -/
def ncFuelSuspensionFirstDay : Nat := 282
def ncFuelSuspensionEndDay : Nat := 334

/-- Gallons taxed at the § 105-449.80 rate. A dated quantity (`date` on the input, else on the line) is taxed at 0¢
when its day falls in the S.L. 2026-62 suspension, at the full rate otherwise; an undated quantity is spread evenly over
2026, the kernel's convention for an undated line under a dated rule (`ExciseRule.scaled`): 313 of 365 days taxed. -/
def ncTaxedGallonsOn (year : Nat) (day : Option Nat) (gallons : Int) : Int :=
  if year != 2026 then gallons else
  match day with
  | some d => if ncFuelSuspensionFirstDay ≤ d ∧ d < ncFuelSuspensionEndDay then 0 else gallons
  | none => scaleDays gallons (daysInYear year - (ncFuelSuspensionEndDay - ncFuelSuspensionFirstDay)) (daysInYear year)

def r_b0b33916 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gallons := pos (TaxKernel.K.«gallons».int o)
    let own := TaxKernel.K.«date».str o
    let day := dayOfYear? g.year (if own == "" then TaxKernel.K.«date».str g.raw else own)
    let taxed := ncTaxedGallonsOn g.year day gallons
    let note := if g.year != 2026 then "" else
      if day.isSome then "; S.L. 2026-62: 0¢ from 10 Oct to 30 Nov 2026"
      else "; S.L. 2026-62: 0¢ from 10 Oct to 30 Nov 2026; undated gallons spread over the year (313/365 taxed)"
    [charge .excise s!"North Carolina motor fuel excise tax" gallons id (fun _ => taxed * ncMotorFuelMills g.year / 1000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-449.80; {g.year}{note}")]

-- provenance: regression (the date strings of the S.L. 2026-62 window map to the day numbers above)
#guard dayOfYear? 2026 "2026-10-10" == some ncFuelSuspensionFirstDay
#guard dayOfYear? 2026 "2026-12-01" == some ncFuelSuspensionEndDay
#guard dayOfYear? 2026 "2026-11-30" == some (ncFuelSuspensionEndDay - 1)

-- snippet b7304159
-- USC-NC-b7304159 | N.C. Gen. Stat. § 105-164.4(a)(15)
def r_b7304159 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncAviationFuelSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina aviation fuel sales tax" (pos (TaxKernel.K.«aviationFuel».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(15); {g.year}")]

-- snippet bb563f08
-- USC-MD-bb563f08 | Md. Code, Tax-Gen. § 11-246
def r_bb563f08 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdQuantumEquipmentSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := (g.year >= 2026 || TaxKernel.K.«afterJun30».bool o) && TaxKernel.K.«umdDiscoveryDistrict».bool o
    let base := if exempt then 0 else pos (TaxKernel.K.«quantumEquipmentPurchase».int o)
    [charge .salesTax s!"Maryland quantum computing equipment sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-246; {g.year}")]

-- snippet bbb2c2c6
-- USC-MD-bbb2c2c6 | Md. Code, Tax-Gen. § 11-104(j)(2)
def r_bbb2c2c6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdEsdSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !TaxKernel.K.«afterJun30».bool o then 1200 else 2000
    [charge .salesTax s!"Maryland electronic smoking devices sales tax" (pos (TaxKernel.K.«esdPurchases».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(j)(2); {g.year}")]

-- snippet bc6dac28
-- USC-MD-bc6dac28 | Md. Code, Tax-Gen. § 12-105(b)(1)
def r_bc6dac28 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdOtpExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland other tobacco products excise tax" (pos (TaxKernel.K.«otherTobaccoWholesale».int o)) id (fun x => bpOf x 6000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(b)(1); {g.year}")]

-- snippet bfdbb494
-- USC-NC-bfdbb494 | N.C. Gen. Stat. § 105-187.21
def r_bfdbb494 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWhiteGoodsDisposal» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina white goods disposal tax" (pos (TaxKernel.K.«units».int o)) id (fun x => x * 3)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.21; {g.year}")]

-- snippet c23961c9
-- USC-MD-c23961c9 | Md. Code, State Gov't § 9-1A-27(d)(1); 2025 Md. Laws Ch. 604, §§ 1, 37
def r_c23961c9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdTableGameTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- Md. Code, State Gov't § 9-1A-27(d)(1) (current text, mgaleg.maryland.gov, fetched 2026-12-11 and 2026-12-12): "Each video
    -- lottery operation licensee shall retain 80% of the proceeds of table games" (5 % local + 15 % Education Trust Fund):
    -- 20 % for every month; the 25 % from June 2025 had no basis in the in-force text (A21, 12 Dec 2026)
    let rate := 2000
    [charge .excise s!"Maryland table game proceeds tax" (pos (TaxKernel.K.«tableGameProceeds».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, State Gov't § 9-1A-27(d)(1): licensee retains 80 %; {g.year}")]

-- snippet c8c3fdd0
-- USC-NC-c8c3fdd0 | N.C. Gen. Stat. § 105-164.4(a)(1)
def r_c8c3fdd0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncRetailSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina general state sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 475)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1); {g.year}")]

-- snippet cc6583b9
-- USC-NC-cc6583b9 | N.C. Gen. Stat. § 105-187.16
def r_cc6583b9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncScrapTireDisposalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«beadUnder20».bool o then 200 else 100
    [charge .excise s!"North Carolina scrap tire disposal tax" (pos (TaxKernel.K.«newTireSales».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.16; {g.year}")]

-- snippet cd582158
-- USC-MD-cd582158 | Md. Code, Tax-Prop. § 13-203(b)(2)
def r_cd582158 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdFirstTimeBuyerTransferTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«firstTimeMdHomebuyer».bool o && TaxKernel.K.«principalResidence».bool o then 25 else 50
    [charge .transactions s!"Maryland first-time homebuyer state transfer tax" (pos (TaxKernel.K.«realPropertyTransferConsideration».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Prop. § 13-203(b)(2); {g.year}")]

-- snippet cdb561c8
-- USC-MD-cdb561c8 | Md. Code, Tax-Prop. § 13-203(a)(1), (a-1)
def r_cdb561c8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdStateTransferTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Maryland state real property transfer tax" (pos (TaxKernel.K.«realPropertyTransferConsideration».int o)) id (fun x => bpOf x 50)
       (level := .state) (statute := s!"Md. Code, Tax-Prop. § 13-203(a)(1), (a-1); {g.year}")]

-- snippet cecbda76
-- USC-NC-cecbda76 | N.C. Gen. Stat. § 105-113.80(c)
def r_cecbda76 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncSpirituousLiquorExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina spirituous liquor excise tax" (pos (TaxKernel.K.«abcLiquorSales».int o)) id (fun x => bpOf x 3000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.80(c); {g.year}")]

-- snippet d56584bf
-- USC-MD-d56584bf | Md. Code, Transp. §§ 13-936(a)(1), (d), (i), 13-939.1; 2025 Md. Laws Ch. 604, §§ 2, 33
def r_d56584bf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdClassLHistoricRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let my := pos (TaxKernel.K.«modelYear».int o)
    let yrs := max (pos (TaxKernel.K.«years».int o)) 1
    let due := if my > 0 && my <= 1999 then yrs * 5550 / 100 else 0
    [charge .other s!"Maryland Class L historic vehicle registration fee" my id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Transp. §§ 13-936(a)(1), (d), (i), 13-939.1; {g.year}")]

-- snippet d7196044
-- USC-MD-d7196044 | Md. Code, Tax-Gen. § 7-203(h)-(j)
def r_d7196044 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdInhGovProbateHolocaust» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (TaxKernel.K.«bequestAmount».int o)
    let exemptAmt := pos (TaxKernel.K.«postDeathProbateIncome».int o) + pos (TaxKernel.K.«holocaustRestitution».int o)
    let base := if TaxKernel.K.«mdOrLocalGov».bool o then 0 else pos (gross - exemptAmt)
    [charge .estate s!"Maryland inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(h)-(j); {g.year}")]

-- snippet d96b182c
-- USC-NC-d96b182c | N.C. Gen. Stat. § 105-130.5(a)(15f)
def r_d96b182c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncBonusDepreciationCit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fedInc := pos (TaxKernel.K.«federalTaxableIncome».int o)
    let bonus := pos (TaxKernel.K.«federalBonusDepreciation».int o)
    let priorPool := pos (TaxKernel.K.«priorBonusAddbackPool».int o)
    let modInc := max (fedInc + bpOf bonus 8500 - priorPool / 5) 0
    let rate := if g.year == 2025 then 225 else 200
    [charge .cit s!"North Carolina corporate bonus depreciation addback tax" modInc id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-130.5(a)(15f); {g.year}")]

-- snippet d9c800a3
-- USC-NC-d9c800a3 | N.C. Gen. Stat. § 105-120.2(b)
-- Law fix (A14, 12 Dec 2026): § 105-120.2(b) as in force for taxable years beginning on or after 1 Jan 2025 charges
-- "$1.50 per $1,000 of its tax base with a maximum of five hundred dollars ($500.00) for the first one million dollars"
-- (us/law/nc_gs_0105-0120-0002_gl_20261212.txt); the $500 cap on the first $1,000,000 was missing.
def r_d9c800a3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncHoldingCompanyFranchiseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nw := pos (TaxKernel.K.«ncNetWorth».int o)
    [charge .other s!"North Carolina holding company franchise tax" nw id
       (fun x => min (max (min 500 (bpOf (min x 1000000) 15) + bpOf (pos (x - 1000000)) 15) 200) 150000)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-120.2(b); {g.year}")]

-- snippet db0fb820
-- USC-NC-db0fb820 | N.C. Gen. Stat. § 105-130.3
def r_db0fb820 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCorporateIncomeTax2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 then 225 else 200
    [charge .cit s!"North Carolina corporate income tax" (pos (TaxKernel.K.«ncNetIncome».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-130.3; {g.year}")]

-- snippet dc0f6b27
-- USC-MD-dc0f6b27 | Md. Code, Tax-Gen. § 12-105(a)(1)-(2)
def r_dc0f6b27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks20».int o)
    let extra := pos (TaxKernel.K.«extraCigarettes».int o)
    [charge .excise s!"Maryland cigarette tobacco tax" (packs + extra) id (fun _ => packs * 5 + extra * 25 / 100)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(a)(1)-(2); {g.year}")]

-- snippet de457282
-- USC-MN-de457282 | Minn. Stat. § 290.06 subd. 1
def r_de457282 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnCorporateFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Minnesota corporate franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id (fun x => bpOf x 980)
       (level := .state) (statute := s!"Minn. Stat. § 290.06 subd. 1; {g.year}")]

-- snippet df5b8782
-- USC-NC-df5b8782 | N.C. Gen. Stat. § 105-164.4(a)(3)
def r_df5b8782 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncAccommodationsSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina accommodations state sales tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => bpOf x 475)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(3); {g.year}")]

-- snippet e178fbc7
-- USC-MD-e178fbc7 | Md. Code, Transp. §§ 13-916(b), 13-917; 2025 Md. Laws Ch. 604, §§ 2, 33
def r_e178fbc7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdClassETruckRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gvw := pos (TaxKernel.K.«grossVehicleWeightLbs».int o)
    let sw := pos (TaxKernel.K.«shippingWeightLbs».int o)
    let m := TaxKernel.K.«month».int o
    let preJuly2025 := g.year == 2025 && m > 0 && m < 7
    let cents :=
      if gvw <= 7000 then
        -- O1B 12 Dec 2026: § 13-917 is by "maximum gross vehicle weight": 3,500 or less; more than 3,500 but not
        -- more than 5,000; more than 5,000 ($83.75/$93.75/$108.75 before 1 July 2025; $93.75/$98.75/$138.75 after).
        let _ := sw
        if preJuly2025 then (if gvw <= 3500 then 8375 else if gvw <= 5000 then 9375 else 10875)
        else if gvw <= 3500 then 9375 else if gvw <= 5000 then 9875 else 13875
      else
        let units := (max gvw 10000 + 999) / 1000
        let rateCents :=
          if gvw <= 18000 then 900
          else if gvw <= 26000 then 1175
          else if gvw <= 40000 then 1275
          else if gvw <= 60000 then 1475
          else 1600
        let surcharge := if preJuly2025 then 4500 else 7500
        units * rateCents + surcharge
    [charge .other s!"Maryland Class E truck registration fee" gvw id (fun _ => cents / 100)
       (level := .state) (statute := s!"Md. Code, Transp. §§ 13-916(b), 13-917; {g.year}")]

-- snippet e5459788
-- USC-NC-e5459788 | N.C. Gen. Stat. § 105-187.3(a)
def r_e5459788 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncHighwayUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := max (pos (TaxKernel.K.«vehiclePurchasePrice».int o) - pos (TaxKernel.K.«tradeInValue».int o)) 0
    [charge .excise s!"North Carolina highway use tax" netVal id (fun x => bpOf x 300)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.3(a); {g.year}")]

-- snippet e8cd4782
-- USC-NC-e8cd4782 | N.C. Gen. Stat. § 105-164.4(a)(6)
def r_e8cd4782 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncVideoProgrammingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina video programming sales tax" (pos (TaxKernel.K.«videoProgramming».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(6); {g.year}")]

-- snippet ec8eae3a
-- USC-NC-ec8eae3a | N.C. Gen. Stat. § 105-187.6(a)
def r_ec8eae3a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncHighwayUseExemptTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«familyGiftOrInheritance».bool o
    let base := if exempt then 0 else pos (TaxKernel.K.«vehicleValue».int o)
    [charge .excise s!"North Carolina highway use tax on title transfer" base id (fun x => bpOf x 300)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-187.6(a); {g.year}")]

-- snippet f2728384
-- USC-CO-f2728384 | Colo. Rev. Stat. § 39-26-105(1)(c)
def r_f2728384 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coVendorSalesRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Colorado vendor net sales tax remittance" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x =>
         let grossTax := bpOf x 290
         let fee := if x > 1000000 then 0 else min 1000 (bpOf grossTax 400)
         max (grossTax - fee) 0)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-26-105(1)(c), (1)(d); {g.year}")]

-- snippet f28e69c3
-- USC-MD-f28e69c3 | Md. Code, Transp. § 13-937(b)(1)-(3); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_f28e69c3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdClassMRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (TaxKernel.K.«shippingWeightLbs».int o)
    let yrs := max (pos (TaxKernel.K.«years».int o)) 1
    let cents := if w <= 3500 then 8050 else if w <= 3700 then 8550 else 15150
    [charge .other s!"Maryland Class M multipurpose vehicle registration fee" w id (fun _ => yrs * cents / 100)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-937(b)(1)-(3); {g.year}")]

-- snippet f2dd7c56
-- USC-NC-f2dd7c56 | N.C. Gen. Stat. § 105-507.2
def r_f2dd7c56 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncArt43TransitSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina Article 43 public transit sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"N.C. Gen. Stat. § 105-507.2; {g.year}")]

-- snippet f30fd823
-- USC-NC-f30fd823 | N.C. Gen. Stat. §§ 105-467, 105-483, 105-498
def r_f30fd823 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncCountyBaseSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina Articles 39, 40, and 42 county sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 200)
       (level := .local) (statute := s!"N.C. Gen. Stat. §§ 105-467, 105-483, 105-498; {g.year}")]

-- snippet f390d207
-- USC-MO-f390d207 | RSMo § 144.014
def r_f390d207 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moFoodSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Missouri retail food sales tax" (pos (TaxKernel.K.«foodPurchases».int o)) id (fun x => bpOf x 100)
       (level := .state) (statute := s!"RSMo § 144.014; {g.year}")]

-- snippet fa0012b5
-- USC-NC-fa0012b5 | S.L. 1991-594; Wake County Major Facilities Ordinance
def r_fa0012b5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakePreparedFoodTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina Wake County prepared food and beverage tax" (pos (TaxKernel.K.«preparedFoodSales».int o)) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"S.L. 1991-594; Wake County Major Facilities Ordinance; {g.year}")]

-- snippet fa900e3e
-- USC-MO-fa900e3e | RSMo Ch. 301
def r_fa900e3e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moPassengerRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Missouri passenger motor vehicle registration fee" (pos (TaxKernel.K.«taxableHp».int o)) id
       (fun hp =>
         if hp < 12 then 18
         else if hp < 24 then 21
         else if hp < 36 then 24
         else if hp < 48 then 33
         else if hp < 60 then 39
         else if hp < 72 then 45
         else 51)
       (level := .state) (statute := s!"RSMo § 301.055.1; {g.year}")]

-- snippet fc5b2631
-- USC-OR-fc5b2631 | ORS 317A.100-.161; ORS 317A.125
def r_fc5b2631 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCorporateActivityTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let commAct := pos (TaxKernel.K.«commercialActivity».int o)
    let sub := min (bpOf (pos (TaxKernel.K.«eligibleCostOrLabor».int o)) 3500) (bpOf commAct 9500)
    let taxableAct := max (commAct - sub) 0
    let due := if taxableAct <= 1000000 then 0 else 250 + bpOf (taxableAct - 1000000) 57
    [charge .other s!"Oregon corporate activity tax" taxableAct id (fun _ => due)
       (level := .state) (statute := s!"ORS 317A.100-.161; ORS 317A.125; {g.year}")]

-- snippet fcf17d16
-- USC-NC-fcf17d16 | N.C. Gen. Stat. § 105-164.4G
def r_fcf17d16 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncAdmissionSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := 475 + pos (TaxKernel.K.«localRateBp».int o)
    [charge .salesTax s!"North Carolina admission charges sales tax" (pos (TaxKernel.K.«admissionCharges».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4G; {g.year}")]

-- snippet feaf72fe
-- USC-MD-feaf72fe | Md. Code, Transp. § 13-809(c)(1)(ii); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_feaf72fe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdRentalVehicleTitling» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland rental vehicle titling excise tax" (pos (TaxKernel.K.«vehicleFairMarketValue».int o)) id (fun x => bpOf x 350)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-809(c)(1)(ii); {g.year}")]

-- snippet ffa2cdbf
-- USC-NC-ffa2cdbf | N.C. Gen. Stat. § 105-113.35(a)
def r_ffa2cdbf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncOtherTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Carolina other tobacco products excise tax" (pos (TaxKernel.K.«tobaccoWholesaleCost».int o)) id (fun x => bpOf x 1280)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-113.35(a); {g.year}")]

-- snippet dd7e5fd8
-- USC-MD-dd7e5fd8 | Md. Code, Tax-Gen. §§ 7.5-102(a)-(c), 7.5-103
def r_dd7e5fd8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdDigitalAdvertising» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«mdDigitalAdRevenue».int o)
    let glob := pos (TaxKernel.K.«globalGrossRevenue».int o)
    let rate :=
      if glob < 100000000 then 0
      else if glob <= 1000000000 then 250
      else if glob <= 5000000000 then 500
      else if glob <= 15000000000 then 750
      else 1000
    [charge .excise s!"Maryland digital advertising gross revenues tax" base id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. §§ 7.5-102(a)-(c), 7.5-103; {g.year}")]

-- r_540f072a r_7e3dba9c r_de457282 also called from another slot file with the same input key (charged twice); dropped here, kept there; restored again by for: r_7e3dba9c r_de457282 r_540f072a (this copy is the one that reads the case keys)
def family : Family :=
  { name := "1200 usb6g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00bd70cc g ++ r_02db6ebd g ++ r_03ef1bc4 g ++ r_054a6cc1 g ++ r_131cac3d g ++ r_1467edce g ++ r_1b1a8ff8 g ++ r_25af3e8d g ++ r_27dd58c1 g ++ r_29d7f44b g ++ r_2ff19b09 g ++ r_2ff1d832 g ++ r_32ea6132 g ++ r_33271acc g ++ r_34583a56 g ++ r_35c5907d g ++ r_3669851a g ++ r_37c2fbb8 g ++ r_383fb186 g ++ r_3b4d7359 g ++ r_3bc4d835 g ++ r_3d78f0e5 g ++ r_3dc0ee50 g ++ r_3f0ce858 g ++ r_402e0f19 g ++ r_41400058 g ++ r_451fbbb5 g ++ r_4b3ac7b2 g ++ r_4d9f675f g ++ r_4e4d0ef9 g ++ r_4ecc87ae g ++ r_5066e8cb g ++ r_50e3db8e g ++ r_513633e9 g ++ r_54af37ab g ++ r_5704a9e9 g ++ r_590a8211 g ++ r_597dac17 g ++ r_59e89c83 g ++ r_5ac4a093 g ++ r_5b452f29 g ++ r_5e629826 g ++ r_5f5e7305 g ++ r_62088218 g ++ r_64a5e44e g ++ r_699859a6 g ++ r_6a009be8 g ++ r_6b866ccd g ++ r_6ba19a1f g ++ r_6c7092b1 g ++ r_6ce5e4da g ++ r_6e653602 g ++ r_6e909639 g ++ r_724e63ee g ++ r_73263a70 g ++ r_73558879 g ++ r_736c148c g ++ r_78c24c5b g ++ r_7b950f98 g ++ r_7c0da77e g ++ r_7e2bbc98 g ++ r_8659776e g ++ r_87ef64a4 g ++ r_888cd4d1 g ++ r_8a77c9ec g ++ r_8faa8729 g ++ r_8fb2eab5 g ++ r_8fe78a8d g ++ r_91e0483a g ++ r_96578aed g ++ r_997fc55a g ++ r_9f5fb938 g ++ r_a040678f g ++ r_a258ae01 g ++ r_a74f36ac g ++ r_a9e30f24 g ++ r_b0b33916 g ++ r_b7304159 g ++ r_bb563f08 g ++ r_bbb2c2c6 g ++ r_bc6dac28 g ++ r_bfdbb494 g ++ r_c23961c9 g ++ r_c8c3fdd0 g ++ r_cc6583b9 g ++ r_cd582158 g ++ r_cdb561c8 g ++ r_cecbda76 g ++ r_d56584bf g ++ r_d7196044 g ++ r_d96b182c g ++ r_d9c800a3 g ++ r_db0fb820 g ++ r_dc0f6b27 g ++ r_df5b8782 g ++ r_e178fbc7 g ++ r_e5459788 g ++ r_e8cd4782 g ++ r_ec8eae3a g ++ r_f2728384 g ++ r_f28e69c3 g ++ r_f2dd7c56 g ++ r_f30fd823 g ++ r_f390d207 g ++ r_fa0012b5 g ++ r_fa900e3e g ++ r_fc5b2631 g ++ r_fcf17d16 g ++ r_feaf72fe g ++ r_ffa2cdbf g ++ r_dd7e5fd8 g ++ r_7e3dba9c g ++ r_de457282 g ++ r_540f072a g }


-- uso50 (2026-12-04): Hawaii county real property tax (FY 2026 / tax year 2026).
-- Official constitutional authority: Hawaii State Constitution, art. VIII, § 3
-- (https://lrb.hawaii.gov/constitution/, fetched 2026-12-04):
-- "all functions, powers and duties relating to the taxation of real property shall be exercised
-- exclusively by the counties, with the exception of the county of Kalawao." (State levies no property tax.)
-- Official FY 2026 county rate schedule: State of Hawaii DBEDT Data Book 2025, Table 9.49
-- "REAL PROPERTY TAX RATES, BY COUNTY: 2026 [In dollars per $1,000 net taxable value. For fiscal year ending June 30]"
-- (https://files.hawaii.gov/dbedt/economic/databook/db2025/DB2025_section09.xlsx, SHA256
-- 7d12235882688b19d5e7c14f31954ab129247ad3925c87feb2bd65ef46ccf59c; citing City & County of Honolulu,
-- Dept. of Budget & Fiscal Services, Real Property Assessment Division, "Real Property Tax Rates in Hawaii
-- Fiscal Year July 1, 2025 to June 30, 2026").
-- County homeowner exemptions require filing a claim under each county's ordinance and are input via optional
-- exemptionAmount (default 0; net taxable value = max 0 (assessedHomeValue - exemptionAmount)).
-- Guarded strictly to g.year == 2026 and explicit usState == "HI" with assessedHomeValue or propertyValue.
def hiTier2 (net t1 r1 r2 : Int) : Int :=
  min net t1 * r1 + pos (net - t1) * r2

def hiTier3 (net t1 t2 r1 r2 r3 : Int) : Int :=
  min net t1 * r1 + min (pos (net - t1)) (t2 - t1) * r2 + pos (net - t2) * r3

def hiCountyNorm (c : String) : String :=
  let s := c.toLower
  if s == "honolulu" || s == "city and county of honolulu" || s == "oahu" then "Honolulu"
  else if s == "maui" || s == "maui county" then "Maui"
  else if s == "kauai" || s == "kauai county" then "Kauai"
  else if s == "hawaii" || s == "hawaii county" || s == "county of hawaii" || s == "big island" then "Hawaii"
  else ""

def hiRealPropertyCalc (county cls : String) (ownerOcc : Bool) (net : Int) : Int :=
  if net <= 0 then 0 else
  let cl := cls.toLower
  let num : Int :=
    if county == "Honolulu" then
      if cl == "residential a" || cl == "residentiala" || cl == "non-owner-occupied" || (cl == "" && !ownerOcc) then
        hiTier2 net 1000000 400 1140
      else if cl == "commercial" || cl == "industrial" then net * 1240
      else if cl == "hotel" || cl == "hotel and resort" then net * 1390
      else if cl == "agricultural" || cl == "preservation" then net * 570
      else if cl == "vacant agricultural" then net * 850
      else if cl == "bed and breakfast" || cl == "bed and breakfast home" then net * 650
      else if cl == "transient vacation" || cl == "tvr" then hiTier2 net 800000 900 1150
      else if cl == "public service" then 0
      else net * 350
    else if county == "Kauai" then
      if cl == "owner-occupied mixed-use" || cl == "mixed-use" then net * 505
      else if cl == "non-owner-occupied" || cl == "residential" || (cl == "" && !ownerOcc) then
        hiTier3 net 1300000 2000000 545 605 940
      else if cl == "commercial" || cl == "industrial" then net * 810
      else if cl == "agricultural" || cl == "conservation" then net * 675
      else if cl == "hotel" || cl == "hotel and resort" then net * 1175
      else if cl == "vacation rental" || cl == "tvr" then
        hiTier3 net 1000000 2500000 1130 1175 1220
      else net * 259
    else if county == "Maui" then
      if cl == "long-term rental" || cl == "long term rental" then
        hiTier3 net 1300000 3000000 295 500 850
      else if cl == "non-owner-occupied" || (cl == "" && !ownerOcc) then
        hiTier3 net 1000000 3000000 587 860 1700
      else if cl == "commercialized residential" || cl == "commercialized res" then
        hiTier3 net 1000000 3000000 200 300 1000
      else if cl == "apartment" then net * 350
      else if cl == "agricultural" then net * 574
      else if cl == "commercial" then net * 605
      else if cl == "conservation" then net * 643
      else if cl == "industrial" then net * 705
      else if cl == "hotel" || cl == "hotel and resort" then net * 1180
      else if cl == "time share" || cl == "timeshare" then net * 1470
      else if cl == "tvr-strh" || cl == "short-term rental" || cl == "vacation rental" then
        hiTier3 net 1000000 3000000 1250 1400 1555
      else hiTier3 net 1300000 4500000 165 180 575
    else if county == "Hawaii" then
      if cl == "affordable rental housing" || cl == "affordable rental" then net * 595
      else if cl == "residential" || cl == "non-owner-occupied" || (cl == "" && !ownerOcc) then
        hiTier2 net 2000000 1110 1360
      else if cl == "agricultural" then net * 935
      else if cl == "commercial" || cl == "industrial" then net * 1070
      else if cl == "hotel" || cl == "hotel and resort" || cl == "conservation" then net * 1155
      else if cl == "apartment" then net * 1170
      else net * 595
    else 0
  divR .halfUp num 100000

def hiPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let src :=
    if TaxKernel.K.«usState».str g.household.raw == "HI" then g.household.raw
    else g.raw
  if TaxKernel.K.«usState».str src != "HI" then [] else
  if !(TaxKernel.K.«assessedHomeValue».has src || TaxKernel.K.«propertyValue».has src) then [] else
  let county := hiCountyNorm (TaxKernel.K.«county».str src)
  if county == "" then [] else
  let assessed := pos (TaxKernel.K.«assessedHomeValue».int src (TaxKernel.K.«propertyValue».int src))
  if assessed <= 0 then [] else
  let exemption := pos (TaxKernel.K.«exemptionAmount».int src)
  let net := pos (assessed - exemption)
  let cls := TaxKernel.K.«propertyClass».str src
  let ownerOcc := if TaxKernel.K.«ownerOccupied».has src then TaxKernel.K.«ownerOccupied».bool src else true
  let taxUsd := hiRealPropertyCalc county cls ownerOcc net
  [charge .propertyRecurrent s!"Hawaii county real property tax ({county})" assessed (fun _ => net) (fun _ => taxUsd)
    (event := "property") (level := .local)
    (statute := s!"Haw. Const. art. VIII, § 3 (exclusive county real property tax; state levies $0); FY 2026 {county} County rates per Hawaii DBEDT Data Book 2025 Table 9.49")]

def hiPropertyF : Family :=
  { name := "4100 Hawaii county real property tax (2026)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => hiPropertyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hiRealPropertyCalc "Honolulu" "" true 800000 == 2800
#guard hiRealPropertyCalc "Honolulu" "Residential A" false 1500000 == 9700
#guard hiRealPropertyCalc "Maui" "" true 1500000 == 2505
#guard hiRealPropertyCalc "Kauai" "" true 800000 == 2072
#guard hiRealPropertyCalc "Hawaii" "" true 800000 == 4760
#guard hiRealPropertyCalc "Hawaii" "Residential" false 2500000 == 29000

/-- USC-HI-caf4f86b | HRS §§ 247-1, 247-2, 247-3 (Hawaii conveyance tax, 2025-2026).
Sources:
- Hawaii Dept. of Taxation Unofficial Compilation of HRS Ch. 247 as of Dec. 31, 2025
  (https://files.hawaii.gov/tax/legal/hrs/hrs_247.pdf, fetched 2026-12-04).
- Hawaii Dept. of Taxation "An Outline of Hawaii Tax Laws" as of July 1, 2026
  (lawcache 0c1aeb8609e93fc4d261b8f94f3ee0d3b163cccd.txt): confirms unchanged rates for 2026.
Operative words (HRS § 247-2): "The tax imposed by section 247-1 shall be based on the actual and full
consideration (whether cash or otherwise, including any promise, act, forbearance, property interest, value,
gain, advantage, benefit, or profit), paid or to be paid for all transfers or conveyance of realty or any
interest therein, that shall include any liens or encumbrances thereon at the time of sale, lease, sublease,
assignment, transfer, or conveyance, and shall be at the following rates:
(1) Except as provided in paragraph (2): 10/20/30/50/70/90/100 cents per $100 for properties with a value of
    less than $600k / $600k-<$1M / $1M-<$2M / $2M-<$4M / $4M-<$6M / $6M-<$10M / $10M or greater;
(2) For the sale of a condominium or single family residence for which the purchaser is ineligible for a
    county homeowner's exemption on property tax: 15/25/40/60/85/110/125 cents per $100 across the same
    7 brackets; ... Provided that the tax imposed for each transaction shall be not less than $1."
Exemptions (HRS § 247-3): (5) actual and full consideration of $100 or less; (14) lease with unexpired
term of less than 5 years; other statutory exemptions via `exemptConveyance`.
Conditions: tax years 2025-2026 (modelled); usState == "HI" and explicit conveyance input (modelled);
ineligible condo/SFR flag (input); $100 consideration and <5-year lease exemptions (modelled);
other § 247-3 exemptions (input flag `exemptConveyance`). -/
def hiConveyanceRateBp (cons : Int) (ineligible : Bool) : Int :=
  if ineligible then
    if cons < 600000 then 15
    else if cons < 1000000 then 25
    else if cons < 2000000 then 40
    else if cons < 4000000 then 60
    else if cons < 6000000 then 85
    else if cons < 10000000 then 110
    else 125
  else
    if cons < 600000 then 10
    else if cons < 1000000 then 20
    else if cons < 2000000 then 30
    else if cons < 4000000 then 50
    else if cons < 6000000 then 70
    else if cons < 10000000 then 90
    else 100

def hiConveyanceCalc (cons : Int) (ineligible exempt : Bool) : Int :=
  if exempt || cons <= 100 then 0
  else
    let bp := hiConveyanceRateBp cons ineligible
    max 1 (divR .halfUp (cons * bp) 10000)

def hiConveyanceCharges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let srcOpt : Option Json :=
    match input g TaxKernel.K.«hiConveyance» with
    | some _ => none  -- the hiConveyance object is charged by Usb8gTaxes.r_caf4f86b (uso57); charging it here too doubled the tax
    | none =>
      let hh := g.household.raw
      let c := g.raw.getObjValD TaxKernel.K.«company».name
      let keys := ["conveyanceConsideration", "realEstateSalePrice", "transferConsideration"]
      if TaxKernel.K.«usState».str hh == "HI" && keys.any (has hh ·) then some hh
      else if TaxKernel.K.«usState».str g.raw == "HI" && keys.any (has g.raw ·) then some g.raw
      else if TaxKernel.K.«usState».str c == "HI" && keys.any (has c ·) then some c
      else none
  match srcOpt with
  | none => []
  | some o =>
    let cons := pos (TaxKernel.K.«conveyanceConsideration».int o
      (TaxKernel.K.«realEstateSalePrice».int o (TaxKernel.K.«transferConsideration».int o (TaxKernel.K.«consideration».int o))))
    let ineligible := TaxKernel.K.«homeownerExemptionIneligible».bool o || TaxKernel.K.«ineligibleForHomeownerExemption».bool o
    let shortLease := TaxKernel.K.«isLease».bool o && TaxKernel.K.«leaseTermYears».has o && TaxKernel.K.«leaseTermYears».int o < 5
    let exempt := TaxKernel.K.«exemptConveyance».bool o || shortLease || cons <= 100
    let due := hiConveyanceCalc cons ineligible exempt
    let bp := hiConveyanceRateBp cons ineligible
    [charge .transactions "Hawaii conveyance tax" cons id (fun _ => due)
      (event := "conveyance") (level := .state)
      (statute := s!"HRS §§ 247-1, 247-2, 247-3 ({if exempt then "exempt" else s!"{bp} bp on whole consideration, min $1"}); {g.year}")]

def hiConveyanceF : Family :=
  { name := "4400 Hawaii conveyance tax (HRS Ch. 247, 2025-2026)",
    covers := [.transactions],
    run := fun _ g _ => hiConveyanceCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard hiConveyanceCalc 500000 false false == 500
#guard hiConveyanceCalc 1500000 false false == 4500
#guard hiConveyanceCalc 1500000 true false == 6000
#guard hiConveyanceCalc 10000000 true false == 125000
#guard hiConveyanceCalc 500 false false == 1
#guard hiConveyanceCalc 100 false false == 0

def families : List Family := [family, hiPropertyF, hiConveyanceF]

end UsGlobal.Usb6gTaxes

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored rate and suspension window (UsGlobal/Anchors.lean); not the model's output)
section B7NcFuel
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7ncg (date : String) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"u\",\"year\":2026,\"household\":\{\"usState\":\"NC\",\"adults\":[\{\"age\":40}],\"ncMotorFuelExcise\":\{\"gallons\":1000,\"date\":\"{date}\"}}}"
private def b7nc (date : String) : List Int :=
  ((UsGlobal.Usb6gTaxes.r_b0b33916 (b7g s!"\{\"id\":\"u\",\"year\":2026,\"household\":\{\"usState\":\"NC\",\"adults\":[\{\"age\":40}],\"ncMotorFuelExcise\":\{\"gallons\":1000,\"date\":\"{date}\"}}}")).filter (·.tax == "North Carolina motor fuel excise tax")).map (·.due)
/- N.C. Gen. Stat. § 105-449.80: 41.0 cents a gallon for 2026; S.L. 2026-62 (NCDOR notice of 12 October 2026): "Effective
   October 10, 2026, through November 30, 2026, the motor fuel excise tax rate is zero cents". 1,000 gallons:
   1 May -> 410; 9 October -> 410; 10 October -> 0; 30 November -> 0; 1 December -> 410. -/
-- provenance: statute (N.C. Gen. Stat. § 105-449.80, S.L. 2026-62, via anchors anchor_UsGlobal_Usb6gTaxes_ncMotorFuelMills / anchor_UsGlobal_Usb6gTaxes_ncTaxedGallonsOn_2026)
#guard ["2026-05-01", "2026-10-09", "2026-10-10", "2026-11-30", "2026-12-01"].map (fun d => ((UsGlobal.Usb6gTaxes.r_b0b33916 (b7ncg d)).filter (·.tax == "North Carolina motor fuel excise tax")).map (·.due)) == [[410], [410], [0], [0], [410]]
-- provenance: regression (L057 reviewer D16: the helper b7nc, otherwise unused, gives the same figures as the guard above)
#guard ["2026-05-01", "2026-10-10", "2026-12-01"].map b7nc == [[410], [0], [410]]
end B7NcFuel
-- B7 statute tests: end

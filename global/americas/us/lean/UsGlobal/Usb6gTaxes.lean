import UsGlobal.Pit

/-!
# MD, NC: rules added (30 Nov 2026)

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
def input (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD "company"
    if has c k then some (c.getObjValD k) else none

/-- `x` times a rate in basis points (100 = 1 %), rounded half up; negative bases count as 0. -/
def bpOf (x r : Int) : Int := divR .halfUp (pos x * r) 10000

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb6g/ -/

-- snippet 00bd70cc
-- USC-MD-00bd70cc | Md. Code, Tax-Gen. § 12-105(b)(2)(i)-(iii)
def r_00bd70cc (g : CanonGlobal) : List Charge :=
  match input g "mdCigarPipeExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cig := pos (intField o "cigarWholesale")
    let prem := pos (intField o "premiumCigarWholesale")
    let pipe := pos (intField o "pipeTobaccoWholesale")
    [charge .excise s!"Maryland cigar and pipe tobacco excise tax" (cig + prem + pipe) id (fun _ => bpOf cig 7000 + bpOf prem 1500 + bpOf pipe 3000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(b)(2)(i)-(iii); {g.year}")]

-- snippet 054a6cc1
-- USC-MD-054a6cc1 | Md. Code, Tax-Gen. § 11-104(h)(2)
def r_054a6cc1 (g : CanonGlobal) : List Charge :=
  match input g "mdMarinaDyedDiesel" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland marina dyed diesel sales tax" (pos (intField o "marinaDyedDieselReceipts" * 945 / 1000)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(h)(2); {g.year}")]

-- snippet 1467edce
-- USC-MD-1467edce | Md. Code, Tax-Gen. §§ 11-101(m)(14)-(15), 11-104(l)
def r_1467edce (g : CanonGlobal) : List Charge :=
  match input g "mdItSoftwareSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !boolField o "afterJun30" then 0 else 300
    [charge .salesTax s!"Maryland IT and software services sales tax" (pos (intField o "itSoftwareServices")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. §§ 11-101(m)(14)-(15), 11-104(l); {g.year}")]

-- snippet 25af3e8d
-- USC-MD-25af3e8d | Md. Code, Tax-Gen. § 11-403.1
def r_25af3e8d (g : CanonGlobal) : List Charge :=
  match input g "mdMpuItServices" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || boolField o "afterJun30"
    let inStatePct := max (100 - pos (intField o "outOfStateUsePct")) 0
    let base := if !afterJun30 || boolField o "affiliatedGroupResale" then 0 else pos (intField o "itSoftwareServices") * inStatePct / 100
    [charge .salesTax s!"Maryland multiple points of use IT services sales tax" base id (fun x => bpOf x 300)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-403.1; {g.year}")]

-- snippet 29d7f44b
-- USC-MD-29d7f44b | Md. Code, Tax-Gen. § 11-104(g)(1)-(2)
def r_29d7f44b (g : CanonGlobal) : List Charge :=
  match input g "mdAlcoholSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let alc := pos (intField o "alcoholPurchases")
    let lab := pos (intField o "separateLaborMaterials")
    [charge .salesTax s!"Maryland alcoholic beverage sales tax" (alc + lab) id (fun _ => bpOf alc 900 + bpOf lab 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(g)(1)-(2); {g.year}")]

-- snippet 2ff19b09
-- USC-MD-2ff19b09 | Md. Code, Tax-Gen. § 11-219(d)
def r_2ff19b09 (g : CanonGlobal) : List Charge :=
  match input g "mdCyberCloudSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || boolField o "afterJun30"
    let base := if !afterJun30 || boolField o "qualifiedCyberBusiness" then 0 else pos (intField o "cloudComputingPurchase")
    [charge .salesTax s!"Maryland cloud computing services sales tax" base id (fun x => bpOf x 300)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-219(d); {g.year}")]

-- snippet 34583a56
-- USC-MD-34583a56 | Md. Code, Tax-Gen. § 11-104(j)(3)-(4)
def r_34583a56 (g : CanonGlobal) : List Charge :=
  match input g "mdVapingAndPipesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let vap := pos (intField o "vapingLiquidSmallContainer")
    let pipes := pos (intField o "tobaccoPipes")
    [charge .salesTax s!"Maryland vaping liquid and tobacco pipes sales tax" (vap + pipes) id (fun _ => bpOf vap 6000 + bpOf pipes 1200)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(j)(3)-(4); {g.year}")]

-- snippet 3669851a
-- USC-MD-3669851a | Md. Code, Tax-Gen. § 11-104(k)(1)-(2)
def r_3669851a (g : CanonGlobal) : List Charge :=
  match input g "mdCannabisSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !boolField o "afterJun30" then 900 else 1200
    [charge .salesTax s!"Maryland cannabis sales tax" (pos (intField o "cannabisPurchases")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(k)(1)-(2); {g.year}")]

-- snippet 4d9f675f
-- USC-MD-4d9f675f | Md. Code, Tax-Gen. § 11-104(b)
def r_4d9f675f (g : CanonGlobal) : List Charge :=
  match input g "mdVendingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland vending machine sales tax" (pos (intField o "vendingGrossReceipts" * 945 / 1000)) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(b); {g.year}")]

-- snippet 7e2bbc98
-- USC-MD-7e2bbc98 | Md. Code, Tax-Gen. § 11-104(a)(1)-(2)
def r_7e2bbc98 (g : CanonGlobal) : List Charge :=
  match input g "mdSalesUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maryland sales and use tax" (pos (intField o "taxablePrice")) id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(a)(1)-(2); {g.year}")]

-- snippet 8659776e
-- USC-MD-8659776e | Md. Code, Tax-Gen. § 11-214.1(b)(1)-(2)
def r_8659776e (g : CanonGlobal) : List Charge :=
  match input g "mdBullionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (intField o "bullionPurchase")
    let afterJun30 := g.year >= 2026 || boolField o "afterJun30"
    let exempt := if afterJun30 then (amt > 1000 && boolField o "atBaltimoreConventionCenter") else (amt > 1000)
    let base := if exempt then 0 else amt
    [charge .salesTax s!"Maryland precious metal bullion sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-214.1(b)(1)-(2); {g.year}")]

-- snippet 8fb2eab5
-- USC-MD-8fb2eab5 | Md. Code, Tax-Gen. § 11-104(i)
def r_8fb2eab5 (g : CanonGlobal) : List Charge :=
  match input g "mdLargePartyGratuity" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if intField o "partySize" > 10 then pos (intField o "largePartyMandatoryGratuity") else 0
    [charge .salesTax s!"Maryland mandatory gratuity sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(i); {g.year}")]

-- snippet bb563f08
-- USC-MD-bb563f08 | Md. Code, Tax-Gen. § 11-246
def r_bb563f08 (g : CanonGlobal) : List Charge :=
  match input g "mdQuantumEquipmentSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := (g.year >= 2026 || boolField o "afterJun30") && boolField o "umdDiscoveryDistrict"
    let base := if exempt then 0 else pos (intField o "quantumEquipmentPurchase")
    [charge .salesTax s!"Maryland quantum computing equipment sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-246; {g.year}")]

-- snippet bbb2c2c6
-- USC-MD-bbb2c2c6 | Md. Code, Tax-Gen. § 11-104(j)(2)
def r_bbb2c2c6 (g : CanonGlobal) : List Charge :=
  match input g "mdEsdSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 && !boolField o "afterJun30" then 1200 else 2000
    [charge .salesTax s!"Maryland electronic smoking devices sales tax" (pos (intField o "esdPurchases")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-104(j)(2); {g.year}")]

-- snippet bc6dac28
-- USC-MD-bc6dac28 | Md. Code, Tax-Gen. § 12-105(b)(1)
def r_bc6dac28 (g : CanonGlobal) : List Charge :=
  match input g "mdOtpExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland other tobacco products excise tax" (pos (intField o "otherTobaccoWholesale")) id (fun x => bpOf x 6000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(b)(1); {g.year}")]

-- snippet dc0f6b27
-- USC-MD-dc0f6b27 | Md. Code, Tax-Gen. § 12-105(a)(1)-(2)
def r_dc0f6b27 (g : CanonGlobal) : List Charge :=
  match input g "mdCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (intField o "cigarettePacks20")
    let extra := pos (intField o "extraCigarettes")
    [charge .excise s!"Maryland cigarette tobacco tax" (packs + extra) id (fun _ => packs * 5 + extra * 25 / 100)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 12-105(a)(1)-(2); {g.year}")]

-- snippet 451fbbb5
-- USC-MD-451fbbb5 | Md. Code, Tax-Gen. § 11-206(g)
def r_451fbbb5 (g : CanonGlobal) : List Charge :=
  match input g "mdVendingSnackSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || boolField o "afterJun30"
    let gross := pos (intField o "vendingSnackSales" - pos (intField o "exemptMilkFruitVegYogurt"))
    let base := if afterJun30 then gross * 945 / 1000 else 0
    [charge .salesTax s!"Maryland vending machine snack food sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-206(g); {g.year}")]

-- snippet a258ae01
-- USC-MD-a258ae01 | Md. Code, Tax-Gen. § 11-219(b)
def r_a258ae01 (g : CanonGlobal) : List Charge :=
  match input g "mdCustomSoftwareSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let afterJun30 := g.year >= 2026 || boolField o "afterJun30"
    let base := if !afterJun30 || boolField o "optionalMaintenanceContract" then 0 else pos (intField o "customSoftwarePurchase")
    [charge .salesTax s!"Maryland custom computer software sales tax" base id (fun x => bpOf x 600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 11-219(b); {g.year}")]

def family : Family :=
  { name := "1200 usb6g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00bd70cc g ++ r_054a6cc1 g ++ r_1467edce g ++ r_25af3e8d g ++ r_29d7f44b g ++ r_2ff19b09 g ++ r_34583a56 g ++ r_3669851a g ++ r_4d9f675f g ++ r_7e2bbc98 g ++ r_8659776e g ++ r_8fb2eab5 g ++ r_bb563f08 g ++ r_bbb2c2c6 g ++ r_bc6dac28 g ++ r_dc0f6b27 g ++ r_451fbbb5 g ++ r_a258ae01 g }

def families : List Family := [family]

end UsGlobal.Usb6gTaxes

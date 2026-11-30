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

-- snippet 02db6ebd
-- USC-NC-02db6ebd | N.C. Gen. Stat. § 105-164.4(a)(1b)
def r_02db6ebd (g : CanonGlobal) : List Charge :=
  match input g "ncAircraftSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina aircraft and jet engine sales tax" (pos (intField o "aircraftPrice")) id (fun x => min (bpOf x 475) 2500)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1b); {g.year}")]

-- snippet 03ef1bc4
-- USC-MD-03ef1bc4 | Md. Code, Tax-Gen. § 9-305(a)(2)-(3), (5)
def r_03ef1bc4 (g : CanonGlobal) : List Charge :=
  match input g "mdBaseMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := pos (intField o "gasolineGallons")
    let diesel := pos (intField o "dieselGallons")
    [charge .excise s!"Maryland base motor fuel excise tax" (gas + diesel) id (fun _ => (gas * 2350 + diesel * 2425) / 10000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 9-305(a)(2)-(3), (5); {g.year}")]

-- snippet 3bc4d835
-- USC-MD-3bc4d835 | Md. Code, Tax-Gen. § 7-203(b)(2)(i)-(iii), (v)-(viii)
def r_3bc4d835 (g : CanonGlobal) : List Charge :=
  match input g "mdInhFamilyExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "exemptFamilyRelation" then 0 else pos (intField o "amount")
    [charge .estate s!"Maryland collateral inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(b)(2)(i)-(iii), (v)-(viii); {g.year}")]

-- snippet 4ecc87ae
-- USC-NC-4ecc87ae | N.C. Gen. Stat. § 105-164.13B
def r_4ecc87ae (g : CanonGlobal) : List Charge :=
  match input g "ncQualifyingFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina local food sales tax" (pos (intField o "grocerySales")) id (fun x => bpOf x 200)
       (level := .local) (statute := s!"N.C. Gen. Stat. § 105-164.13B; {g.year}")]

-- snippet 5066e8cb
-- USC-NC-5066e8cb | N.C. Gen. Stat. § 105-164.4(a)(7)
def r_5066e8cb (g : CanonGlobal) : List Charge :=
  match input g "ncSpirituousLiquorSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina spirituous liquor sales tax" (pos (intField o "liquorPurchases")) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(7); {g.year}")]

-- snippet 54af37ab
-- USC-MD-54af37ab | Md. Code, Tax-Gen. § 7-304(b)(1)(ii), (b)(2)
def r_54af37ab (g : CanonGlobal) : List Charge :=
  match input g "mdEstateInhCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (intField o "estateAmount")
    let inhPaid := pos (intField o "mdInheritanceTaxPaid")
    let grossTax := bpOf (max (est - 5000000) 0) 1600
    let totGross := pos (intField o "totalGrossEstate")
    let mdSitus := pos (intField o "mdSitusEstate")
    let appTax := if boolField o "nonresident" && totGross > 0 then grossTax * mdSitus / totGross else grossTax
    let netTax := max (appTax - inhPaid) 0
    [charge .estate s!"Maryland estate tax net of inheritance tax" est id (fun _ => netTax)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-304(b)(1)(ii), (b)(2); {g.year}")]

-- snippet 5704a9e9
-- USC-MD-5704a9e9 | Md. Code, Tax-Gen. § 7-309(c)(2)-(4)
def r_5704a9e9 (g : CanonGlobal) : List Charge :=
  match input g "mdEstateAgProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (intField o "estateAmount")
    let ag := min (pos (intField o "qualifiedAgProperty")) est
    let fullTax := bpOf (max (est - 5000000) 0) 1600
    let c2Tax := bpOf (max (est - min ag 5000000 - 5000000) 0) 1600
    let agTax :=
      if ag > 5000000 then
        min c2Tax (bpOf (max (est - ag - 5000000) 0) 1600 + bpOf (ag - 5000000) 500)
      else c2Tax
    let due := if boolField o "ceasedFarmingWithin10Yrs" then max (fullTax - agTax) 0 else agTax
    [charge .estate s!"Maryland agricultural estate tax" est id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-309(c)(2)-(4); {g.year}")]

-- snippet 5e629826
-- USC-MD-5e629826 | Md. Code, Transp. § 13-912(b)(1)-(3); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_5e629826 (g : CanonGlobal) : List Charge :=
  match input g "mdClassARegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (intField o "shippingWeightLbs")
    let yrs := max (pos (intField o "years")) 1
    let cents := if w <= 3500 then 8050 else if w <= 3700 then 8550 else 15150
    [charge .other s!"Maryland Class A passenger car registration fee" w id (fun _ => yrs * cents / 100)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-912(b)(1)-(3); {g.year}")]

-- snippet 62088218
-- USC-MD-62088218 | Md. Code, Tax-Gen. § 7-309(b)(3)(i)6, (b)(9)
def r_62088218 (g : CanonGlobal) : List Charge :=
  match input g "mdEstateDsue" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let est := pos (intField o "estateAmount")
    let dsue := pos (intField o "mdDsue")
    let taxable := max (est - (5000000 + dsue)) 0
    [charge .estate s!"Maryland estate tax with DSUE portability" taxable id (fun x => bpOf x 1600)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-309(b)(3)(i)6, (b)(9); {g.year}")]

-- snippet 6a009be8
-- USC-NC-6a009be8 | N.C. Gen. Stat. § 105-164.4(a)(9)
def r_6a009be8 (g : CanonGlobal) : List Charge :=
  match input g "ncElectricityNaturalGasTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "electricityPurchases") + pos (intField o "pipedNaturalGasPurchases")
    [charge .salesTax s!"North Carolina electricity and piped natural gas sales tax" base id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(9); {g.year}")]

-- snippet 6ba19a1f
-- USC-MD-6ba19a1f | Md. Code, Tax-Gen. § 7-203(a)
def r_6ba19a1f (g : CanonGlobal) : List Charge :=
  match input g "mdInhPensionAnnuity" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "notFederallyEstateTaxable" then 0 else pos (intField o "amount")
    [charge .estate s!"Maryland inheritance tax on death benefit annuity" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(a); {g.year}")]

-- snippet 6e653602
-- USC-MD-6e653602 | Md. Code, Tax-Gen. § 7-203(l)(2)-(3)
def r_6e653602 (g : CanonGlobal) : List Charge :=
  match input g "mdInhAgEasement" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "nieceOrNephew" && boolField o "perpetualAgEasement" && !boolField o "farmingCeasedWithin10Yrs"
    let base := if exempt then 0 else pos (intField o "amount")
    [charge .estate s!"Maryland agricultural easement inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(l)(2)-(3); {g.year}")]

-- snippet 6e909639
-- USC-MD-6e909639 | Md. Code, Tax-Gen. § 10-105(b)
def r_6e909639 (g : CanonGlobal) : List Charge :=
  match input g "mdCorporateIncomeTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Maryland corporate income tax" (pos (intField o "mdModifiedIncome")) id (fun x => bpOf x 825)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 10-105(b); {g.year}")]

-- snippet 73263a70
-- USC-MD-73263a70 | Md. Code, Tax-Gen. § 7-203(k)(2)-(3)
def r_73263a70 (g : CanonGlobal) : List Charge :=
  match input g "mdInhDomesticPartner" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "registeredDomesticPartner" || boolField o "domesticPartnerJointResidence" then 0 else pos (intField o "amount")
    [charge .estate s!"Maryland inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(k)(2)-(3); {g.year}")]

-- snippet 73558879
-- USC-NC-73558879 | N.C. Gen. Stat. § 105-164.4(a)(1a)
def r_73558879 (g : CanonGlobal) : List Charge :=
  match input g "ncManufacturedHomeSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina manufactured home state sales tax" (pos (intField o "manufacturedHomePrice")) id (fun x => bpOf x 475)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1a); {g.year}")]

-- snippet 78c24c5b
-- USC-MD-78c24c5b | Md. Code, Tax-Gen. § 9-305(a)(1), (4)
def r_78c24c5b (g : CanonGlobal) : List Charge :=
  match input g "mdAviationFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland aviation motor fuel excise tax" (pos (intField o "aviationFuelGallons")) id (fun x => x * 7 / 100)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 9-305(a)(1), (4); {g.year}")]

-- snippet 7c0da77e
-- USC-NC-7c0da77e | N.C. Gen. Stat. § 105-164.4(a)(4c)
def r_7c0da77e (g : CanonGlobal) : List Charge :=
  match input g "ncTelecomSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina telecommunications sales tax" (pos (intField o "telecomPurchases")) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(4c); {g.year}")]

-- snippet 8a77c9ec
-- USC-MD-8a77c9ec | Md. Code, Tax-Gen. § 7-203(g); Md. Code, Est. & Trusts § 5-601(c)
def r_8a77c9ec (g : CanonGlobal) : List Charge :=
  match input g "mdInhSmallEstate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spouseSole := boolField o "soleHeirSurvivingSpouse"
    let threshold := if spouseSole then 100000 else 50000
    let estateVal := pos (intField o "regularEstate")
    let base := if estateVal <= threshold || spouseSole then 0 else estateVal
    [charge .estate s!"Maryland small-estate inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(g); Md. Code, Est. & Trusts § 5-601(c); {g.year}")]

-- snippet 997fc55a
-- USC-MD-997fc55a | Md. Code, Tax-Gen. § 7-203(c)-(e)
def r_997fc55a (g : CanonGlobal) : List Charge :=
  match input g "mdInhGraveLifeCharity" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let graveTaxable := max (pos (intField o "graveUpkeep") - 500) 0
    let otherTaxable := if boolField o "nonEstateLifeInsurance" || boolField o "reciprocalCharity501c3" then 0 else pos (intField o "otherBequest")
    [charge .estate s!"Maryland inheritance tax" (graveTaxable + otherTaxable) id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(c)-(e); {g.year}")]

-- snippet 9f5fb938
-- USC-MD-9f5fb938 | Md. Code, State Gov't § 9-1E-12(b)(1)(ii)-(iv); 2025 Md. Laws Ch. 604, §§ 1, 37
def r_9f5fb938 (g : CanonGlobal) : List Charge :=
  match input g "mdSportsWageringTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let retail := pos (intField o "retailSportsWageringProceeds")
    let mobile := pos (intField o "mobileSportsWageringProceeds")
    let m := intField o "month"
    let mobRate := if g.year == 2025 && m > 0 && m < 6 then 1500 else 2000
    [charge .excise s!"Maryland sports wagering proceeds tax" (retail + mobile) id (fun _ => bpOf retail 1500 + bpOf mobile mobRate)
       (level := .state) (statute := s!"Md. Code, State Gov't § 9-1E-12(b)(1)(ii)-(iv); {g.year}")]

-- snippet b7304159
-- USC-NC-b7304159 | N.C. Gen. Stat. § 105-164.4(a)(15)
def r_b7304159 (g : CanonGlobal) : List Charge :=
  match input g "ncAviationFuelSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina aviation fuel sales tax" (pos (intField o "aviationFuel")) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(15); {g.year}")]

-- snippet c23961c9
-- USC-MD-c23961c9 | Md. Code, State Gov't § 9-1A-27(d)(1); 2025 Md. Laws Ch. 604, §§ 1, 37
def r_c23961c9 (g : CanonGlobal) : List Charge :=
  match input g "mdTableGameTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let m := intField o "month"
    let rate := if g.year == 2025 && m > 0 && m < 6 then 2000 else 2500
    [charge .excise s!"Maryland table game proceeds tax" (pos (intField o "tableGameProceeds")) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Md. Code, State Gov't § 9-1A-27(d)(1); {g.year}")]

-- snippet c8c3fdd0
-- USC-NC-c8c3fdd0 | N.C. Gen. Stat. § 105-164.4(a)(1)
def r_c8c3fdd0 (g : CanonGlobal) : List Charge :=
  match input g "ncRetailSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina general state sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 475)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(1); {g.year}")]

-- snippet d56584bf
-- USC-MD-d56584bf | Md. Code, Transp. §§ 13-936(a)(1), (d), (i), 13-939.1; 2025 Md. Laws Ch. 604, §§ 2, 33
def r_d56584bf (g : CanonGlobal) : List Charge :=
  match input g "mdClassLHistoricRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let my := pos (intField o "modelYear")
    let yrs := max (pos (intField o "years")) 1
    let due := if my > 0 && my <= 1999 then yrs * 5550 / 100 else 0
    [charge .other s!"Maryland Class L historic vehicle registration fee" my id (fun _ => due)
       (level := .state) (statute := s!"Md. Code, Transp. §§ 13-936(a)(1), (d), (i), 13-939.1; {g.year}")]

-- snippet d7196044
-- USC-MD-d7196044 | Md. Code, Tax-Gen. § 7-203(h)-(j)
def r_d7196044 (g : CanonGlobal) : List Charge :=
  match input g "mdInhGovProbateHolocaust" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "bequestAmount")
    let exemptAmt := pos (intField o "postDeathProbateIncome") + pos (intField o "holocaustRestitution")
    let base := if boolField o "mdOrLocalGov" then 0 else pos (gross - exemptAmt)
    [charge .estate s!"Maryland inheritance tax" base id (fun x => bpOf x 1000)
       (level := .state) (statute := s!"Md. Code, Tax-Gen. § 7-203(h)-(j); {g.year}")]

-- snippet e8cd4782
-- USC-NC-e8cd4782 | N.C. Gen. Stat. § 105-164.4(a)(6)
def r_e8cd4782 (g : CanonGlobal) : List Charge :=
  match input g "ncVideoProgrammingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Carolina video programming sales tax" (pos (intField o "videoProgramming")) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"N.C. Gen. Stat. § 105-164.4(a)(6); {g.year}")]

-- snippet f28e69c3
-- USC-MD-f28e69c3 | Md. Code, Transp. § 13-937(b)(1)-(3); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_f28e69c3 (g : CanonGlobal) : List Charge :=
  match input g "mdClassMRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let w := pos (intField o "shippingWeightLbs")
    let yrs := max (pos (intField o "years")) 1
    let cents := if w <= 3500 then 8050 else if w <= 3700 then 8550 else 15150
    [charge .other s!"Maryland Class M multipurpose vehicle registration fee" w id (fun _ => yrs * cents / 100)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-937(b)(1)-(3); {g.year}")]

-- snippet feaf72fe
-- USC-MD-feaf72fe | Md. Code, Transp. § 13-809(c)(1)(ii); 2025 Md. Laws Ch. 604, §§ 2, 33
def r_feaf72fe (g : CanonGlobal) : List Charge :=
  match input g "mdRentalVehicleTitling" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Maryland rental vehicle titling excise tax" (pos (intField o "vehicleFairMarketValue")) id (fun x => bpOf x 350)
       (level := .state) (statute := s!"Md. Code, Transp. § 13-809(c)(1)(ii); {g.year}")]

def family : Family :=
  { name := "1200 usb6g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00bd70cc g ++ r_054a6cc1 g ++ r_1467edce g ++ r_25af3e8d g ++ r_29d7f44b g ++ r_2ff19b09 g ++ r_34583a56 g ++ r_3669851a g ++ r_451fbbb5 g ++ r_4d9f675f g ++ r_7e2bbc98 g ++ r_8659776e g ++ r_8fb2eab5 g ++ r_a258ae01 g ++ r_bb563f08 g ++ r_bbb2c2c6 g ++ r_bc6dac28 g ++ r_dc0f6b27 g ++ r_02db6ebd g ++ r_03ef1bc4 g ++ r_3bc4d835 g ++ r_4ecc87ae g ++ r_5066e8cb g ++ r_54af37ab g ++ r_5704a9e9 g ++ r_5e629826 g ++ r_62088218 g ++ r_6a009be8 g ++ r_6ba19a1f g ++ r_6e653602 g ++ r_6e909639 g ++ r_73263a70 g ++ r_73558879 g ++ r_78c24c5b g ++ r_7c0da77e g ++ r_8a77c9ec g ++ r_997fc55a g ++ r_9f5fb938 g ++ r_b7304159 g ++ r_c23961c9 g ++ r_c8c3fdd0 g ++ r_d56584bf g ++ r_d7196044 g ++ r_e8cd4782 g ++ r_f28e69c3 g ++ r_feaf72fe g }

def families : List Family := [family]

end UsGlobal.Usb6gTaxes

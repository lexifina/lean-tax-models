import UsGlobal.Pit

/-!
# IL, OH: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb5gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb5g/ -/

-- snippet 17d97e31
-- USC-IL-17d97e31 | Cook County Code §§ 74-101, 74-102(e)
def r_17d97e31 (g : CanonGlobal) : List Charge :=
  match input g "ilCookControllingTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let covered := boolField o "landTrust" || intField o "groundLeaseYears" >= 30 || intField o "controllingInterestPct" >= 50
    [charge .transactions s!"Illinois Cook County controlling interest transfer tax" (pos (intField o "transferValue")) id (fun x => if covered then ((x + 499) / 500) * 25 / 100 else 0)
       (level := .local) (statute := s!"Cook County Code §§ 74-101, 74-102(e); {g.year}")]

-- snippet 2b4e806e
-- USC-IL-2b4e806e | Chicago Municipal Code § 3-33-060; 65 ILCS 5/8-3-19
def r_2b4e806e (g : CanonGlobal) : List Charge :=
  match input g "ilChicagoCtaResidentialTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Chicago CTA residential transfer tax" (pos (intField o "price")) id (fun x => if boolField o "ownerOccupied" && x <= 250000 then 0 else ((x + 499) / 500) * 150 / 100)
       (level := .local) (statute := s!"Chicago Municipal Code § 3-33-060; 65 ILCS 5/8-3-19; {g.year}")]

-- snippet 39f19744
-- USC-IL-39f19744 | Cook County Code §§ 74-63, 74-64
def r_39f19744 (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass6bIncentive" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assdBp := if boolField o "finalYear" then 2000 else if boolField o "penultimateYear" then 1500 else 1000
    [charge .propertyRecurrent s!"Illinois Cook County Class 6b incentive property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x assdBp) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64; {g.year}")]

-- snippet 3b7007cc
-- USC-MO-3b7007cc | RSMo § 144.020.1(1)-(8)
def r_3b7007cc (g : CanonGlobal) : List Charge :=
  match input g "moRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Missouri retail sales tax" (pos (intField o "retailPurchases")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 144.020.1(1)-(8); {g.year}")]

-- snippet 3ddc90f1
-- USC-WI-3ddc90f1 | Wis. Stat. § 77.70
def r_3ddc90f1 (g : CanonGlobal) : List Charge :=
  match input g "wiCountySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin county sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% county sales and use tax; {g.year}")]

-- snippet 474b32bd
-- USC-IL-474b32bd | Cook County Code §§ 74-63(1), 74-64(1)
def r_474b32bd (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass1Property" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 1 property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 1000) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(1), 74-64(1); {g.year}")]

-- snippet 5a29166f
-- USC-IL-5a29166f | Cook County Code §§ 74-63(3), 74-64(3)
def r_5a29166f (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass3Property" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 3 property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 1000) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(3), 74-64(3); {g.year}")]

-- snippet 6075be42
-- USC-IL-6075be42 | Cook County Code § 74-106
def r_6075be42 (g : CanonGlobal) : List Charge :=
  match input g "ilCookExemptTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "exemptGovernment" || boolField o "exemptCharity" || boolField o "exemptDebtSecurity" || boolField o "pre1979Deed"
    [charge .transactions s!"Illinois Cook County exempt transfer tax" (pos (intField o "price")) id (fun x => if exempt then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-106; {g.year}")]

-- snippet 63391837
-- USC-IL-63391837 | Cook County Code § 74-102(a)
def r_63391837 (g : CanonGlobal) : List Charge :=
  match input g "ilCookNetTransferTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Cook County net transfer tax" (max (pos (intField o "price") - pos (intField o "assumedMortgage")) 0) id (fun x => ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-102(a); {g.year}")]

-- snippet 6dc2a206
-- USC-IL-6dc2a206 | Cook County Code §§ 74-63(5), 74-64(5)
def r_6dc2a206 (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass5aProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 5a property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 2500) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(5), 74-64(5); {g.year}")]

-- snippet 798375ea
-- USC-IL-798375ea | Cook County Code § 74-102(a), (d)
def r_798375ea (g : CanonGlobal) : List Charge :=
  match input g "ilCookTransferTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Cook County grantor transfer tax" (pos (intField o "price")) id (fun x => ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County Code § 74-102(a), (d); {g.year}")]

-- snippet 8a170bf6
-- USC-IL-8a170bf6 | Cook County Code §§ 74-63, 74-64 (Ord. 26-0936)
def r_8a170bf6 (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass8MicroProperty" with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    let assdBp := if pos (intField o "incentiveYear") <= 30 then 1000 else 2500
    [charge .propertyRecurrent s!"Illinois Cook County Class 8 MICRO property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x assdBp) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64 (Ord. 26-0936); {g.year}")]

-- snippet 8c8d814a
-- USC-WI-8c8d814a | Wis. Stat. § 77.70
def r_8c8d814a (g : CanonGlobal) : List Charge :=
  match input g "wiManitowocCountySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Manitowoc County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% Manitowoc County sales and use tax; {g.year}")]

-- snippet 8f9da705
-- USC-IL-8f9da705 | Cook County Code §§ 74-63, 74-64
def r_8f9da705 (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass7cProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let yr := pos (intField o "incentiveYear")
    let assdBp := if yr <= 3 then 1000 else if yr == 4 then 1500 else if yr == 5 then 2000 else 2500
    [charge .propertyRecurrent s!"Illinois Cook County Class 7c property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x assdBp) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63, 74-64; {g.year}")]

-- snippet 925f9399
-- USC-SC-925f9399 | S.C. Code Title 4 Ch. 10; SCDOR /tax/sales
def r_925f9399 (g : CanonGlobal) : List Charge :=
  match input g "scLocalOptionSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Carolina county local option sales tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 100)
       (level := .local) (statute := s!"S.C. Code Title 4 Ch. 10: 1% county local option sales and use tax; {g.year}")]

-- snippet 9782fd9f
-- USC-MO-9782fd9f | RSMo § 149.015.1
def r_9782fd9f (g : CanonGlobal) : List Charge :=
  match input g "moCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Missouri cigarette excise tax" (pos (intField o "cigarettePacks")) id (fun x => x * 17 / 100)
       (level := .state) (statute := s!"RSMo § 149.015.1; {g.year}")]

-- snippet 9fc30710
-- USC-MO-9fc30710 | RSMo § 137.115.1
def r_9fc30710 (g : CanonGlobal) : List Charge :=
  match input g "moPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Missouri personal property tax" (pos (intField o "personalPropertyValue")) id (fun x => bpOf (x / 3) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"RSMo § 137.115.1; {g.year}")]

-- snippet 9fe44302
-- USC-MO-9fe44302 | RSMo § 144.020.1(9)
def r_9fe44302 (g : CanonGlobal) : List Charge :=
  match input g "moVehicleTitlingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Missouri motor vehicle titling sales tax" (pos (intField o "vehiclePurchasePrice")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 144.020.1(9); {g.year}")]

-- snippet a1c8a11a
-- USC-IL-a1c8a11a | Cook County Code §§ 74-63(4), 74-64(4)
def r_a1c8a11a (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass4Property" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 4 property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 2000) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(4), 74-64(4); {g.year}")]

-- snippet aafa60e4
-- USC-WI-aafa60e4 | Wis. Stat. § 77.70
def r_aafa60e4 (g : CanonGlobal) : List Charge :=
  match input g "wiRacineCountySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Racine County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wis. Stat. § 77.70: 0.50% Racine County sales and use tax; {g.year}")]

-- snippet b1422ae2
-- USC-WI-b1422ae2 | Wis. Stat. § 77.701
def r_b1422ae2 (g : CanonGlobal) : List Charge :=
  match input g "wiMilwaukeeCitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin City of Milwaukee sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 200)
       (level := .local) (statute := s!"Wis. Stat. § 77.701: 2.0% City of Milwaukee sales and use tax; {g.year}")]

-- snippet b263c1bb
-- USC-IL-b263c1bb | Cook County Code §§ 74-63(5), 74-64(5)
def r_b263c1bb (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass5bProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 5b property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 2500) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(5), 74-64(5); {g.year}")]

-- snippet c1142d48
-- USC-MO-c1142d48 | RSMo § 143.071.3
def r_c1142d48 (g : CanonGlobal) : List Charge :=
  match input g "moCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Missouri corporate income tax" (pos (intField o "taxableIncome")) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"RSMo § 143.071.3; {g.year}")]

-- snippet ca439317
-- USC-WI-ca439317 | Wis. Stat. § 77.53
def r_ca439317 (g : CanonGlobal) : List Charge :=
  match input g "wiUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin state use tax" (pos (intField o "taxablePurchases")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.53: 5.0% state use tax; {g.year}")]

-- snippet d8aff21d
-- USC-WI-d8aff21d | Wis. Stat. § 77.52
def r_d8aff21d (g : CanonGlobal) : List Charge :=
  match input g "wiRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin retail sales tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.52: 5.0% state retail sales tax; {g.year}")]

-- snippet da03fca1
-- USC-WI-da03fca1 | Wis. Stat. § 77.70(2)
def r_da03fca1 (g : CanonGlobal) : List Charge :=
  match input g "wiMilwaukeeCountySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin Milwaukee County sales and use tax" (pos (intField o "taxableSales")) id (fun x => bpOf x 90)
       (level := .local) (statute := s!"Wis. Stat. § 77.70(2): 0.90% Milwaukee County sales and use tax; {g.year}")]

-- snippet f910ded8
-- USC-IL-f910ded8 | Chicago Municipal Code § 3-33-030(F); 65 ILCS 5/8-3-19
def r_f910ded8 (g : CanonGlobal) : List Charge :=
  match input g "ilChicagoCtaTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Illinois Chicago CTA seller transfer tax" (pos (intField o "price")) id (fun x => ((x + 499) / 500) * 150 / 100)
       (level := .local) (statute := s!"Chicago Municipal Code § 3-33-030(F); 65 ILCS 5/8-3-19; {g.year}")]

-- snippet fd4e9c40
-- USC-IL-fd4e9c40 | Cook County Code §§ 74-63(2), 74-64(2)
def r_fd4e9c40 (g : CanonGlobal) : List Charge :=
  match input g "ilCookClass2Property" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Illinois Cook County Class 2 property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x 1000) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Cook County Code §§ 74-63(2), 74-64(2); {g.year}")]

-- snippet 06732cce
-- USC-MS-06732cce | Miss. Code Ann. § 27-65-17(1)(e)-(f)
def r_06732cce (g : CanonGlobal) : List Charge :=
  match input g "msManufacturingMachinerySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Mississippi manufacturing machinery sales tax" (pos (intField o "amount")) id (fun x => bpOf x 150)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(e)-(f); {g.year}")]

-- snippet 0a4fdebd
-- USC-MS-0a4fdebd | Miss. Code Ann. § 27-65-17(1)(b)-(c)
def r_0a4fdebd (g : CanonGlobal) : List Charge :=
  match input g "msFarmLoggingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Mississippi farm and logging equipment sales tax" (pos (intField o "amount")) id (fun x => bpOf x 150)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(b)-(c); {g.year}")]

-- snippet 0c74c156
-- USC-MS-0c74c156 | Miss. Const. art. IV, § 112; Miss. Code Ann. § 27-35-4
def r_0c74c156 (g : CanonGlobal) : List Charge :=
  match input g "msClassifiedProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assdBp :=
      if boolField o "class3Utility" || boolField o "class4Vehicle" then 3000
      else if boolField o "ownerOccupied" then 1000
      else 1500
    [charge .propertyRecurrent s!"Mississippi classified property tax" (pos (intField o "marketValue")) id (fun x => bpOf (bpOf x assdBp) (pos (intField o "localRateBp")))
       (level := .local) (statute := s!"Miss. Const. art. IV, § 112; Miss. Code Ann. § 27-35-4; {g.year}")]

-- snippet 0db3672c
-- USC-OR-0db3672c | ORS 803.645; OR DMV Fees 11/2026
def r_0db3672c (g : CanonGlobal) : List Charge :=
  match input g "orTripSnoParkPermit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee :=
      if boolField o "heavyVehicleTrip" then 43
      else if boolField o "heavyTrailerTrip" then 10
      else if boolField o "rvTrip" then 35
      else if boolField o "registeredVehicleTrip" then 7
      else if boolField o "regWeightTrip" then 5
      else if boolField o "snowmobileTrip" then 7
      else if boolField o "snoParkDaily" then 4
      else if boolField o "snoPark3Day" then 9
      else if boolField o "snoParkAnnual" then 25
      else 35
    [charge .other s!"Oregon vehicle trip and Sno-Park permit fee" (pos (intField o "permits")) id (fun x => x * fee)
       (level := .state) (statute := s!"ORS 803.645; {g.year}")]

-- snippet 10ca8284
-- USC-MS-10ca8284 | Miss. Code Ann. § 27-65-19
def r_10ca8284 (g : CanonGlobal) : List Charge :=
  match input g "msUtilitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "exemptResidentialOrIndustrial" then 0 else 700
    [charge .salesTax s!"Mississippi commercial utility and telecommunications sales tax" (pos (intField o "amount")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-19; {g.year}")]

-- snippet 3c5451a9
-- USC-MS-3c5451a9 | Miss. Code Ann. §§ 27-65-21, 27-65-18
def r_3c5451a9 (g : CanonGlobal) : List Charge :=
  match input g "msContractorSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let amt := pos (intField o "amount")
    let floating := boolField o "floatingStructure"
    let mfgMach := pos (intField o "manufacturingMachineryAmount")
    let base := if floating || amt > 10000 then amt else 0
    [charge .salesTax s!"Mississippi contractor and floating structure sales tax" base id
       (fun x =>
         let m := min x mfgMach
         bpOf (x - m) 350 + bpOf m 150)
       (level := .state) (statute := s!"Miss. Code Ann. §§ 27-65-21, 27-65-18; {g.year}")]

-- snippet 7164ec1c
-- USC-MS-7164ec1c | Miss. Code Ann. § 27-65-111
def r_7164ec1c (g : CanonGlobal) : List Charge :=
  match input g "msSalesExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := boolField o "snapFood" || boolField o "prescriptionDrugs" || boolField o "agriculturalInputs" || boolField o "interstateCommerce"
    [charge .salesTax s!"Mississippi retail sales tax exemption rule" (pos (intField o "amount")) id (fun x => if exempt then 0 else bpOf x 700)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-111; {g.year}")]

-- snippet 7d1c552e
-- USC-OR-7d1c552e | ORS 803.570; OR DMV Fees 11/2026
def r_7d1c552e (g : CanonGlobal) : List Charge :=
  match input g "orPlateVinFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee :=
      if boolField o "plateTransfer" then 30
      else if boolField o "replacementTwoPlates" then 38
      else if boolField o "replacementOnePlate" then 25
      else if boolField o "onePlate" then 13
      else if boolField o "stickersOnly" then 10
      else if boolField o "vinInspection" then 9
      else 26
    [charge .other s!"Oregon vehicle plate and VIN fee" (pos (intField o "count")) id (fun x => x * fee)
       (level := .state) (statute := s!"ORS 803.570; {g.year}")]

-- snippet 883e0f19
-- USC-OR-883e0f19 | ORS 801.041; OR DMV Fees 11/2026
def r_883e0f19 (g : CanonGlobal) : List Charge :=
  match input g "orCountyVehicleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let twoYr := if boolField o "multnomah" then 112 else if boolField o "washington" || boolField o "clackamas" then 60 else 0
    let mult := if intField o "registrationYears" == 4 then 2 else 1
    [charge .other s!"Oregon county vehicle registration fee" (pos (intField o "vehicles")) id (fun x => x * twoYr * mult)
       (level := .local) (statute := s!"ORS 801.041; {g.year}")]

-- snippet 8d459971
-- USC-MS-8d459971 | Miss. Code Ann. § 27-65-17(1)(g)-(m)
def r_8d459971 (g : CanonGlobal) : List Charge :=
  match input g "msSpecialTppSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if boolField o "electricPowerAssoc" then 100
      else if boolField o "vendingFood" then 800
      else if boolField o "dairy" then 350
      else if boolField o "oilGasEquip" then 450
      else 300
    [charge .salesTax s!"Mississippi special tangible personal property sales tax" (pos (intField o "amount")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(g)-(m); {g.year}")]

-- snippet a500ab15
-- USC-OR-a500ab15 | ORS 803.090; OR DMV Fees 11/2026
def r_a500ab15 (g : CanonGlobal) : List Charge :=
  match input g "orVehicleTitle" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mpg := intField o "combinedMpg"
    let fee :=
      if boolField o "salvage" then 27
      else if boolField o "heavyVehicle" then 90
      else if boolField o "electric" then 192
      else if mpg >= 40 then 116
      else if mpg >= 20 then 106
      else 101
    [charge .other s!"Oregon vehicle title fee" (pos (intField o "titles")) id (fun x => x * fee)
       (level := .state) (statute := s!"ORS 803.090; {g.year}")]

-- snippet aa448519
-- USC-OR-aa448519 | OR DOR Revenue Measures Report 2025
def r_aa448519 (g : CanonGlobal) : List Charge :=
  match input g "orMetroPropertyTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Oregon Metro property tax" (pos (intField o "assessedValue")) id (fun x => x * 5746 / 10000000)
       (level := .local) (statute := s!"OR DOR Revenue Measures Report 2025: $0.5746 per $1,000 AV; {g.year}")]

-- snippet cb4ef6cb
-- USC-OR-cb4ef6cb | ORS 803.105; OR DMV Fees 11/2026
def r_cb4ef6cb (g : CanonGlobal) : List Charge :=
  match input g "orLateTitleTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Oregon late title transfer fee" (pos (intField o "lateDays")) id (fun d => if d > 60 then 50 else if d >= 31 then 25 else 0)
       (level := .state) (statute := s!"ORS 803.105; {g.year}")]

-- snippet e2d9b4f4
-- USC-MS-e2d9b4f4 | Miss. Code Ann. § 27-67-5
def r_e2d9b4f4 (g : CanonGlobal) : List Charge :=
  match input g "msUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "groceries" then 500 else 700
    [charge .salesTax s!"Mississippi state use tax" (pos (intField o "amount")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-67-5; {g.year}")]

-- snippet f2d4014a
-- USC-OR-f2d4014a | ORS 803.420; OR DMV Fees 11/2026
def r_f2d4014a (g : CanonGlobal) : List Charge :=
  match input g "orNewVehicleMcoReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mpg := intField o "combinedMpg"
    let stateTwoYr :=
      if boolField o "oregoEnrolled" then 86
      else if boolField o "motorcycle" then 88
      else if boolField o "electric" then (if g.year == 2025 then 316 else 376)
      else if mpg >= 40 then (if g.year == 2025 then 156 else 216)
      else if mpg >= 20 then 136
      else 126
    let countyTwoYr := if boolField o "multnomah" then 112 else if boolField o "washington" || boolField o "clackamas" then 60 else 0
    let mult := if intField o "registrationYears" == 4 then 2 else 1
    [charge .other s!"Oregon 4-year new vehicle registration fee" (pos (intField o "vehicles")) id (fun x => x * (stateTwoYr + countyTwoYr) * mult)
       (level := .state) (statute := s!"ORS 803.420; {g.year}")]

-- snippet f42b248d
-- USC-MS-f42b248d | Miss. Admin. Code Title 35, Part VI, Ch. 05
def r_f42b248d (g : CanonGlobal) : List Charge :=
  match input g "msAtvUtvProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := pos (intField o "localRateBp")
    [charge .propertyRecurrent s!"Mississippi ATV and UTV property tax" (pos (intField o "marketValue")) id
       (fun x => if g.year >= 2026 then 0 else bpOf (bpOf x 3000) rateBp)
       (level := .local) (statute := s!"Miss. Admin. Code Title 35, Part VI, Ch. 05; {g.year}")]

-- snippet f4d7543b
-- USC-MS-f4d7543b | Miss. Code Ann. §§ 27-33-1 to 27-33-75
def r_f4d7543b (g : CanonGlobal) : List Charge :=
  match input g "msHomesteadProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := pos (intField o "localRateBp")
    let vet100 := boolField o "disabledVeteran100"
    let age65Dis := boolField o "age65OrDisabled"
    [charge .propertyRecurrent s!"Mississippi homestead property tax" (pos (intField o "assessedValue")) id
       (fun x =>
         if vet100 then 0
         else if age65Dis then bpOf (max (x - 7500) 0) rateBp
         else
           let gross := bpOf x rateBp
           let credit := min 300 (bpOf (min x 7500) 400)
           max (gross - credit) 0)
       (level := .local) (statute := s!"Miss. Code Ann. §§ 27-33-1 to 27-33-75; {g.year}")]

-- snippet fd013ea9
-- USC-MS-fd013ea9 | Miss. Code Ann. §§ 27-65-22, 27-65-23, 27-65-231
def r_fd013ea9 (g : CanonGlobal) : List Charge :=
  match input g "msServicesRentalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if boolField o "shortTermVehicleRental" then 1100
      else if boolField o "publicColiseum" then 300
      else 700
    [charge .salesTax s!"Mississippi admissions, services, and vehicle rental tax" (pos (intField o "amount")) id (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"Miss. Code Ann. §§ 27-65-22, 27-65-23, 27-65-231; {g.year}")]

def family : Family :=
  { name := "1200 usb5g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_17d97e31 g ++ r_2b4e806e g ++ r_39f19744 g ++ r_3b7007cc g ++ r_3ddc90f1 g ++ r_474b32bd g ++ r_5a29166f g ++ r_6075be42 g ++ r_63391837 g ++ r_6dc2a206 g ++ r_798375ea g ++ r_8a170bf6 g ++ r_8c8d814a g ++ r_8f9da705 g ++ r_925f9399 g ++ r_9782fd9f g ++ r_9fc30710 g ++ r_9fe44302 g ++ r_a1c8a11a g ++ r_aafa60e4 g ++ r_b1422ae2 g ++ r_b263c1bb g ++ r_c1142d48 g ++ r_ca439317 g ++ r_d8aff21d g ++ r_da03fca1 g ++ r_f910ded8 g ++ r_fd4e9c40 g ++ r_06732cce g ++ r_0a4fdebd g ++ r_0c74c156 g ++ r_0db3672c g ++ r_10ca8284 g ++ r_3c5451a9 g ++ r_7164ec1c g ++ r_7d1c552e g ++ r_883e0f19 g ++ r_8d459971 g ++ r_a500ab15 g ++ r_aa448519 g ++ r_cb4ef6cb g ++ r_e2d9b4f4 g ++ r_f2d4014a g ++ r_f42b248d g ++ r_f4d7543b g ++ r_fd013ea9 g }

def families : List Family := [family]

end UsGlobal.Usb5gTaxes

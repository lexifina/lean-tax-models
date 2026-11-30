import UsGlobal.Pit

/-!
# WA, FL, US-TR: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb7gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb7g/ -/

-- snippet 00ede426
-- USC-FL-00ede426 | Fla. Stat. § 212.05(1)(a)
def r_00ede426 (g : CanonGlobal) : List Charge :=
  match input g "flRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida retail sales and use tax" (pos (intField o "taxableSales")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a); {g.year}")]

-- snippet 0149ff73
-- USC-WA-0149ff73 | RCW 82.08.0273
def r_0149ff73 (g : CanonGlobal) : List Charge :=
  match input g "waNonresidentSalesTaxRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eligible := pos (intField o "eligibleNonresidentPurchases")
    let nonEligible := pos (intField o "nonEligiblePurchases")
    let stateTaxOnEligible := eligible * 650 / 10000
    let remitted := boolField o "qualifyingNonresident" && stateTaxOnEligible >= 25
    let taxable := nonEligible + (if remitted then 0 else eligible)
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington state sales tax after nonresident remittance" (eligible + nonEligible) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0273; {g.year}")]

-- snippet 01ad5350
-- USC-FL-01ad5350 | Fla. Stat. §§ 201.02(1)(a), 201.031(1)
def r_01ad5350 (g : CanonGlobal) : List Charge :=
  match input g "flMiamiDadeDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents : Int := if boolField o "singleFamily" then 60 else 105
    [charge .transactions s!"Florida Miami-Dade deed tax and surtax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * rateCents / 100)
       (level := .state) (statute := s!"Fla. Stat. §§ 201.02(1)(a), 201.031(1); {g.year}")]

-- snippet 12c93a19
-- USC-FL-12c93a19 | Fla. Stat. § 212.055(1),(12)
def r_12c93a19 (g : CanonGlobal) : List Charge :=
  match input g "flCountySalesSurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "repealed" then [] else
    let rawBp := pos (intField o "rateBp")
    let rateBp := if rawBp == 0 then 100 else min rawBp 100
    [charge .salesTax s!"Florida county discretionary sales surtax" (pos (intField o "taxableSales")) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 212.055(1),(12); {g.year}")]

-- snippet 2f627631
-- USC-FL-2f627631 | Fla. Stat. § 212.05(1)(a)1.b.
def r_2f627631 (g : CanonGlobal) : List Charge :=
  match input g "flMobileHomeSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Florida new mobile home sales tax" (pos (intField o "newMobileHomePurchase")) id (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05(1)(a)1.b.; {g.year}")]

-- snippet 31868a85
-- USC-FL-31868a85 | Fla. Stat. § 201.02(2),(4)
def r_31868a85 (g : CanonGlobal) : List Charge :=
  match input g "flCoopLandTrustTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida cooperative and land trust transfer tax" (pos (intField o "consideration")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(2),(4); {g.year}")]

-- snippet 3fc819bd
-- USC-WA-3fc819bd | RCW 82.08.0293; RCW 82.12.0293
def r_3fc819bd (g : CanonGlobal) : List Charge :=
  match input g "waGroceryFoodExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grocery := pos (intField o "groceryFoodAmount")
    let taxable := pos (intField o "preparedFoodAmount") + pos (intField o "softDrinksAmount")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington food sales tax net of grocery exemption" (grocery + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0293; RCW 82.12.0293; {g.year}")]

-- snippet 48c9fd98
-- USC-FL-48c9fd98 | Fla. Stat. § 201.02(8),(9),(11)
def r_48c9fd98 (g : CanonGlobal) : List Charge :=
  match input g "flSpecialDeedBase" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "employeeRelocationExempt" then [] else
    let bid := pos (intField o "foreclosureBid")
    let base := if bid > 0 then bid else pos (intField o "consideration")
    let gross := base + pos (intField o "forgivenMortgageDebt")
    [charge .transactions s!"Florida short sale and foreclosure deed tax" gross (fun _ => base)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(8),(9),(11); {g.year}")]

-- snippet 63e4f159
-- USC-WA-63e4f159 | RCW 82.08.0281; RCW 82.12.0275
def r_63e4f159 (g : CanonGlobal) : List Charge :=
  match input g "waPrescriptionProstheticExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (intField o "prescriptionDrugAmount") + pos (intField o "prostheticDeviceAmount")
    let taxable := pos (intField o "nonExemptMedicalSupplies")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington medical sales tax net of prescription exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.0281; RCW 82.12.0275; {g.year}")]

-- snippet 6a3600ab
-- USC-FL-6a3600ab | Fla. Stat. § 196.031(7)
def r_6a3600ab (g : CanonGlobal) : List Charge :=
  match input g "flDamagedHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let keepsExemption := !boolField o "homesteadDamagedUninhabitable" || (boolField o "intendsToRebuild" && pos (intField o "yearsSinceDamage") <= 5)
    let ex := if keepsExemption then pos (intField o "homesteadExemption") else 0
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida damaged homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(7); {g.year}")]

-- snippet 728f9ef9
-- USC-WA-728f9ef9 | RCW 82.08.020(2)(a)
def r_728f9ef9 (g : CanonGlobal) : List Charge :=
  match input g "waRentalCarAdditionalTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "rentalCarAmount")
    if base == 0 then [] else
    let rBp := if g.year == 2025 then 590 else 1190
    [charge .salesTax s!"Washington additional car rental sales tax" base id (fun x => x * rBp / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(2)(a); {g.year}")]

-- snippet 7b9c38a0
-- USC-FL-7b9c38a0 | Fla. Stat. § 201.02(1)(b)
def r_7b9c38a0 (g : CanonGlobal) : List Charge :=
  match input g "flConduitEntityTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if pos (intField o "yearsHeld") > 3 then [] else
    let rawShare := pos (intField o "realtyShareBp")
    let shareBp := if rawShare == 0 then 10000 else min rawShare 10000
    let base := (pos (intField o "consideration")) * shareBp / 10000
    [charge .transactions s!"Florida conduit entity transfer tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(b); {g.year}")]

-- snippet 87816dd5
-- USC-WA-87816dd5 | RCW 82.12.020
def r_87816dd5 (g : CanonGlobal) : List Charge :=
  match input g "waStateUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "untaxedUseAmount")
    if base == 0 then [] else
    [charge .salesTax s!"Washington state use tax" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.12.020; {g.year}")]

-- snippet 91a0b9aa
-- USC-FL-91a0b9aa | Fla. Stat. § 196.031(8)
def r_91a0b9aa (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadExemptionOrder" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let hsEx := pos (intField o "homesteadExemption")
    let otherEx := pos (intField o "otherExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida ordered-exemption property tax" assessed (fun x => max (max (x - hsEx) 0 - otherEx) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(8); {g.year}")]

-- snippet 956e5dc0
-- USC-WA-956e5dc0 | RCW 82.08.02565; RCW 82.12.02565
def r_956e5dc0 (g : CanonGlobal) : List Charge :=
  match input g "waManufacturingMachineryExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := pos (intField o "manufacturingMachineryAmount")
    let taxable := pos (intField o "nonQualifyingEquipmentAmount")
    if taxable == 0 then [] else
    [charge .salesTax s!"Washington equipment sales tax net of M&E exemption" (exempt + taxable) (fun _ => taxable)
       (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.02565; RCW 82.12.02565; {g.year}")]

-- snippet 959101d0
-- USC-WA-959101d0 | RCW 82.08.020(1)(b)-(e)
def r_959101d0 (g : CanonGlobal) : List Charge :=
  match input g "waRetailSalesDigitalServices" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "digitalGoodsAmount") + pos (intField o "retailServicesAmount") + pos (intField o "warrantiesAmount")
    if base == 0 then [] else
    [charge .salesTax s!"Washington retail sales tax on digital goods and services" base id (fun x => x * 650 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(1)(b)-(e); {g.year}")]

-- snippet 9fd25119
-- USC-FL-9fd25119 | Fla. Stat. § 193.155
def r_9fd25119 (g : CanonGlobal) : List Charge :=
  match input g "flSaveOurHomes" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := pos (intField o "priorAssessedValue")
    let justVal := pos (intField o "justValue")
    let capBp := min 300 (pos (intField o "cpiBp"))
    let cappedAssessed := min justVal (prior + prior * capBp / 10000)
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida Save Our Homes property tax" justVal (fun _ => cappedAssessed) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 193.155; {g.year}")]

-- snippet ade92848
-- USC-FL-ade92848 | Fla. Stat. § 212.05
def r_ade92848 (g : CanonGlobal) : List Charge :=
  match input g "flBoatSalesRepair" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let purchase := pos (intField o "boatPurchase")
    let repair := pos (intField o "boatRepair")
    [charge .salesTax s!"Florida boat sales and repair tax" (purchase + repair) id
       (fun _ => min (purchase * 600 / 10000) 18000 + min (repair * 600 / 10000) 60000)
       (level := .state) (statute := s!"Fla. Stat. § 212.05; {g.year}")]

-- snippet b12854a2
-- USC-WA-b12854a2 | RCW 82.08.020(4)
def r_b12854a2 (g : CanonGlobal) : List Charge :=
  match input g "waRecreationalVesselTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "recreationalVesselSale")
    if base == 0 then [] else
    [charge .salesTax s!"Washington additional recreational vessel sales tax" base id (fun x => x * 50 / 10000)
       (level := .state) (statute := s!"RCW 82.08.020(4); {g.year}")]

-- snippet c2b7469f
-- USC-FL-c2b7469f | Fla. Stat. § 201.02(1)(a)
def r_c2b7469f (g : CanonGlobal) : List Charge :=
  match input g "flDeedConsideration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (intField o "consideration") + pos (intField o "unassumedMortgage") + pos (intField o "exchangeFmv")
    [charge .transactions s!"Florida deed documentary stamp tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(a); {g.year}")]

-- snippet d125f390
-- USC-FL-d125f390 | Fla. Stat. § 201.08(1)
def r_d125f390 (g : CanonGlobal) : List Charge :=
  match input g "flPromissoryNoteStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida promissory note documentary stamp tax" (pos (intField o "promissoryNoteAmount")) id
       (fun (x : Int) => min (((x + 99) / 100) * 35 / 100) 2450)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet d797d414
-- USC-FL-d797d414 | Fla. Stat. § 201.02(7)(a)-(b)
def r_d797d414 (g : CanonGlobal) : List Charge :=
  match input g "flMaritalHomesteadDeed" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gross := pos (intField o "dissolutionMaritalHome") + pos (intField o "interspousalHomesteadMortgage") + pos (intField o "nonExemptConsideration")
    let taxable := pos (intField o "nonExemptConsideration")
    if taxable == 0 then [] else
    [charge .transactions s!"Florida marital and homestead deed tax" gross (fun _ => taxable)
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(7)(a)-(b); {g.year}")]

-- snippet ddb7da6b
-- USC-FL-ddb7da6b | Fla. Stat. § 201.02(1)(c)
def r_ddb7da6b (g : CanonGlobal) : List Charge :=
  match input g "flTrustEntityConversion" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Florida trust conversion documentary stamp tax" (pos (intField o "propertyFmv")) id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(1)(c); {g.year}")]

-- snippet e82128da
-- USC-FL-e82128da | Fla. Stat. § 201.08(1)
def r_e82128da (g : CanonGlobal) : List Charge :=
  match input g "flMortgageStamp" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Florida mortgage documentary stamp tax" (pos (intField o "mortgageAmount")) id
       (fun (x : Int) => ((x + 99) / 100) * 35 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.08(1); {g.year}")]

-- snippet e99260fe
-- USC-FL-e99260fe | Fla. Stat. § 201.02(5)
def r_e99260fe (g : CanonGlobal) : List Charge :=
  match input g "flPartnershipRealtyDist" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := if boolField o "nonContributingPartner" then pos (intField o "consideration") else pos (intField o "nonRecourseMortgage")
    if base == 0 then [] else
    [charge .transactions s!"Florida partnership realty conveyance tax" base id
       (fun (x : Int) => ((x + 99) / 100) * 70 / 100)
       (level := .state) (statute := s!"Fla. Stat. § 201.02(5); {g.year}")]

-- snippet f75142ee
-- USC-FL-f75142ee | Fla. Stat. § 196.031(6)
def r_f75142ee (g : CanonGlobal) : List Charge :=
  match input g "flHomesteadDualResidency" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (intField o "assessedValue")
    let ex := if boolField o "otherStateHomesteadExemption" then 0 else pos (intField o "homesteadExemption")
    let rateBp := pos (intField o "millageBp")
    [charge .propertyRecurrent s!"Florida homestead property tax" assessed (fun x => max (x - ex) 0) (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Fla. Stat. § 196.031(6); {g.year}")]

-- snippet 05f35b92
-- USC-WA-05f35b92 | RCW 82.38.030(1)-(9), (12)
def r_05f35b92 (g : CanonGlobal) : List Charge :=
  match input g "waMotorFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if boolField o "onOrAfterJul1" then 554 else 494)
      else (if boolField o "onOrAfterJul1" then 565 else 554)
    [charge .excise s!"Washington motor fuel excise tax" (pos (intField o "gasolineGallons")) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(1)-(9), (12); {g.year}")]

-- snippet 225b1abe
-- USC-WA-225b1abe | RCW 84.55.010
def r_225b1abe (g : CanonGlobal) : List Charge :=
  match input g "waPropertyLevyLimit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Washington regular property levy growth limit" (pos (intField o "priorDistrictLevy")) id (fun x => x * 101 / 100 + pos (intField o "newConstructionLevy"))
       (level := .local) (statute := s!"RCW 84.55.010; {g.year}")]

-- snippet 26cb1217
-- USC-WA-26cb1217 | RCW 82.45.180
def r_26cb1217 (g : CanonGlobal) : List Charge :=
  match input g "waReetTechFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington REET technology transaction fee" (pos (intField o "affidavits")) id (fun x => if boolField o "exemptTransfer" then max (x * 5) 10 else x * 5)
       (level := .state) (statute := s!"RCW 82.45.180; {g.year}")]

-- snippet 301db128
-- USC-WA-301db128 | RCW 84.04.080; RCW 84.36.070; RCW 84.36.110
def r_301db128 (g : CanonGlobal) : List Charge :=
  match input g "waBusinessPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := if boolField o "soleProprietor" then 15000 else 0
    let rateBp := min (if intField o "levyRateBp" > 0 then intField o "levyRateBp" else 100) 100
    [charge .propertyRecurrent s!"Washington business personal property tax" (pos (intField o "businessPersonalPropertyValue")) id (fun x => max (x - exempt) 0 * rateBp / 10000)
       (level := .state) (statute := s!"RCW 84.04.080; RCW 84.36.070; RCW 84.36.110; {g.year}")]

-- snippet 31a1002f
-- USC-WA-31a1002f | RCW 46.17.323; RCW 46.17.324
def r_31a1002f (g : CanonGlobal) : List Charge :=
  match input g "waEvHybridRegFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hybrids := pos (intField o "hybridVehicles")
    [charge .other s!"Washington electric and hybrid vehicle registration fee" (pos (intField o "electricVehicles")) id (fun x => x * 225 + hybrids * 75)
       (level := .state) (statute := s!"RCW 46.17.323; RCW 46.17.324; {g.year}")]

-- snippet 3a251a63
-- USC-WA-3a251a63 | RCW 82.29A.030
def r_3a251a63 (g : CanonGlobal) : List Charge :=
  match input g "waLeaseholdExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington leasehold excise tax" (pos (intField o "publicPropertyLeaseRent")) id (fun x => x * 1284 / 10000)
       (level := .state) (statute := s!"RCW 82.29A.030; {g.year}")]

-- snippet 3b3e179f
-- USC-WA-3b3e179f | Wash. Const. art. VII, § 2; RCW 84.52.050
def r_3b3e179f (g : CanonGlobal) : List Charge :=
  match input g "waRegularPropertyCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let reqBp := if intField o "requestedRateBp" > 0 then intField o "requestedRateBp" else 100
    [charge .propertyRecurrent s!"Washington regular property tax cap" (pos (intField o "assessedValue")) id (fun x => x * min reqBp 100 / 10000)
       (level := .state) (statute := s!"Wash. Const. art. VII, § 2; RCW 84.52.050; {g.year}")]

-- snippet 3d6b85e4
-- USC-WA-3d6b85e4 | RCW 82.14B.030; RCW 82.86.020
def r_3d6b85e4 (g : CanonGlobal) : List Charge :=
  match input g "waTelecomLineExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let months := max (pos (intField o "months")) 1
    [charge .excise s!"Washington 911 and 988 line excise tax" (pos (intField o "wirelessLines")) id (fun x => x * months * 65 / 100)
       (level := .state) (statute := s!"RCW 82.14B.030; RCW 82.86.020; {g.year}")]

-- snippet 3dc8490a
-- USC-WA-3dc8490a | RCW 82.04.440
def r_3dc8490a (g : CanonGlobal) : List Charge :=
  match input g "waMultipleActivitiesBno" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sellTax := pos (intField o "sellingBnoDue")
    [charge .cit s!"Washington B&O tax after multiple activities credit" (pos (intField o "manufacturingBnoDue")) id (fun x => x + sellTax - min x sellTax)
       (level := .state) (statute := s!"RCW 82.04.440; {g.year}")]

-- snippet 464b10d9
-- USC-WA-464b10d9 | RCW 82.04.299(1)
def r_464b10d9 (g : CanonGlobal) : List Charge :=
  match input g "waAdvancedComputingSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 then 122 else 750
    [charge .cit s!"Washington select advanced computing B&O surcharge" (pos (intField o "advancedComputingReceipts")) id (fun x => min (x * rateBp / 10000) 75000000)
       (level := .state) (statute := s!"RCW 82.04.299(1); {g.year}")]

-- snippet 4fb09101
-- USC-WA-4fb09101 | RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1
def r_4fb09101 (g : CanonGlobal) : List Charge :=
  match input g "waAgTimberReet" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Washington agricultural and timberland REET" (pos (intField o "realEstateSalePrice")) id (fun x => x * 128 / 10000)
       (level := .state) (statute := s!"RCW 82.45.060(1)(c); Laws 2026 ch. 171 § 1; {g.year}")]

-- snippet 5eaf7d69
-- USC-WA-5eaf7d69 | RCW 82.38.030(10)
def r_5eaf7d69 (g : CanonGlobal) : List Charge :=
  match input g "waDieselFuelExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateTenthsCent :=
      if g.year == 2025 then (if boolField o "onOrAfterJul1" then 584 else 494)
      else (if boolField o "onOrAfterJul1" then 595 else 584)
    [charge .excise s!"Washington special fuel diesel excise tax" (pos (intField o "dieselGallons")) id (fun x => x * rateTenthsCent / 1000)
       (level := .state) (statute := s!"RCW 82.38.030(10); {g.year}")]

-- snippet 62aed482
-- USC-WA-62aed482 | RCW 83.100.040(2)(b)
def r_62aed482 (g : CanonGlobal) : List Charge :=
  match input g "waEstateApportioned" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let waProp := pos (intField o "waPropertyValue")
    let gross := pos (intField o "grossEstateValue")
    [charge .estate s!"Washington apportioned estate tax" (pos (intField o "waTaxableEstate")) id (fun x => if gross > 0 then calcEstate x * min waProp gross / gross else calcEstate x)
       (level := .state) (statute := s!"RCW 83.100.040(2)(b); {g.year}")]

-- snippet 7065277f
-- USC-WA-7065277f | Laws 2025 ch. 420 § 201 (Chapter 82.04 RCW)
def r_7065277f (g : CanonGlobal) : List Charge :=
  match input g "waHighGrossBnoSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Washington high gross income B&O surcharge" (pos (intField o "waTaxableGrossReceipts")) id (fun x => if g.year >= 2026 then max (x - 250000000) 0 * 50 / 10000 else 0)
       (level := .state) (statute := s!"Laws 2025 ch. 420 § 201; {g.year}")]

-- snippet 8b81fcda
-- USC-WA-8b81fcda | RCW 82.08.150(1)-(2), (5)-(6)
def r_8b81fcda (g : CanonGlobal) : List Charge :=
  match input g "waSpiritsExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isLic := boolField o "isLicensee"
    let pctBp := if isLic then 1370 else 2050
    let literRate := if isLic then 24408 else 37708
    let liters := pos (intField o "spiritsLiters")
    [charge .excise s!"Washington spirits retail and liter tax" (pos (intField o "spiritsRetailPrice")) id (fun x => (x * pctBp + liters * literRate) / 10000)
       (level := .state) (statute := s!"RCW 82.08.150(1)-(2), (5)-(6); {g.year}")]

-- snippet 8e13b331
-- USC-WA-8e13b331 | RCW 84.38.030
def r_8e13b331 (g : CanonGlobal) : List Charge :=
  match input g "waSeniorPropertyDeferral" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let eqCap := pos (intField o "equityValue") * 80 / 100
    [charge .propertyRecurrent s!"Washington property tax after senior deferral" (pos (intField o "annualPropertyTax")) id (fun x => if boolField o "eligibleSeniorOrDisabled" then max (x - min x eqCap) 0 else x)
       (level := .state) (statute := s!"RCW 84.38.030; {g.year}")]

-- snippet ab9e893b
-- USC-WA-ab9e893b | RCW 84.33.041
def r_ab9e893b (g : CanonGlobal) : List Charge :=
  match input g "waTimberExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyCred := pos (intField o "countyCredit")
    [charge .excise s!"Washington timber excise tax" (pos (intField o "harvestedTimberStumpageValue")) id (fun x => x * 500 / 10000 - min countyCred (x * 400 / 10000))
       (level := .state) (statute := s!"RCW 84.33.041; {g.year}")]

-- snippet ad5eb678
-- USC-WA-ad5eb678 | RCW 83.100.047
def r_ad5eb678 (g : CanonGlobal) : List Charge :=
  match input g "waEstateQtipDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let qtip := pos (intField o "stateQtipElection")
    [charge .estate s!"Washington estate tax after QTIP election" (pos (intField o "waTaxableEstateBeforeQtip")) id (fun x => calcEstate (max (x - qtip) 0))
       (level := .state) (statute := s!"RCW 83.100.047; {g.year}")]

-- snippet af31cd4f
-- USC-WA-af31cd4f | RCW 82.16.020(1)
def r_af31cd4f (g : CanonGlobal) : List Charge :=
  match input g "waPublicUtilityTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let water := pos (intField o "waterRevenue")
    let gas := pos (intField o "gasRevenue")
    let transit := pos (intField o "urbanTransitRevenue")
    let other := pos (intField o "otherUtilityRevenue")
    [charge .excise s!"Washington public utility gross-revenue tax" (pos (intField o "electricUtilityGrossRevenue")) id (fun x => (x * 38734 + water * 50290 + gas * 38520 + transit * 6420 + other * 19260) / 1000000)
       (level := .state) (statute := s!"RCW 82.16.020(1); {g.year}")]

-- snippet b9c2e464
-- USC-WA-b9c2e464 | RCW 69.50.535
def r_b9c2e464 (g : CanonGlobal) : List Charge :=
  match input g "waCannabisExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Washington retail cannabis excise tax" (pos (intField o "cannabisRetailAmount")) id (fun x => x * 3700 / 10000)
       (level := .state) (statute := s!"RCW 69.50.535; {g.year}")]

-- snippet bc1f03cb
-- USC-WA-bc1f03cb | RCW 84.34.060; RCW 84.34.108
def r_bc1f03cb (g : CanonGlobal) : List Charge :=
  match input g "waCurrentUseProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := min (if intField o "levyRateBp" > 0 then intField o "levyRateBp" else 100) 100
    let mkt := pos (intField o "marketValue")
    [charge .propertyRecurrent s!"Washington current-use property and rollback tax" (pos (intField o "farmCurrentUseValue")) id (fun x =>
      let curTax := x * rateBp / 10000
      let rollback := if boolField o "withdrawn" then (7 * (max (mkt - x) 0 * rateBp / 10000)) * 120 / 100 else 0
      curTax + rollback)
       (level := .local) (statute := s!"RCW 84.34.060; RCW 84.34.108; {g.year}")]

-- snippet df95a441
-- USC-WA-df95a441 | RCW 83.100.046
def r_df95a441 (g : CanonGlobal) : List Charge :=
  match input g "waEstateFarmDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let calcEstate := fun (t : Int) =>
      if boolField o "jul2025ToJun2026" then
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1700 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 2300 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 2600 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 3000 / 10000 +
        max (t - 9000000) 0 * 3500 / 10000
      else
        min t 1000000 * 1000 / 10000 +
        min (max (t - 1000000) 0) 1000000 * 1400 / 10000 +
        min (max (t - 2000000) 0) 1000000 * 1500 / 10000 +
        min (max (t - 3000000) 0) 1000000 * 1600 / 10000 +
        min (max (t - 4000000) 0) 2000000 * 1800 / 10000 +
        min (max (t - 6000000) 0) 1000000 * 1900 / 10000 +
        min (max (t - 7000000) 0) 2000000 * 1950 / 10000 +
        max (t - 9000000) 0 * 2000 / 10000
    let farmDed := pos (intField o "qualifiedFarmProperty")
    [charge .estate s!"Washington estate tax after farm deduction" (pos (intField o "waTaxableEstateBeforeFarm")) id (fun x => calcEstate (max (x - farmDed) 0))
       (level := .state) (statute := s!"RCW 83.100.046; {g.year}")]

-- snippet eaed4fdc
-- USC-WA-eaed4fdc | RCW 82.24.020; RCW 82.26.020; RCW 82.25.010
def r_eaed4fdc (g : CanonGlobal) : List Charge :=
  match input g "waTobaccoVaporExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let openMl := pos (intField o "openVaporMl")
    let closedMl := pos (intField o "closedVaporMl")
    [charge .excise s!"Washington cigarette and vapor excise tax" (pos (intField o "cigarettePacks")) id (fun x => (x * 3025 + openMl * 90 + closedMl * 270) / 1000)
       (level := .state) (statute := s!"RCW 82.24.020; RCW 82.26.020; RCW 82.25.010; {g.year}")]

-- snippet fa26c536
-- USC-WA-fa26c536 | RCW 82.04.29004
def r_fa26c536 (g : CanonGlobal) : List Charge :=
  match input g "waFinancialInstSurtax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if g.year == 2025 && !boolField o "onOrAfterOct2025" then 120 else 150
    [charge .cit s!"Washington specified financial institution B&O surtax" (pos (intField o "financialInstServiceReceipts")) id (fun x => if intField o "consolidatedNetIncome" >= 1000000000 then x * rateBp / 10000 else 0)
       (level := .state) (statute := s!"RCW 82.04.29004; {g.year}")]

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00ede426 g ++ r_0149ff73 g ++ r_01ad5350 g ++ r_12c93a19 g ++ r_2f627631 g ++ r_31868a85 g ++ r_3fc819bd g ++ r_48c9fd98 g ++ r_63e4f159 g ++ r_6a3600ab g ++ r_728f9ef9 g ++ r_7b9c38a0 g ++ r_87816dd5 g ++ r_91a0b9aa g ++ r_956e5dc0 g ++ r_959101d0 g ++ r_9fd25119 g ++ r_ade92848 g ++ r_b12854a2 g ++ r_c2b7469f g ++ r_d125f390 g ++ r_d797d414 g ++ r_ddb7da6b g ++ r_e82128da g ++ r_e99260fe g ++ r_f75142ee g ++ r_05f35b92 g ++ r_225b1abe g ++ r_26cb1217 g ++ r_301db128 g ++ r_31a1002f g ++ r_3a251a63 g ++ r_3b3e179f g ++ r_3d6b85e4 g ++ r_3dc8490a g ++ r_464b10d9 g ++ r_4fb09101 g ++ r_5eaf7d69 g ++ r_62aed482 g ++ r_7065277f g ++ r_8b81fcda g ++ r_8e13b331 g ++ r_ab9e893b g ++ r_ad5eb678 g ++ r_af31cd4f g ++ r_b9c2e464 g ++ r_bc1f03cb g ++ r_df95a441 g ++ r_eaed4fdc g ++ r_fa26c536 g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes

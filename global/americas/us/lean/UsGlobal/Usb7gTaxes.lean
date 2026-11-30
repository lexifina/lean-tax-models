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

def family : Family :=
  { name := "1200 usb7g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00ede426 g ++ r_01ad5350 g ++ r_12c93a19 g ++ r_2f627631 g ++ r_31868a85 g ++ r_48c9fd98 g ++ r_6a3600ab g ++ r_7b9c38a0 g ++ r_91a0b9aa g ++ r_9fd25119 g ++ r_ade92848 g ++ r_c2b7469f g ++ r_d125f390 g ++ r_d797d414 g ++ r_ddb7da6b g ++ r_e82128da g ++ r_e99260fe g ++ r_f75142ee g ++ r_0149ff73 g ++ r_3fc819bd g ++ r_63e4f159 g ++ r_728f9ef9 g ++ r_87816dd5 g ++ r_956e5dc0 g ++ r_959101d0 g ++ r_b12854a2 g }

def families : List Family := [family]

end UsGlobal.Usb7gTaxes

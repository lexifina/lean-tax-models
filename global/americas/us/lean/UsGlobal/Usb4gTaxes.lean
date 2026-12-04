import UsGlobal.Pit

/-!
# PA, MA: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb4gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb4g/ -/

-- snippet 023eb6ff
-- USC-US-ST-023eb6ff | Tex. Tax Code §§ 151.0242, 151.051
def r_023eb6ff (g : CanonGlobal) : List Charge :=
  match input g "txMarketplaceProviderSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let combined := max (intField o "txMarketplaceSales") 0 + max (intField o "txDirectSales") 0
    if !boolField o "isMarketplaceProvider" || combined < 500000 then [] else
    [charge .salesTax s!"Texas marketplace provider state sales tax" (pos (intField o "txMarketplaceSales")) id
       (fun x => bpOf x 625)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.0242, 151.051; {g.year}")]

-- snippet 02491227
-- USC-NM-02491227 | NMSA 1978 § 7-9-17
def r_02491227 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtWageExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "exemptWages") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of wage exemption" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-17; § 7-9-4(A)(2); {g.year}")]

-- snippet 086adced
-- USC-PA-086adced | 47 P.S. § 795
def r_086adced (g : CanonGlobal) : List Charge :=
  match input g "paLiquorEmergencyTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Pennsylvania liquor emergency tax" (pos (intField o "netPrice")) id (fun x => x * 18 / 100)
       (level := .state) (statute := s!"47 P.S. § 795; {g.year}")]

-- snippet 0bb7813d
-- USC-SD-0bb7813d | S.D. Codified Laws § 10-46-2.2; 2023 S.D. Sess. Laws ch. 32, §§ 10, 19
def r_0bb7813d (g : CanonGlobal) : List Charge :=
  match input g "sdRentalDigitalUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota rental and digital use tax" (pos (intField o "rentalPrice")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-46-2.2; {g.year}")]

-- snippet 128cb4bb
-- USC-PA-128cb4bb | 16 P.S. § 6152-B(a)
def r_128cb4bb (g : CanonGlobal) : List Charge :=
  match input g "paAlleghenySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania Allegheny County local sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"16 P.S. § 6152-B(a); {g.year}")]

-- snippet 15d8fdcb
-- USC-NM-15d8fdcb | NMSA 1978 § 7-9-119(A)
def r_15d8fdcb (g : CanonGlobal) : List Charge :=
  match input g "nmGrtDispenserAlcoholDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := max (intField o "dispenserAlcoholReceipts") 0
    let ded := if g.year == 2025 && boolField o "qualifyingDispenser" then min receipts 50000 else 0
    let taxable := max (receipts - ded) 0
    [charge .salesTax s!"New Mexico dispenser alcohol gross receipts tax" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-119(A); § 7-9-4(A)(2); {g.year}")]

-- snippet 16622a8c
-- USC-MA-16622a8c | M.G.L. c. 59; City of Worcester
def r_16622a8c (g : CanonGlobal) : List Charge :=
  match input g "maWorcesterProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "commercial" then 2906 else 1328
    [charge .propertyRecurrent s!"Massachusetts Worcester property tax" (pos (intField o "assessedValue")) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"M.G.L. c. 59; City of Worcester FY2026; {g.year}")]

-- snippet 18357203
-- USC-MA-18357203 | M.G.L. c. 64I, § 2
def r_18357203 (g : CanonGlobal) : List Charge :=
  match input g "maUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Massachusetts use tax" (pos (intField o "outOfStateUntaxedPurchase")) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64I, § 2; {g.year}")]

-- snippet 186032eb
-- USC-SD-186032eb | S.D. Codified Laws § 10-45-5.3; 2023 S.D. Sess. Laws ch. 32, §§ 3, 19
def r_186032eb (g : CanonGlobal) : List Charge :=
  match input g "sdOilGasFieldServicesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota oil and gas field services tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-5.3; {g.year}")]

-- snippet 187f5093
-- USC-SD-187f5093 | S.D. Codified Laws § 10-45-6; 2023 S.D. Sess. Laws ch. 32, §§ 4, 19
def r_187f5093 (g : CanonGlobal) : List Charge :=
  match input g "sdUtilityRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota utility retail sales tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-6; {g.year}")]

-- snippet 19094ea2
-- USC-PA-19094ea2 | 75 Pa.C.S. §§ 9002, 9004(b), 9502(a)(1)-(5)
def r_19094ea2 (g : CanonGlobal) : List Charge :=
  match input g "paOilCompanyFranchiseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gas := max (intField o "motorFuelGallons") 0 + max (intField o "gasolineGallons") 0
    let diesel := max (intField o "undyedDieselGallons") 0
    let avgas := max (intField o "avgasGallons") 0
    let jet := max (intField o "jetFuelGallons") 0
    let totalGal := gas + diesel + avgas + jet
    [charge .excise s!"Pennsylvania oil company franchise tax" (pos totalGal) id
       (fun _ => gas * 576 / 1000 + diesel * 741 / 1000 + avgas * 57 / 1000 + jet * 17 / 1000)
       (level := .state) (statute := s!"75 Pa.C.S. §§ 9002, 9004(b), 9502(a)(1)-(5); {g.year}")]

-- snippet 1c43352d
-- USC-NM-1c43352d | NMSA 1978 § 7-2A-5
def r_1c43352d (g : CanonGlobal) : List Charge :=
  match input g "nmCorporateIncomeTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"New Mexico corporate income tax" (pos (intField o "corpTaxableIncome")) id
       (fun x => x * 590 / 10000)
       (level := .state) (statute := s!"NMSA 1978 § 7-2A-5; {g.year}")]

-- snippet 21df6a5d
-- USC-PA-21df6a5d | 72 P.S. § 9111(u)
def r_21df6a5d (g : CanonGlobal) : List Charge :=
  match input g "paActiveDutyInheritance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let persTaxable := if boolField o "activeDutyDeath" then 0 else max (intField o "personalPropertyEstate") 0
    let base := persTaxable + max (intField o "realPropertyEstate") 0
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania active-duty inheritance tax" (pos base) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(u); 72 P.S. § 9116; {g.year}")]

-- snippet 22a92cf2
-- USC-US-SD-22a92cf2 | 32 V.S.A. § 5402(a)(1)
def r_22a92cf2 (g : CanonGlobal) : List Charge :=
  match input g "vtNonhomesteadEduTax2026" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let claBp := if intField o "townClaBp" <= 0 then 10000 else intField o "townClaBp"
    [charge .propertyRecurrent s!"Vermont nonhomestead education property tax" (pos (intField o "assessmentValue")) id
       (fun x => x * 1643 * 7033 / (100000 * claBp))
       (level := .state) (statute := s!"32 V.S.A. § 5402(a)(1); {g.year}")]

-- snippet 2582172b
-- USC-SD-2582172b | S.D. Codified Laws § 10-45-8; 2023 S.D. Sess. Laws ch. 32, §§ 7, 19
def r_2582172b (g : CanonGlobal) : List Charge :=
  match input g "sdAdmissionsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota admissions sales tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-8; {g.year}")]

-- snippet 27587e40
-- USC-NM-27587e40 | NMSA 1978 § 7-9-4.3
def r_27587e40 (g : CanonGlobal) : List Charge :=
  match input g "nmGovernmentalGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "schoolDistrict" || boolField o "nonHospitalDoh" then [] else
    [charge .salesTax s!"New Mexico governmental gross receipts tax" (pos (intField o "governmentalGrossReceipts")) id
       (fun x => x * 5 / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-4.3; {g.year}")]

-- snippet 27c50e15
-- USC-NE-27c50e15 | Neb. Rev. Stat. § 77-2703 (Use Tax)
def r_27c50e15 (g : CanonGlobal) : List Charge :=
  match input g "neIndividualUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nebraska individual use tax" (pos (intField o "outOfStatePurchases")) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2703; {g.year}")]

-- snippet 2f5a231b
-- USC-SD-2f5a231b | S.D. Codified Laws § 10-46-2.1; 2023 S.D. Sess. Laws ch. 32, §§ 9, 19
def r_2f5a231b (g : CanonGlobal) : List Charge :=
  match input g "sdServicesUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota services use tax" (pos (intField o "price")) id
       (fun x => if boolField o "exemptFinancialOrEmployee" then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-46-2.1; {g.year}")]

-- snippet 2f9be387
-- USC-ND-2f9be387 | N.D.C.C. §§ 57-39.2-02.2, 57-39.2-14
def r_2f9be387 (g : CanonGlobal) : List Charge :=
  match input g "ndRemoteSellerCollectionStart" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "remoteSeller" then [] else
    let dutyActive := boolField o "priorYearExceeded" ||
      (intField o "ndTaxableSales" > 100000 && intField o "daysSinceThreshold" >= 60)
    if !dutyActive then [] else
    [charge .salesTax s!"North Dakota remote seller sales tax (60-day or next-year rule)"
       (pos (intField o "ndTaxableSales")) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-39.2-02.1, 57-39.2-02.2, 57-39.2-14; {g.year}")]

-- snippet 300a5812
-- USC-NM-300a5812 | NMSA 1978 § 7-2A-8.3(A)
def r_300a5812 (g : CanonGlobal) : List Charge :=
  match input g "nmCombinedUnitaryCit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base :=
      if boolField o "watersEdgeElection" || boolField o "consolidatedElection" then
        intField o "electedGroupTaxableIncome"
      else
        intField o "worldwideTaxableIncome"
    [charge .cit s!"New Mexico unitary combined corporate income tax" (pos base) id
       (fun x => x * 590 / 10000)
       (level := .state) (statute := s!"NMSA 1978 § 7-2A-8.3(A); § 7-2A-5; {g.year}")]

-- snippet 318754c5
-- USC-US-SD-318754c5 | 32 V.S.A. § 6068(b)
def r_318754c5 (g : CanonGlobal) : List Charge :=
  match input g "vtPropertyTaxCreditLate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !boolField o "filedLate" then [] else
    [charge .other s!"Vermont property tax credit late fee" (pos (intField o "claims")) id (fun x => x * 150)
       (level := .state) (statute := s!"32 V.S.A. § 6068(b); {g.year}")]

-- snippet 32f359bb
-- USC-ID-32f359bb | Idaho Code §§ 63-3619, 63-3621
def r_32f359bb (g : CanonGlobal) : List Charge :=
  match input g "idSalesUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Idaho statewide sales and use tax" (pos (intField o "taxablePurchases")) id
       (fun x => bpOf x 600)
       (level := .state) (statute := s!"Idaho Code §§ 63-3619, 63-3621; {g.year}")]

-- snippet 35021b28
-- USC-NE-35021b28 | DOR State Lodging Tax
def r_35021b28 (g : CanonGlobal) : List Charge :=
  match input g "neStateLodging" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nebraska state lodging tax" (pos (intField o "lodgingAmount")) id (fun x => x * 100 / 10000)
       (level := .state) (statute := s!"DOR State Lodging Tax; {g.year}")]

-- snippet 3ab5b836
-- USC-SD-3ab5b836 | S.D. Codified Laws § 10-45-71; 2023 S.D. Sess. Laws ch. 32, §§ 8, 19
def r_3ab5b836 (g : CanonGlobal) : List Charge :=
  match input g "sdPassengerTransportSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota passenger transportation sales tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-71; {g.year}")]

-- snippet 3e2e3a60
-- USC-ME-3e2e3a60 | 36 M.R.S. § 1811(1)(D)(1)
def r_3e2e3a60 (g : CanonGlobal) : List Charge :=
  match input g "mePreparedFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maine prepared food sales tax" (pos (intField o "preparedFoodSales")) id (fun x => x * 800 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D)(1); {g.year}")]

-- snippet 3e4fc012
-- USC-ME-3e4fc012 | 36 M.R.S. § 4641-A(1)(A)-(B)
def r_3e4fc012 (g : CanonGlobal) : List Charge :=
  match input g "meRealEstateTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Maine real estate transfer tax" (pos (intField o "realEstateTransferValue")) id
       (fun x =>
         let u := (x + 499) / 500
         let ex := (max (x - 1000000) 0 + 499) / 500
         (u * 220 + ex * 380) / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4641-A(1)(A)-(B); {g.year}")]

-- snippet 410347b8
-- USC-PA-410347b8 | 72 P.S. § 8202-A(a.1)
def r_410347b8 (g : CanonGlobal) : List Charge :=
  match input g "paVapeExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Pennsylvania electronic cigarettes and vaping products tax" (pos (intField o "wholesalePrice")) id
       (fun x => x * 40 / 100)
       (level := .state) (statute := s!"72 P.S. § 8202-A(a.1); {g.year}")]

-- snippet 4206e84f
-- USC-US-ST-4206e84f | N.Y. Tax Law §§ 1101(e), 1105, 1131(1)
def r_4206e84f (g : CanonGlobal) : List Charge :=
  match input g "nyMarketplaceProviderSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let combined := max (intField o "facilitatedSales") 0 + max (intField o "directSales") 0
    if combined <= 500000 || intField o "transactions" <= 100 then [] else
    [charge .salesTax s!"New York marketplace provider state sales tax" (pos (intField o "facilitatedSales")) id
       (fun x => bpOf x 400)
       (level := .state) (statute := s!"N.Y. Tax Law §§ 1101(e), 1105, 1131(1); {g.year}")]

-- snippet 4710cd12
-- USC-PA-4710cd12 | 75 Pa.C.S. §§ 1904(c)(3), 1914, 1915
def r_4710cd12 (g : CanonGlobal) : List Charge :=
  match input g "paMotorcycleRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let preJul25 := g.year == 2025 && boolField o "beforeJuly2025"
    let mcFee := if preJul25 then 24 else 25
    let mdcFee := if preJul25 then 10 else 11
    let mcs := max (intField o "motorcycles") 0
    let mdcs := max (intField o "motorDrivenCycles") 0
    [charge .other s!"Pennsylvania motorcycle registration fee" (pos (mcs + mdcs)) id
       (fun _ => mcs * mcFee + mdcs * mdcFee)
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1914, 1915; {g.year}")]

-- snippet 47fcfa1c
-- USC-US-ST-47fcfa1c | Tex. Tax Code §§ 151.051, 151.107(d); 34 TAC § 3.286(b)(2)
def r_47fcfa1c (g : CanonGlobal) : List Charge :=
  match input g "txRemoteSellerSafeHarbor" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "txRemoteRevenue12Mo" < 500000 then [] else
    [charge .salesTax s!"Texas remote seller state use tax" (pos (intField o "sales")) id
       (fun x => bpOf x 625)
       (level := .state) (statute := s!"Tex. Tax Code § 151.107(d); 34 TAC § 3.286(b)(2); {g.year}")]

-- snippet 4977f941
-- USC-NE-4977f941 | DOR Local Sales Tax (2026 Q2-Q3)
def r_4977f941 (g : CanonGlobal) : List Charge :=
  match input g "neLocalSalesRateChange" with
  | none => []
  | some o =>
    let m := intField o "month"
    let isEdgar := boolField o "isEdgar"
    let isElmWilber := boolField o "isElmCreekOrWilber"
    if !yearOk g || (!isEdgar && !isElmWilber) || (g.year == 2026 && (m < 1 || m > 12)) then [] else
    let rate :=
      if g.year == 2025 then 100
      else if isEdgar then (if m >= 7 then 150 else 100)
      else (if m >= 4 then 150 else 100)
    [charge .salesTax s!"Nebraska municipal local sales tax" (pos (intField o "taxableSales")) id (fun x => x * rate / 10000)
       (level := .local) (statute := s!"DOR Local Sales Tax (2026 Q2-Q3); {g.year}")]

-- snippet 4a6a671f
-- USC-WV-4a6a671f | W. Va. Code § 11-15
def r_4a6a671f (g : CanonGlobal) : List Charge :=
  match input g "wvFactoryBuiltHome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isPrincipal := boolField o "principalResidence"
    [charge .salesTax s!"West Virginia factory-built home sales tax" (pos (intField o "factoryBuiltHomePrice")) id
       (fun x => (if isPrincipal then x / 2 else x) * 600 / 10000)
       (level := .state) (statute := s!"W. Va. Code § 11-15; {g.year}")]

-- snippet 4b2b7ab7
-- USC-ME-4b2b7ab7 | 36 M.R.S. § 1811(1)(D)(5)
def r_4b2b7ab7 (g : CanonGlobal) : List Charge :=
  match input g "meCannabisSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year <= 2025 then 1000 else 1400
    [charge .salesTax s!"Maine adult-use cannabis sales tax" (pos (intField o "cannabisSales")) id (fun x => x * rate / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D)(5); {g.year}")]

-- snippet 4b38da74
-- USC-PA-4b38da74 | 72 P.S. § 9111(c), (d), (m)
def r_4b38da74 (g : CanonGlobal) : List Charge :=
  match input g "paInheritanceExemptions" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania inheritance tax" (pos (intField o "taxableBequest")) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(c), (d), (m); 72 P.S. § 9116; {g.year}")]

-- snippet 524f24c9
-- USC-MA-524f24c9 | M.G.L. c. 64H, § 34; 830 CMR 64H.1.7
def r_524f24c9 (g : CanonGlobal) : List Charge :=
  match input g "maRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Massachusetts remote seller sales tax"
       (pos (if intField o "annualMaSales" > 100000 then intField o "annualMaSales" else 0)) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64H, § 34; 830 CMR 64H.1.7; {g.year}")]

-- snippet 526bf25c
-- USC-WV-526bf25c | W. Va. Code §§ 11-15A-2, 11-15A-6b(e)
def r_526bf25c (g : CanonGlobal) : List Charge :=
  match input g "wvRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let maxSales := max (intField o "wvSales") (intField o "priorYearWvSales")
    let maxTx := max (intField o "wvTransactions") (intField o "priorYearWvTransactions")
    if maxSales < 100000 && maxTx < 200 then [] else
    [charge .salesTax s!"West Virginia remote seller use tax" (pos (intField o "wvSales")) id
       (fun x => bpOf x 600)
       (level := .state) (statute := s!"W. Va. Code §§ 11-15A-2, 11-15A-6b(e); {g.year}")]

-- snippet 526fc495
-- USC-ID-526fc495 | Idaho Code §§ 63-3025, 63-3025A; IDAPA 35.01.01.300.02-.03
def r_526fc495 (g : CanonGlobal) : List Charge :=
  match input g "idCorporateMinimumTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Idaho corporate minimum tax" (pos (intField o "corporations")) id
       (fun x => if boolField o "nonproductiveMining" && intField o "otherIncome" <= 0 then 0 else x * 20)
       (level := .state) (statute := s!"Idaho Code §§ 63-3025, 63-3025A; {g.year}")]

-- snippet 563e22b7
-- USC-US-SD-563e22b7 | 32 V.S.A. § 5402(a)
def r_563e22b7 (g : CanonGlobal) : List Charge :=
  match input g "vtNonhomesteadEduTax2025" with
  | none => []
  | some o =>
    if g.year != 2025 then [] else
    [charge .propertyRecurrent s!"Vermont nonhomestead education property tax" (pos (intField o "assessmentValue")) id
       (fun x => x * 1703 / 100000)
       (level := .state) (statute := s!"32 V.S.A. § 5402(a); {g.year}")]

-- snippet 57adca30
-- USC-ME-57adca30 | 36 M.R.S. § 4103(2)
def r_57adca30 (g : CanonGlobal) : List Charge :=
  match input g "meEstateOtherStateCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let excl := if g.year == 2025 then 7000000 else 7160000
    let taxable := max (intField o "meTaxableEstate") 0
    let gross := max (intField o "adjustedFederalGrossEstate") 0
    let outProp := min (max (intField o "outOfStateRealAndTangibleProperty") 0) gross
    let otherTax := max (intField o "otherStateDeathTax") 0
    let excess := max (taxable - excl) 0
    let meTax := bpOf (min excess 3000000) 800
      + bpOf (min (max (excess - 3000000) 0) 3000000) 1000
      + bpOf (max (excess - 6000000) 0) 1200
    let creditCap := if gross > 0 then meTax * outProp / gross else 0
    let credit := min otherTax creditCap
    [charge .estate s!"Maine estate tax net of other-state death tax credit" (pos meTax) id
       (fun t => max (t - credit) 0)
       (level := .state) (statute := s!"36 M.R.S. § 4103(2); {g.year}")]

-- snippet 58db4aa1
-- USC-PA-58db4aa1 | 72 P.S. § 7902; 40 P.S. § 991.1621
def r_58db4aa1 (g : CanonGlobal) : List Charge :=
  match input g "paInsurancePremiumsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "surplusLines" then 300 else 200
    [charge .excise s!"Pennsylvania insurance gross premiums tax" (pos (intField o "premiums")) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 7902; 40 P.S. § 991.1621; {g.year}")]

-- snippet 5ab50153
-- USC-NM-5ab50153 | NMSA 1978 § 7-9-47; § 7-9-48
def r_5ab50153 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtResaleDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ded := if boolField o "hasNttc" then max (intField o "resaleReceipts") 0 else 0
    let taxable := max (intField o "grossReceipts" - ded) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of resale deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-47; § 7-9-48; § 7-9-4(A)(2); {g.year}")]

-- snippet 5d9c4038
-- USC-NM-5d9c4038 | NMSA 1978 § 7-9-3.3
def r_5d9c4038 (g : CanonGlobal) : List Charge :=
  match input g "nmRemoteSellerGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "priorYearNmReceipts" < 100000 then [] else
    [charge .salesTax s!"New Mexico economic nexus gross receipts tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-3.3; § 7-9-4(A)(2); {g.year}")]

-- snippet 5f4f1b6c
-- USC-PA-5f4f1b6c | 72 P.S. § 9404
def r_5f4f1b6c (g : CanonGlobal) : List Charge :=
  match input g "paConsumerFireworksTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Pennsylvania consumer fireworks excise tax" (pos (intField o "retailPrice")) id
       (fun x => x * 12 / 100)
       (level := .state) (statute := s!"72 P.S. § 9404; {g.year}")]

-- snippet 60836450
-- USC-PA-60836450 | 72 P.S. § 9111(s), (t)
def r_60836450 (g : CanonGlobal) : List Charge :=
  match input g "paFamilyFarmBusinessInheritance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let farmTaxable := if boolField o "qualifiedFamilyFarm" then 0 else max (intField o "familyFarmValue") 0
    let bizVal := max (intField o "familyBusinessValue") 0
    let bizTaxable := if boolField o "qualifiedFamilyBusiness" && intField o "fteEmployees" < 50 && bizVal < 5000000 then 0 else bizVal
    let base := farmTaxable + bizTaxable + max (intField o "otherTaxableEstate") 0
    let rateBp := if boolField o "otherHeir" then 1500 else if boolField o "sibling" then 1200 else 450
    [charge .estate s!"Pennsylvania family farm business inheritance tax" (pos base) id (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"72 P.S. § 9111(s), (t); 72 P.S. § 9116; {g.year}")]

-- snippet 64d396d2
-- USC-MT-64d396d2 | Mont. Code Ann. § 15-68-102(1)(a), (3)(a)
def r_64d396d2 (g : CanonGlobal) : List Charge :=
  match input g "mtLodgingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Montana lodging facility sales and use tax" (pos (intField o "lodgingCharges")) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-68-102(1)(a), (3)(a); {g.year}")]

-- snippet 679b27e2
-- USC-PA-679b27e2 | 35 P.S. § 10231.902(a)
def r_679b27e2 (g : CanonGlobal) : List Charge :=
  match input g "paMedicalMarijuanaGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Pennsylvania medical marijuana gross receipts tax" (pos (intField o "growerSales")) id
       (fun x => x * 5 / 100)
       (level := .state) (statute := s!"35 P.S. § 10231.902(a); {g.year}")]

-- snippet 6cab9972
-- USC-ME-6cab9972 | 36 M.R.S. § 5200(1-A), (4)
def r_6cab9972 (g : CanonGlobal) : List Charge :=
  match input g "meUnitaryCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "unitaryGroup" then [] else
    let grad := fun (y : Int) =>
      (min y 350000) * 350 / 10000 +
      (min (max (y - 350000) 0) 700000) * 793 / 10000 +
      (min (max (y - 1050000) 0) 2450000) * 833 / 10000 +
      (max (y - 3500000) 0) * 893 / 10000
    let prior := max (intField o "otherMembersIncome") 0
    [charge .cit s!"Maine unitary corporate income tax" (pos (intField o "corpNetIncome")) id
       (fun x => max (grad (prior + x) - grad prior) 0)
       (level := .state) (statute := s!"36 M.R.S. § 5200(1-A), (4); {g.year}")]

-- snippet 6cc20ff4
-- USC-SD-6cc20ff4 | S.D. Dep't of Revenue, Sales & Use Tax (dor.sd.gov/businesses/taxes/sales-use-tax/)
def r_6cc20ff4 (g : CanonGlobal) : List Charge :=
  match input g "sdTangibleUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota tangible property use tax" (pos (intField o "price")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Dep't of Revenue Sales & Use Tax; {g.year}")]

-- snippet 6d588463
-- USC-PA-6d588463 | 72 P.S. § 8102-C.5
def r_6d588463 (g : CanonGlobal) : List Charge :=
  match input g "paAcquiredRealEstateCompanyRtt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "ownershipTransferredPct" < 90 then [] else
    [charge .transactions s!"Pennsylvania acquired real estate company transfer tax"
       (pos (intField o "realEstateValue")) id (fun x => x * 100 / 10000)
       (level := .state) (statute := s!"72 P.S. § 8102-C.5; {g.year}")]

-- snippet 700e32e3
-- USC-NM-700e32e3 | NMSA 1978 § 7-2A-5.1
def r_700e32e3 (g : CanonGlobal) : List Charge :=
  match input g "nmCorporateFranchiseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"New Mexico corporate franchise tax" (pos (intField o "corporations")) id (fun n => n * 50)
       (level := .state) (statute := s!"NMSA 1978 § 7-2A-5.1; {g.year}")]

-- snippet 70cd88f6
-- USC-NM-70cd88f6 | NMSA 1978 § 7-9-18(A)
def r_70cd88f6 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtAgriculturalExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "agriculturalReceipts") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of agricultural exemption" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-18(A); § 7-9-4(A)(2); {g.year}")]

-- snippet 7140d962
-- USC-NM-7140d962 | NMSA 1978 § 7-9-22; § 7-9-23
def r_7140d962 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtVehicleExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "vehicleSalePrice") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of vehicle exemption" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-22; § 7-9-23; § 7-9-4(A)(2); {g.year}")]

-- snippet 72190919
-- USC-ME-72190919 | 36 M.R.S. § 1811(1)(D)(2)
def r_72190919 (g : CanonGlobal) : List Charge :=
  match input g "meOnPremisesLiquor" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maine on-premises liquor sales tax" (pos (intField o "onPremisesLiquorSales")) id (fun x => x * 800 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D)(2); {g.year}")]

-- snippet 7241fb81
-- USC-PA-7241fb81 | 72 P.S. § 7210
def r_7241fb81 (g : CanonGlobal) : List Charge :=
  match input g "paHotelOccupancy" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := intField o "stayDays"
    if days <= 0 || days >= 30 then [] else
    [charge .excise s!"Pennsylvania hotel occupancy tax" (pos (intField o "hotelCharges")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7210; {g.year}")]

-- snippet 7479f2bb
-- USC-ME-7479f2bb | 36 M.R.S. § 4103(1)
def r_7479f2bb (g : CanonGlobal) : List Charge :=
  match input g "meResidentEstateApportionment" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let excl := if g.year == 2025 then 7000000 else 7160000
    let taxable := max (intField o "meTaxableEstate") 0
    let gross := max (intField o "adjustedFederalGrossEstate") 0
    let num := min (max (intField o "meAndIntangibleProperty") 0) gross
    let excess := max (taxable - excl) 0
    let baseTax := bpOf (min excess 3000000) 800
      + bpOf (min (max (excess - 3000000) 0) 3000000) 1000
      + bpOf (max (excess - 6000000) 0) 1200
    [charge .estate s!"Maine resident estate tax (apportioned)" (pos baseTax) id
       (fun t => if gross > 0 then t * num / gross else 0)
       (level := .state) (statute := s!"36 M.R.S. § 4103(1); {g.year}")]

-- snippet 781805a2
-- USC-US-SD-781805a2 | 32 V.S.A. §§ 5401(17), 5402(a)(2), 5402(b)
def r_781805a2 (g : CanonGlobal) : List Charge :=
  match input g "vtHomesteadEduTax2026" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let distRate := pos (intField o "districtRatePer10k")
    let claBp := if intField o "townClaBp" <= 0 then 10000 else intField o "townClaBp"
    [charge .propertyRecurrent s!"Vermont homestead education property tax" (pos (intField o "assessmentValue")) id
       (fun x => x * distRate * 7033 / (1000000 * claBp))
       (level := .state) (statute := s!"32 V.S.A. §§ 5401(17), 5402(a)(2), 5402(b); {g.year}")]

-- snippet 7a327d2d
-- USC-MT-7a327d2d | Mont. Code Ann. § 15-68-102(1)(b), (3)(b)
def r_7a327d2d (g : CanonGlobal) : List Charge :=
  match input g "mtRentalVehicleTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Montana rental vehicle sales and use tax" (pos (intField o "rentalCharge")) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-68-102(1)(b), (3)(b); {g.year}")]

-- snippet 7b06b719
-- USC-NM-7b06b719 | NMSA 1978 § 7-9-73.2(A)
def r_7b06b719 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtPrescriptionDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "prescriptionDrugSales") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of prescription drug deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-73.2(A); § 7-9-4(A)(2); {g.year}")]

-- snippet 7b89d722
-- USC-ME-7b89d722 | 36 M.R.S. § 4102(4), (6), (7)(A)-(B)
def r_7b89d722 (g : CanonGlobal) : List Charge :=
  match input g "meEstateQtipElection" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let meExcl := if g.year == 2025 then 7000000 else 7160000
    let fedExcl := if g.year == 2025 then 13990000 else 15000000
    let maxQtip := max (fedExcl - meExcl) 0
    let fedTaxable := max (intField o "federalTaxableEstate") 0
    let qtipDed := if boolField o "maineQtipElection" then min (max (intField o "maineQtipProperty") 0) maxQtip else 0
    let survivorAdd := max (intField o "maineElectiveProperty") 0
    let meTaxable := max (fedTaxable + survivorAdd - qtipDed) 0
    let excess := max (meTaxable - meExcl) 0
    [charge .estate s!"Maine estate tax with Maine QTIP election" (pos excess) id
       (fun e => bpOf (min e 3000000) 800
         + bpOf (min (max (e - 3000000) 0) 3000000) 1000
         + bpOf (max (e - 6000000) 0) 1200)
       (level := .state) (statute := s!"36 M.R.S. § 4102(4), (6), (7)(A)-(B); {g.year}")]

-- snippet 7ce0b4da
-- USC-NM-7ce0b4da | NMSA 1978 § 7-9-95(A)-(C)
def r_7ce0b4da (g : CanonGlobal) : List Charge :=
  match input g "nmGrtBackToSchoolHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let clothing := max (intField o "clothingPrice") 0
    let pc := max (intField o "pcPrice") 0
    let periph := max (intField o "peripheralPrice") 0
    let other := max (intField o "otherTaxableSales") 0
    let taxable :=
      if boolField o "holidayJulyWeekend" then
        (if clothing < 100 then 0 else clothing) +
        (if pc <= 1000 then 0 else pc) +
        (if periph <= 500 then 0 else periph) + other
      else
        clothing + pc + periph + other
    [charge .salesTax s!"New Mexico gross receipts tax after July holiday deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-95(A)-(C); § 7-9-4(A)(2); {g.year}")]

-- snippet 7dcef756
-- USC-PA-7dcef756 | 72 P.S. § 7227
def r_7dcef756 (g : CanonGlobal) : List Charge :=
  match input g "paVendorSalesRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cap := if boolField o "quarterly" then 75 else 25
    let timely := boolField o "timelyFiled"
    [charge .salesTax s!"Pennsylvania vendor sales tax remittance" (pos (intField o "salesTaxCollected")) id
       (fun x => max (x - (if timely then min (x * 100 / 10000) cap else 0)) 0)
       (level := .state) (statute := s!"72 P.S. § 7227; {g.year}")]

-- snippet 7fb9d464
-- USC-ME-7fb9d464 | 36 M.R.S. § 1811(1)(D)(4)
def r_7fb9d464 (g : CanonGlobal) : List Charge :=
  match input g "meShortTermAutoRental" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maine short-term auto rental sales tax" (pos (intField o "shortTermAutoRental")) id (fun x => x * 1000 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D)(4); {g.year}")]

-- snippet 805a7548
-- USC-SD-805a7548 | S.D. Codified Laws § 10-45-6.2; 2023 S.D. Sess. Laws ch. 32, §§ 6, 19
def r_805a7548 (g : CanonGlobal) : List Charge :=
  match input g "sdMobileTelecomSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota mobile telecommunications sales tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-6.2; {g.year}")]

-- snippet 80c435b5
-- USC-PA-80c435b5 | 75 Pa.C.S. §§ 1904(c)(3), 1920(c)
def r_80c435b5 (g : CanonGlobal) : List Charge :=
  match input g "paRecreationalTrailerRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let preJul25 := g.year == 2025 && boolField o "beforeJuly2025"
    [charge .other s!"Pennsylvania recreational trailer registration fee" (pos (intField o "weightPounds")) id
       (fun w => if w <= 8000 then (if preJul25 then 14 else 15) else if w <= 13000 then (if preJul25 then 41 else 44) else (if preJul25 then 108 else 115))
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1920(c); {g.year}")]

-- snippet 82459fab
-- USC-NE-82459fab | DOR Motor Fuels Tax (H2 2026)
def r_82459fab (g : CanonGlobal) : List Charge :=
  match input g "neMotorFuelH2_2026" with
  | none => []
  | some o =>
    let m := intField o "month"
    if !(g.year == 2026 && m >= 7 && m <= 12) then [] else
    [charge .excise s!"Nebraska motor fuels tax" (pos (intField o "motorFuelGallons")) id (fun x => x * 318 / 1000)
       (level := .state) (statute := s!"DOR Motor Fuels Tax (H2 2026); {g.year}")]

-- snippet 8331c4f2
-- USC-US-ST-8331c4f2 | 20 NYCRR § 526.10(a)(6); N.Y. Tax Law §§ 1101(b)(8), 1105
def r_8331c4f2 (g : CanonGlobal) : List Charge :=
  match input g "nyOwnVehicleDeliverySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "deliveries" < 12 then [] else
    [charge .salesTax s!"New York own-vehicle vendor state sales tax" (pos (intField o "nyRemoteSales")) id
       (fun x => bpOf x 400)
       (level := .state) (statute := s!"20 NYCRR § 526.10(a)(6); N.Y. Tax Law §§ 1101(b)(8), 1105; {g.year}")]

-- snippet 8550257f
-- USC-ME-8550257f | 36 M.R.S. § 4641-A(2)(A)-(B)
def r_8550257f (g : CanonGlobal) : List Charge :=
  match input g "meControllingInterestTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Maine controlling-interest transfer tax" (pos (intField o "entityRealEstateTransferValue")) id
       (fun x =>
         let u := (x + 499) / 500
         let ex := (max (x - 1000000) 0 + 499) / 500
         (u * 220 + ex * 380) / 100)
       (level := .state) (statute := s!"36 M.R.S. § 4641-A(2)(A)-(B); {g.year}")]

-- snippet 8886ebfd
-- USC-NM-8886ebfd | NMSA 1978 § 7-9C-3(A)
def r_8886ebfd (g : CanonGlobal) : List Charge :=
  match input g "nmInterstateTelecomGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"New Mexico interstate telecommunications gross receipts tax"
       (pos (intField o "interstateTelecomReceipts")) id (fun x => x * 425 / 10000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9C-3(A); {g.year}")]

-- snippet 8992c940
-- USC-PA-8992c940 | 75 Pa.C.S. §§ 1904(c)(3), 1912
def r_8992c940 (g : CanonGlobal) : List Charge :=
  match input g "paPassengerCarRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee := if g.year == 2025 && boolField o "beforeJuly2025" then 45 else 48
    [charge .other s!"Pennsylvania passenger car registration fee" (pos (intField o "vehicles")) id (fun n => n * fee)
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1912; {g.year}")]

-- snippet 89bd4922
-- USC-ME-89bd4922 | 36 M.R.S. § 1811(1)(D)
def r_89bd4922 (g : CanonGlobal) : List Charge :=
  match input g "meRetailSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maine general sales tax" (pos (intField o "retailSales")) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D); {g.year}")]

-- snippet 8c8071b6
-- USC-SD-8c8071b6 | S.D. Codified Laws § 10-45-5; 2023 S.D. Sess. Laws ch. 32, §§ 2, 19
def r_8c8071b6 (g : CanonGlobal) : List Charge :=
  match input g "sdEnumeratedServicesSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota enumerated services sales tax" (pos (intField o "grossReceipts")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-5; {g.year}")]

-- snippet 8f875fce
-- USC-PA-8f875fce | 72 P.S. § 8101(a)-(b)
def r_8f875fce (g : CanonGlobal) : List Charge :=
  match input g "paUtilitiesGrt" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let telecom := max (intField o "telecomGrossReceipts") 0
    let electric := max (intField o "electricGrossReceipts") 0
    let tax := (telecom * 50 + electric * 59) / 1000
    [charge .excise s!"Pennsylvania utilities gross receipts tax" (pos (telecom + electric)) id (fun _ => tax)
       (level := .state) (statute := s!"72 P.S. § 8101(a)-(b); {g.year}")]

-- snippet 91c976de
-- USC-US-ST-91c976de | Tex. Tax Code §§ 151.303(c), 151.051
def r_91c976de (g : CanonGlobal) : List Charge :=
  match input g "txReciprocalUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := if boolField o "reciprocalState" then max (intField o "outOfStateSalesTaxPaid") 0 else 0
    [charge .salesTax s!"Texas state use tax net of reciprocal credit" (pos (intField o "purchasePrice")) id
       (fun x => max (bpOf x 625 - credit) 0)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.303(c), 151.051; {g.year}")]

-- snippet 953cc964
-- USC-US-ST-953cc964 | S.D. Codified Laws § 10-64-2
def r_953cc964 (g : CanonGlobal) : List Charge :=
  match input g "sdRemoteSellerSalesNexus" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "sdRemoteSales" <= 100000 && intField o "priorYearSdSales" <= 100000 then [] else
    [charge .salesTax s!"South Dakota remote seller state sales tax" (pos (intField o "sdRemoteSales")) id
       (fun x => bpOf x 420)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-64-2; {g.year}")]

-- snippet 9718c014
-- USC-GU-9718c014 | 48 U.S.C. § 1421i(a),(d)(1); 26 U.S.C. § 11(a)-(c)
def r_9718c014 (g : CanonGlobal) : List Charge :=
  match input g "guTerritorialCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "exemptSubchapterCorporation" then [] else
    [charge .cit s!"Guam territorial corporate income tax" (pos (intField o "corporateTaxableIncome")) id
       (fun x => x * 2100 / 10000)
       (level := .state) (statute := s!"48 U.S.C. § 1421i(a),(d)(1); 26 U.S.C. § 11(b): 21%; {g.year}")]

-- snippet 98830275
-- USC-PA-98830275 | 72 P.S. § 7204(29)
def r_98830275 (g : CanonGlobal) : List Charge :=
  match input g "paFoodSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "softDrinkPurchases") 0 + max (intField o "preparedMealPurchases") 0
    [charge .salesTax s!"Pennsylvania food and beverage sales tax" (pos taxable) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(29); {g.year}")]

-- snippet 992d5fd0
-- USC-SD-992d5fd0 | S.D. Codified Laws § 10-46-58; 2023 S.D. Sess. Laws ch. 32, §§ 11, 19
def r_992d5fd0 (g : CanonGlobal) : List Charge :=
  match input g "sdPassengerTransportUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota passenger transportation use tax" (pos (intField o "fare")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-46-58; {g.year}")]

-- snippet 99451c04
-- USC-PA-99451c04 | 72 P.S. § 8206
def r_99451c04 (g : CanonGlobal) : List Charge :=
  match input g "paCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Pennsylvania cigarette excise tax" (pos (intField o "packs")) id (fun x => x * 260 / 100)
       (level := .state) (statute := s!"72 P.S. § 8206; {g.year}")]

-- snippet 99a70655
-- USC-ME-99a70655 | 36 M.R.S. § 1811(1)(D)(3)
def r_99a70655 (g : CanonGlobal) : List Charge :=
  match input g "meLodgingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Maine lodging rental sales tax" (pos (intField o "lodgingRental")) id (fun x => x * 900 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 1811(1)(D)(3); {g.year}")]

-- snippet 99d60454
-- USC-PA-99d60454 | 75 Pa.C.S. §§ 1904(c)(3), 1920(a)
def r_99d60454 (g : CanonGlobal) : List Charge :=
  match input g "paTrailerRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let preJul25 := g.year == 2025 && boolField o "beforeJuly2025"
    [charge .other s!"Pennsylvania trailer registration fee" (pos (intField o "weightPounds")) id
       (fun w => if w <= 3000 then 7 else if w <= 10000 then (if preJul25 then 14 else 15) else (if preJul25 then 43 else 46))
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1920(a); {g.year}")]

-- snippet 9c0dbedb
-- USC-US-ST-9c0dbedb | N.Y. Tax Law §§ 1110, 1118(7)
def r_9c0dbedb (g : CanonGlobal) : List Charge :=
  match input g "nyReciprocalUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := if boolField o "reciprocalState" then max (intField o "outOfStateSalesTaxPaid") 0 else 0
    [charge .salesTax s!"New York state use tax net of reciprocal credit" (pos (intField o "purchasePrice")) id
       (fun x => max (bpOf x 400 - credit) 0)
       (level := .state) (statute := s!"N.Y. Tax Law §§ 1110, 1118(7); {g.year}")]

-- snippet 9cca6670
-- USC-ME-9cca6670 | 36 M.R.S. § 5200(1-A)
def r_9cca6670 (g : CanonGlobal) : List Charge :=
  match input g "meCorpIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Maine corporate income tax" (pos (intField o "corpNetIncome")) id
       (fun x =>
         (min x 350000) * 350 / 10000 +
         (min (max (x - 350000) 0) 700000) * 793 / 10000 +
         (min (max (x - 1050000) 0) 2450000) * 833 / 10000 +
         (max (x - 3500000) 0) * 893 / 10000)
       (level := .state) (statute := s!"36 M.R.S. § 5200(1-A); {g.year}")]

-- snippet a40f1d3e
-- USC-WV-a40f1d3e | W. Va. Code § 8-38-12
def r_a40f1d3e (g : CanonGlobal) : List Charge :=
  match input g "wvSpecialDistrictExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"West Virginia special district excise tax" (pos (intField o "taxableSales")) id (fun x => x * 600 / 10000)
       (level := .local) (statute := s!"W. Va. Code § 8-38-12; {g.year}")]

-- snippet a4da5772
-- USC-NM-a4da5772 | NMSA 1978 § 7-12-3(A),(C)
def r_a4da5772 (g : CanonGlobal) : List Charge :=
  match input g "nmCigaretteExcise" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let centsPerPack := if boolField o "fdaModifiedRiskOrder" then 100 else 200
    [charge .excise s!"New Mexico cigarette excise tax" (pos (intField o "packs")) id
       (fun n => n * centsPerPack / 100)
       (level := .state) (statute := s!"NMSA 1978 § 7-12-3(A),(C); {g.year}")]

-- snippet a6b16c1a
-- USC-PA-a6b16c1a | 72 P.S. § 7202(m)
def r_a6b16c1a (g : CanonGlobal) : List Charge :=
  match input g "paDigitalGoodsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania digital goods sales tax" (pos (intField o "digitalGoodsPurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(m); {g.year}")]

-- snippet a923cbc3
-- USC-WV-a923cbc3 | W. Va. Code §§ 11-15-3, 11-15-9s(a)
def r_a923cbc3 (g : CanonGlobal) : List Charge :=
  match input g "wvSalesTaxHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let clothing := max (intField o "clothingPrice") 0
    let supplies := max (intField o "schoolSuppliesPrice") 0
    let instr := max (intField o "instructionalPrice") 0
    let laptop := max (intField o "laptopPrice") 0
    let sports := max (intField o "sportsPrice") 0
    let other := max (intField o "otherTaxableSales") 0
    let taxable :=
      if boolField o "isSalesTaxHoliday" then
        (if clothing <= 125 then 0 else clothing) +
        (if supplies <= 50 then 0 else supplies) +
        (if instr <= 20 then 0 else instr) +
        (if laptop <= 500 then 0 else laptop) +
        (if sports <= 150 then 0 else sports) + other
      else
        clothing + supplies + instr + laptop + sports + other
    [charge .salesTax s!"West Virginia consumers sales tax (holiday rule)" (pos taxable) id
       (fun x => bpOf x 600)
       (level := .state) (statute := s!"W. Va. Code §§ 11-15-3, 11-15-9s(a); {g.year}")]

-- snippet ac51e8f3
-- USC-PA-ac51e8f3 | 72 P.S. § 9301(a)-(b)
def r_ac51e8f3 (g : CanonGlobal) : List Charge :=
  match input g "paPtaFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let tires := max (intField o "newTires") 0
    let days := max (intField o "rentalDays") 0
    let lease := max (intField o "leasePayments") 0
    let fee := tires + days * 2 + lease * 3 / 100
    [charge .excise s!"Pennsylvania public transportation assistance fee" (pos fee) id id
       (level := .state) (statute := s!"72 P.S. § 9301(a)-(b); {g.year}")]

-- snippet ad1ee4c4
-- USC-PA-ad1ee4c4 | 72 P.S. § 8202-A(a)
def r_ad1ee4c4 (g : CanonGlobal) : List Charge :=
  match input g "paOtherTobaccoTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pkgs := max (intField o "packages") 0
    [charge .excise s!"Pennsylvania other tobacco products tax" (pos (intField o "ounces")) id
       (fun x => max (x * 55) (pkgs * 66) / 100)
       (level := .state) (statute := s!"72 P.S. § 8202-A(a); {g.year}")]

-- snippet b090b69c
-- USC-NM-b090b69c | NMSA 1978 § 7-9-92(A)-(B)
def r_b090b69c (g : CanonGlobal) : List Charge :=
  match input g "nmGrtFoodDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "groceryFoodSales") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of food deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-92(A)-(B); § 7-9-4(A)(2); {g.year}")]

-- snippet bbd4a536
-- USC-MT-bbd4a536 | Mont. Code Ann. § 15-6-133 (2025 SB 542 § 13)
def r_bbd4a536 (g : CanonGlobal) : List Charge :=
  match input g "mtClass3AgLand" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Montana Class 3 agricultural land property tax" (pos (intField o "productiveCapacity")) id
       (fun x =>
         let r := if boolField o "nonqualifiedAg" then 1435 else 205
         x * r / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-6-133; {g.year}")]

-- snippet bc54fdaf
-- USC-MA-bc54fdaf | M.G.L. c. 64H, § 6A
def r_bc54fdaf (g : CanonGlobal) : List Charge :=
  match input g "maSalesTaxHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let p1 := max (intField o "retailPurchase") 0
    let p2 := max (intField o "secondItemPurchase") 0
    let hol := boolField o "salesTaxHoliday"
    let taxable := (if hol && p1 <= 2500 then 0 else p1) + (if hol && p2 <= 2500 then 0 else p2)
    [charge .salesTax s!"Massachusetts retail sales tax (holiday rule)"
       (pos taxable) id (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"M.G.L. c. 64H, § 6A; {g.year}")]

-- snippet bd01356f
-- USC-PA-bd01356f | 72 P.S. § 7202(b)
def r_bd01356f (g : CanonGlobal) : List Charge :=
  match input g "paUseTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania state use tax" (pos (intField o "untaxedUsePurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(b); {g.year}")]

-- snippet bda976a3
-- USC-KY-bda976a3 | Ky. Rev. Stat. §§ 139.200, 139.310
def r_bda976a3 (g : CanonGlobal) : List Charge :=
  match input g "kySalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kentucky sales and use tax" (pos (intField o "taxableSales")) id
       (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Ky. Rev. Stat. §§ 139.200, 139.310: 6%; {g.year}")]

-- snippet c28689d7
-- USC-US-ST-c28689d7 | Tex. Tax Code § 151.0595; 34 TAC § 3.286(b)(3)
def r_c28689d7 (g : CanonGlobal) : List Charge :=
  match input g "txSingleLocalRateElection" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if !boolField o "singleLocalRateElection" || intField o "txRemoteRevenue12Mo" < 500000 then [] else
    [charge .salesTax s!"Texas remote seller single uniform local use tax" (pos (intField o "sales")) id
       (fun x => bpOf x 175)
       (level := .local) (statute := s!"Tex. Tax Code § 151.0595; 34 TAC § 3.286(b)(3); {g.year}")]

-- snippet c2d6fdb9
-- USC-PA-c2d6fdb9 | 72 P.S. § 7204(17)
def r_c2d6fdb9 (g : CanonGlobal) : List Charge :=
  match input g "paMedicalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania medical exemption retail sales tax" (pos (intField o "nonExemptPurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(17); {g.year}")]

-- snippet c4309b58
-- USC-NE-c4309b58 | Neb. Rev. Stat. § 77-2703
def r_c4309b58 (g : CanonGlobal) : List Charge :=
  match input g "neSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nebraska state sales tax" (pos (intField o "taxableSales")) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2703; {g.year}")]

-- snippet c6a60080
-- USC-MT-c6a60080 | Mont. Code Ann. § 15-31-121(3)
def r_c6a60080 (g : CanonGlobal) : List Charge :=
  match input g "mtCorporateMinimum" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Montana corporate minimum tax" (pos (intField o "corporations")) id
       (fun x => x * 50)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-31-121(3); {g.year}")]

-- snippet c9b6a4f8
-- USC-ME-c9b6a4f8 | 36 M.R.S. § 4102(1), (7)(C)
def r_c9b6a4f8 (g : CanonGlobal) : List Charge :=
  match input g "meEstateOneYearGiftAddback" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let excl := if g.year == 2025 then 7000000 else 7160000
    let meTaxable := max (intField o "federalTaxableEstate") 0 + max (intField o "giftsWithin1Year") 0
    let excess := max (meTaxable - excl) 0
    [charge .estate s!"Maine estate tax with one-year gift add-back" (pos excess) id
       (fun e => bpOf (min e 3000000) 800
         + bpOf (min (max (e - 3000000) 0) 3000000) 1000
         + bpOf (max (e - 6000000) 0) 1200)
       (level := .state) (statute := s!"36 M.R.S. § 4102(1), (7)(C); {g.year}")]

-- snippet ca1dd799
-- USC-NM-ca1dd799 | NMSA 1978 § 7-9-54(A)
def r_ca1dd799 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtGovernmentDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "governmentSaleReceipts") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of government sale deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-54(A); § 7-9-4(A)(2); {g.year}")]

-- snippet ca3e729b
-- USC-PA-ca3e729b | 75 Pa.C.S. §§ 1904(c)(3), 1952(a)
def r_ca3e729b (g : CanonGlobal) : List Charge :=
  match input g "paVehicleTitleFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee := if g.year == 2025 && boolField o "beforeJuly2025" then 67 else 72
    [charge .other s!"Pennsylvania certificate of title fee" (pos (intField o "titles")) id (fun n => n * fee)
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1952(a); {g.year}")]

-- snippet ca8b4e99
-- USC-MT-ca8b4e99 | Mont. Code Ann. § 15-6-134(3)(a), (c)
def r_ca8b4e99 (g : CanonGlobal) : List Charge :=
  match input g "mtClass4NonQualResidential" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Montana Class 4 non-qualifying residential property tax" (pos (intField o "residentialValue")) id
       (fun x =>
         let r := if boolField o "agParcelResidence" then 135 else 190
         x * r / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-6-134(3)(a), (c); {g.year}")]

-- snippet ce1fc927
-- USC-PA-ce1fc927 | 53 P.S. § 12720.503(a)-(b)
def r_ce1fc927 (g : CanonGlobal) : List Charge :=
  match input g "paPhiladelphiaSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania Philadelphia local sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 200 / 10000)
       (level := .local) (statute := s!"53 P.S. § 12720.503(a)-(b); {g.year}")]

-- snippet ceadc06f
-- USC-NM-ceadc06f | NMSA 1978 § 7-4-10(A)-(C)
def r_ceadc06f (g : CanonGlobal) : List Charge :=
  match input g "nmApportionedCit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let propPct := max (intField o "nmPropertyPct") 0
    let payPct := max (intField o "nmPayrollPct") 0
    let salesPct := max (intField o "nmSalesPct") 0
    let ssf := boolField o "singleSalesFactorElection"
    [charge .cit s!"New Mexico apportioned corporate income tax" (pos (intField o "corpTaxableIncome")) id
       (fun x =>
         if ssf then
           x * salesPct * 590 / 1000000
         else
           x * (propPct + payPct + salesPct) * 590 / 3000000)
       (level := .state) (statute := s!"NMSA 1978 § 7-4-10(A)-(C); § 7-2A-5; {g.year}")]

-- snippet cf795790
-- USC-MA-cf795790 | M.G.L. c. 59; City of Boston
def r_cf795790 (g : CanonGlobal) : List Charge :=
  match input g "maBostonProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "commercial" then 2696 else 1240
    [charge .propertyRecurrent s!"Massachusetts Boston property tax" (pos (intField o "assessedValue")) id (fun x => x * ratePer100k / 100000)
       (level := .local) (statute := s!"M.G.L. c. 59; City of Boston FY2026; {g.year}")]

-- snippet cfde938a
-- USC-NM-cfde938a | NMSA 1978 § 7-9-120(A)
def r_cfde938a (g : CanonGlobal) : List Charge :=
  match input g "nmGrtFeminineHygieneDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "feminineHygieneSales") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of feminine hygiene deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-120(A); § 7-9-4(A)(2); {g.year}")]

-- snippet cfe9b199
-- USC-ID-cfe9b199 | Idaho Code § 63-3702; IDAPA 35.01.01.310.01.c
def r_cfe9b199 (g : CanonGlobal) : List Charge :=
  match input g "idMtcGrossSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Idaho MTC gross sales election tax" (pos (intField o "grossSales")) id
       (fun x => if x > 100000 then 0 else x * 100 / 10000)
       (level := .state) (statute := s!"Idaho Code § 63-3702; {g.year}")]

-- snippet d015bfdb
-- USC-US-ST-d015bfdb | 47 U.S.C. § 151 note (Internet Tax Freedom Act § 1101(a))
def r_d015bfdb (g : CanonGlobal) : List Charge :=
  match input g "usItfaInternetAccess" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Federal ITFA barred internet access tax" (pos (intField o "internetAccessFee")) id (fun _ => 0)
       (level := .state) (statute := s!"47 U.S.C. § 151 note (ITFA § 1101(a)); {g.year}")]

-- snippet d181e4ec
-- USC-NM-d181e4ec | NMSA 1978 § 7-9-53(A)-(B)
def r_d181e4ec (g : CanonGlobal) : List Charge :=
  match input g "nmGrtRealPropertyDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ded := if boolField o "isConstruction" then 0 else max (intField o "realPropertyRent") 0
    let taxable := max (intField o "grossReceipts" - ded) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of real property deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-53(A)-(B); § 7-9-4(A)(2); {g.year}")]

-- snippet d316202c
-- USC-PA-d316202c | 72 P.S. § 7204(5)
def r_d316202c (g : CanonGlobal) : List Charge :=
  match input g "paUtilitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania commercial utility sales tax" (pos (intField o "commercialUtilityBills")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(5); {g.year}")]

-- snippet d6a43dc8
-- USC-NM-d6a43dc8 | NMSA 1978 § 7-9-7(A),(C),(D),(G)
def r_d6a43dc8 (g : CanonGlobal) : List Charge :=
  match input g "nmCompensatingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "revenueDropTrigger" then 5125 else 4875
    [charge .salesTax s!"New Mexico compensating use tax" (pos (intField o "compensatingUseAmount")) id
       (fun x => x * ratePer100k / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-7(A),(C),(D),(G); {g.year}")]

-- snippet d6eebba8
-- USC-PA-d6eebba8 | 72 P.S. §§ 7701, 7801, 8502
def r_d6eebba8 (g : CanonGlobal) : List Charge :=
  match input g "paFinancialInstitutionsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let bankShares := max (intField o "bankTaxableShares") 0
    let titleShares := max (intField o "titleInsuranceShares") 0
    let thriftIncome := max (intField o "mutualThriftNetIncome") 0
    let tax := (bankShares * 95 + titleShares * 125 + thriftIncome * 1150) / 10000
    [charge .excise s!"Pennsylvania financial institutions shares and thrift tax"
       (pos (bankShares + titleShares + thriftIncome)) id (fun _ => tax)
       (level := .state) (statute := s!"72 P.S. §§ 7701, 7801, 8502; {g.year}")]

-- snippet dd065eff
-- USC-PA-dd065eff | 72 P.S. § 7202(a)
def r_dd065eff (g : CanonGlobal) : List Charge :=
  match input g "paSalesTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania state sales tax" (pos (intField o "taxablePurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7202(a); {g.year}")]

-- snippet e0b60486
-- USC-PA-e0b60486 | 72 P.S. § 7204(26)
def r_e0b60486 (g : CanonGlobal) : List Charge :=
  match input g "paClothingSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Pennsylvania non-exempt apparel sales tax" (pos (intField o "nonExemptApparel")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7204(26); {g.year}")]

-- snippet e40959b8
-- USC-PA-e40959b8 | 75 Pa.C.S. § 1935
def r_e40959b8 (g : CanonGlobal) : List Charge :=
  match input g "paCountyLocalUseVehicleFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if boolField o "exempt" then [] else
    [charge .other s!"Pennsylvania county vehicle local use fee" (pos (intField o "vehicles")) id (fun n => n * 5)
       (level := .local) (statute := s!"75 Pa.C.S. § 1935; {g.year}")]

-- snippet e49e9dae
-- USC-SD-e49e9dae | S.D. Codified Laws § 10-45-6.1; 2023 S.D. Sess. Laws ch. 32, §§ 5, 19
def r_e49e9dae (g : CanonGlobal) : List Charge :=
  match input g "sdTelecomSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota telecommunications sales tax" (pos (intField o "grossReceipts")) id
       (fun x => if boolField o "exemptService" then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-45-6.1; {g.year}")]

-- snippet e55bfb40
-- USC-MA-e55bfb40 | M.G.L. c. 59, § 21C
def r_e55bfb40 (g : CanonGlobal) : List Charge :=
  match input g "maProp25LevyCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let prior := max (intField o "priorLevy") 0
    let growthCap := prior + prior * 250 / 10000
    [charge .propertyRecurrent s!"Massachusetts Proposition 2.5 maximum property levy"
       (pos (intField o "propertyValue")) id
       (fun x => if prior > 0 then min (x * 250 / 10000) growthCap else x * 250 / 10000)
       (level := .local) (statute := s!"M.G.L. c. 59, § 21C; {g.year}")]

-- snippet e7eca23b
-- USC-MT-e7eca23b | Mont. Code Ann. § 15-6-134 (2025 SB 542 § 14)
def r_e7eca23b (g : CanonGlobal) : List Charge :=
  match input g "mtClass4Commercial" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Montana Class 4 commercial property tax" (pos (intField o "commercialValue")) id
       (fun x =>
         let raw := min x 400000 * 140 / 10000 + max (x - 400000) 0 * 189 / 10000
         if boolField o "golfCourse" then raw / 2 else raw)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-6-134; {g.year}")]

-- snippet ea314a7b
-- USC-ND-ea314a7b | N.D.C.C. §§ 57-39.2-02.1, 57-39.2-02.2
def r_ea314a7b (g : CanonGlobal) : List Charge :=
  match input g "ndRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g || !boolField o "remoteSeller" then [] else
    let sales := intField o "ndTaxableSales"
    let prior := intField o "priorYearNdTaxableSales"
    if sales <= 100000 && prior <= 100000 then [] else
    [charge .salesTax s!"North Dakota remote seller sales tax" (pos sales) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-39.2-02.1, 57-39.2-02.2; {g.year}")]

-- snippet eb6cb73e
-- USC-PA-eb6cb73e | 75 Pa.C.S. § 9024(b)-(d)
def r_eb6cb73e (g : CanonGlobal) : List Charge :=
  match input g "paEvRoadUserCharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "weightPounds" > 14000 then [] else
    let bevFee := if g.year == 2025 then 200 else 250
    let phevFee := if g.year == 2025 then 50 else 63
    let fee := if boolField o "phev" then phevFee else bevFee
    [charge .other s!"Pennsylvania electric vehicle road user charge" (pos (intField o "vehicles")) id (fun n => n * fee)
       (level := .state) (statute := s!"75 Pa.C.S. § 9024(b)-(d); {g.year}")]

-- snippet ec6d37f9
-- USC-NE-ec6d37f9 | DOR County Lodging Tax
def r_ec6d37f9 (g : CanonGlobal) : List Charge :=
  match input g "neBlaineCountyLodging" with
  | none => []
  | some o =>
    let m := intField o "month"
    if !(g.year == 2025 || (g.year == 2026 && m >= 1 && m <= 6)) then [] else
    [charge .salesTax s!"Nebraska Blaine County lodging tax" (pos (intField o "lodgingAmount")) id (fun x => x * 200 / 10000)
       (level := .local) (statute := s!"DOR County Lodging Tax; {g.year}")]

-- snippet ecddf975
-- USC-PA-ecddf975 | 72 P.S. § 9003(a)
def r_ecddf975 (g : CanonGlobal) : List Charge :=
  match input g "paMaltBeverageTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gals := max (intField o "gallons") 0
    [charge .excise s!"Pennsylvania malt or brewed beverage excise tax" (pos (intField o "barrels")) id
       (fun x => (x * 248 + gals * 8) / 100)
       (level := .state) (statute := s!"72 P.S. § 9003(a); {g.year}")]

-- snippet eef29417
-- USC-WV-eef29417 | W. Va. Code §§ 11-15-3, 11-15A-2
def r_eef29417 (g : CanonGlobal) : List Charge :=
  match input g "wvSalesUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"West Virginia consumers sales and use tax" (pos (intField o "taxablePurchases")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"W. Va. Code §§ 11-15-3, 11-15A-2; {g.year}")]

-- snippet f45dd514
-- USC-NM-f45dd514 | NMSA 1978 § 7-9-93(A)-(B)
def r_f45dd514 (g : CanonGlobal) : List Charge :=
  match input g "nmGrtHealthPractitionerDeduction" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := max (intField o "grossReceipts" - max (intField o "healthCarePractitionerReceipts") 0) 0
    [charge .salesTax s!"New Mexico gross receipts tax net of health practitioner deduction" (pos taxable) id
       (fun x => x * 4875 / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-93(A)-(B); § 7-9-4(A)(2); {g.year}")]

-- snippet f56b0831
-- USC-US-SD-f56b0831 | Iowa Code § 257.3(1)
def r_f56b0831 (g : CanonGlobal) : List Charge :=
  match input g "iaSchoolFoundationLevy" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Iowa school district foundation levy" (pos (intField o "assessmentValue")) id (fun x => bpOf x 54)
       (level := .local) (statute := s!"Iowa Code § 257.3(1); {g.year}")]

-- snippet fd609209
-- USC-MT-fd609209 | Mont. Code Ann. § 15-31-121(1)-(2)
def r_fd609209 (g : CanonGlobal) : List Charge :=
  match input g "mtCorporateIncome" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Montana corporate income tax" (pos (intField o "netIncome")) id
       (fun x =>
         let r := if boolField o "watersEdge" then 700 else 675
         x * r / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-31-121(1)-(2); {g.year}")]

-- snippet feea9f1d
-- USC-PA-feea9f1d | 72 P.S. § 7213.1
def r_feea9f1d (g : CanonGlobal) : List Charge :=
  match input g "paRemoteSellerSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if intField o "remoteSellerPaSales" < 100000 then [] else
    [charge .salesTax s!"Pennsylvania remote seller sales tax" (pos (intField o "remoteSellerPaSales")) id (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"72 P.S. § 7213.1; {g.year}")]

-- snippet ff1bff2d
-- USC-NM-ff1bff2d | NMSA 1978 § 7-9-4(A)(2),(C)
def r_ff1bff2d (g : CanonGlobal) : List Charge :=
  match input g "nmGrossReceiptsTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if boolField o "revenueDropTrigger" then 5125 else 4875
    [charge .salesTax s!"New Mexico statewide gross receipts tax" (pos (intField o "grossReceipts")) id
       (fun x => x * ratePer100k / 100000)
       (level := .state) (statute := s!"NMSA 1978 § 7-9-4(A)(2),(C); {g.year}")]

-- snippet ff70e7a3
-- USC-SD-ff70e7a3 | S.D. Dep't of Revenue, Sales & Use Tax (dor.sd.gov/businesses/taxes/sales-use-tax/)
def r_ff70e7a3 (g : CanonGlobal) : List Charge :=
  match input g "sdDigitalProductsSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota digital products sales tax" (pos (intField o "price")) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Dep't of Revenue Sales & Use Tax; {g.year}")]

-- snippet b232b56c
-- USC-WV-b232b56c | W. Va. Code ch. 11, art. 3 (§ 11-3-1) & art. 8; W. Va. Const. Art. X, § 1
def r_b232b56c (g : CanonGlobal) : List Charge :=
  match input g "wvAdValoremProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cls := intField o "propertyClass"
    let defaultRateBp :=
      if cls == 1 then 50
      else if cls == 3 then 150
      else if cls == 4 then 200
      else 100
    let rateBp := if intField o "levyRateBp" > 0 then intField o "levyRateBp" else defaultRateBp
    let assessed := bpOf (pos (intField o "marketValue")) 6000
    [charge .propertyRecurrent s!"West Virginia ad valorem property tax" assessed id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"W. Va. Code §§ 11-3-1, 11-8-6; W. Va. Const. Art. X, § 1 (60% assessed value); {g.year}")]

-- snippet b8f4c9c0
-- USC-GU-b8f4c9c0 | 16 GCA §§ 7159, 7160(a),(d),(e), 7161(b)-(d),(f), 25101-25102
-- Official Compiler of Laws PDFs, archived copy:
--   https://www.guamcourts.org/CompilerofLaws/GCA/16gca/16gc007.PDF
--     (COL 8/23/2023, sha256 b1d5f2f0b55e45f78a5a2c939e04c5f9f42b3d92441ce9bee42d1dba5bfbeb23)
--   https://www.guamcourts.org/CompilerofLaws/GCA/16gca/16gc025.PDF
--     (COL 07/03/07, sha256 57c5c1fc20c30486a61838c7f21c3dc9d0372990909e1476a826bd2f43d50e82)
-- 16 GCA § 7160(a): "Under 1000 $20.00; 1,000 to 1,499 $22.00; ... 6,500 to 6,999 $44.00;
--   7,000 to 7,499 $56.00; 7,500 to 7,999 $58.00; 8,000 and Over $58.00 plus Three Dollars and
--   Fifty Cents ($3.50) for each five hundred (500) pounds or fraction thereof in excess of
--   seven thousand nine hundred ninety-nine (7,999) pounds" (model year <=1949: 50%, 1950-1953: 75%, >=1954: 100%).
-- 16 GCA § 7160(d): "For the initial registration ... an additional fee of Eighteen Dollars ($18.00)".
-- 16 GCA § 7160(e): annual license and registration fee waived for 100% USDVA disabled veteran.
-- 16 GCA § 7161(d): "Effective January 1, 2005, the fee ... shall be adjusted to a total of Thirty-Six Dollars ($36.00)".
-- 16 GCA § 7161(f): Street Light Fund Fee waived for 100% USDVA disabled veteran.
-- 16 GCA § 25101(a),(c)(5), § 25102: non-dealer transfer tax "$5.00 plus 2.5% of actual market value
--   on Guam ... in excess of $100.00"; purchase from bonafide auto dealer "$10.00".
-- In force for 2025 and 2026 (permanent statutory schedules).
-- Conditions: gross weight, modelYear, initialRegistration, disabledVeteran, transferMarketValue,
--   fromDealer (modelled via input key "guVehicleRegistration"); proration (§ 7167), temporary 140k-lb
--   permits (§ 7160(b)), husbandry/construction equipment (§ 7160(c)), and penalties (§ 7165) not modelled.
def guRegFeeDollars (weightLbs : Int) (modelYear : Int) : Int :=
  if weightLbs < 8000 then
    let baseCents : Int :=
      if weightLbs < 1000 then 2000
      else if weightLbs < 1500 then 2200
      else if weightLbs < 2000 then 2400
      else if weightLbs < 2500 then 2600
      else if weightLbs < 3000 then 2800
      else if weightLbs < 3500 then 3000
      else if weightLbs < 4000 then 3200
      else if weightLbs < 4500 then 3400
      else if weightLbs < 5000 then 3600
      else if weightLbs < 5500 then 3800
      else if weightLbs < 6000 then 4000
      else if weightLbs < 6500 then 4200
      else if weightLbs < 7000 then 4400
      else if weightLbs < 7500 then 5600
      else 5800
    let pct : Int :=
      if modelYear > 0 && modelYear <= 1949 then 50
      else if modelYear >= 1950 && modelYear <= 1953 then 75
      else 100
    divR .halfUp (baseCents * pct) 10000
  else
    let chunks := (weightLbs - 8000) / 500 + 1
    let cents := 5800 + chunks * 350
    divR .halfUp cents 100

def guTransferTaxDollars (marketValue : Int) (fromDealer : Bool) : Int :=
  if fromDealer then 10
  else 5 + divR .halfUp (pos (marketValue - 100) * 25) 1000

def r_b8f4c9c0 (g : CanonGlobal) : List Charge :=
  match input g "guVehicleRegistration" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let weight := intField o "vehicleWeightLbs"
    let modelYear := intField o "modelYear"
    let initReg := boolField o "initialRegistration"
    let disabledVet := boolField o "disabledVeteran"
    let regCharges : List Charge :=
      if weight <= 0 || disabledVet then []
      else
        let regFee := guRegFeeDollars weight modelYear + (if initReg then 18 else 0)
        [charge .other "Guam vehicle annual license and registration fee" weight id (fun _ => regFee)
           (level := .state)
           (statute := s!"16 GCA §§ 7159, 7160(a),(d); {g.year}"),
         charge .other "Guam vehicle Street Light Fund fee" 1 id (fun _ => 36)
           (level := .state)
           (statute := s!"16 GCA § 7161(b)-(d); {g.year}")]
    let mv := max (intField o "transferMarketValue") (intField o "marketValue")
    let fromDealer := boolField o "fromDealer"
    let isTransfer := mv > 0 || boolField o "isTransfer"
    let xferCharges : List Charge :=
      if !isTransfer then []
      else
        let tax := guTransferTaxDollars mv fromDealer
        let label := if fromDealer then "Guam vehicle dealer transfer fee" else "Guam vehicle transfer tax"
        let cite := if fromDealer then s!"16 GCA § 25101(c)(5); {g.year}" else s!"16 GCA §§ 25101(a), 25102; {g.year}"
        [charge .transactions label (pos mv) id (fun _ => tax)
           (level := .state) (statute := cite)]
    regCharges ++ xferCharges

#guard guRegFeeDollars 999 2026 == 20
#guard guRegFeeDollars 3500 2026 == 32
#guard guRegFeeDollars 3500 1948 == 16
#guard guRegFeeDollars 3500 1952 == 24
#guard guRegFeeDollars 6999 2026 == 44
#guard guRegFeeDollars 7000 2026 == 56
#guard guRegFeeDollars 7200 2026 == 56
#guard guRegFeeDollars 7999 2026 == 58
#guard guRegFeeDollars 8000 2026 == 62
#guard guRegFeeDollars 8600 2026 == 65
#guard guTransferTaxDollars 20100 false == 505
#guard guTransferTaxDollars 20100 true == 10


-- USC-PA-271f29c5 | 53 P.S. § 15971; Phila. Code § 19-1502
-- Source: https://www.phila.gov/documents/tax-rate-schedule/ (fetched 2026-12-04)
-- Quote: "July 1, 2023 through June 30, 2025: 3.75000% on gross wages [Resident], 3.44000% on gross wages [Non-resident]"
-- Conditions: Philadelphia wages earned Jan 1 - Jun 30, 2025 (year 2025; input key selects period); resident/nonresident input flag.
def r_271f29c5 (g : CanonGlobal) : List Charge :=
  match input g "paPhilaWageTaxJan2025" with
  | none => []
  | some o =>
    if g.year != 2025 then [] else
    let rateBp := if boolField o "nonresident" then 344 else 375
    [charge .pit "Philadelphia wage and earnings tax" (pos (intField o "wages")) id
       (fun x => divR .halfUp (x * rateBp) 10000)
       (level := .local) (statute := s!"53 P.S. § 15971; Phila. Code § 19-1502; {g.year}")]

-- USC-PA-842f46fb | 53 P.S. § 15971; Phila. Code § 19-1502
-- Source: https://www.phila.gov/documents/tax-rate-schedule/ (fetched 2026-12-04)
-- Quote: "July 1, 2025 through June 30, 2026: 3.74000% on gross wages [Resident], 3.43000% on gross wages [Non-resident]"
-- Conditions: Philadelphia wages earned Jul 1, 2025 - Jun 30, 2026 (years 2025-2026; input key selects period); resident/nonresident input flag.
def r_842f46fb (g : CanonGlobal) : List Charge :=
  match input g "paPhilaWageTaxJul2025" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if boolField o "nonresident" then 343 else 374
    [charge .pit "Philadelphia wage and earnings tax" (pos (intField o "wages")) id
       (fun x => divR .halfUp (x * rateBp) 10000)
       (level := .local) (statute := s!"53 P.S. § 15971; Phila. Code § 19-1502; {g.year}")]

-- USC-PA-7340f8b8 | 53 P.S. § 15971; Phila. Code § 19-1502
-- Source: https://www.phila.gov/documents/tax-rate-schedule/ (fetched 2026-12-04)
-- Quote: "July 1, 2026 through June 30, 2027: 3.73500% on gross wages [Resident], 3.42500% on gross wages [Non-resident]"
-- Conditions: Philadelphia wages earned Jul 1, 2026 - Jun 30, 2027 (year 2026; input key selects period); resident/nonresident input flag.
def r_7340f8b8 (g : CanonGlobal) : List Charge :=
  match input g "paPhilaWageTaxJul2026" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let ratePer100k := if boolField o "nonresident" then 3425 else 3735
    [charge .pit "Philadelphia wage and earnings tax" (pos (intField o "wages")) id
       (fun x => divR .halfUp (x * ratePer100k) 100000)
       (level := .local) (statute := s!"53 P.S. § 15971; Phila. Code § 19-1502; {g.year}")]

-- USC-PA-bef87184 | Phila. Code § 19-1508; 72 P.S. § 7304(d)
-- Sources:
--   https://www.phila.gov/media/20260128153824/Philadelphia-Income-Based-Wage-Tax-Refund-Petition-form-fillable.pdf (Ver 20260108, fetched 2026-12-04)
--   Quote: "If you are approved for Pennsylvania tax forgiveness (PA 40 Schedule SP), you may also be entitled to receive a refund of Philadelphia City Wage Tax withheld by your employer... This form is for Philadelphia residents only... 3. Resident income-based Wage Tax due (Multiply Line 2 x 0.015)"
--   https://www.pa.gov/agencies/revenue/resources/tax-types-and-information/personal-income-tax/tax-forgiveness.html (fetched 2026-12-04)
--   PA Schedule SP eligibility limit: $6,500 single / $13,000 married + $9,500 per dependent; 10% forgiveness up to limit + $2,250.
-- Conditions: Philadelphia resident (nonresident flag modeled), PA-40 Schedule SP eligibility (modeled from povertyIncome, married, dependents), no delinquent city taxes (not modeled).
def paPhilaLowIncomeRatePer100k (year : Int) (nonresident married : Bool) (dependents povertyIncome : Int) : Int :=
  let lim := (if married then 13000 else 6500) + 9500 * pos dependents
  let qualifiesSp := !nonresident && povertyIncome ≤ lim + 2250
  if qualifiesSp then 1500
  else if year == 2025 then (if nonresident then 3430 else 3740)
  else (if nonresident then 3425 else 3735)

def r_bef87184 (g : CanonGlobal) : List Charge :=
  match input g "paPhilaLowIncomeWageTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wages := pos (intField o "wages")
    let poverty := if has o "povertyIncome" then pos (intField o "povertyIncome") else wages
    let married := boolField o "married"
    let nDep := pos (intField o "dependents")
    let nonres := boolField o "nonresident"
    let rate := paPhilaLowIncomeRatePer100k g.year nonres married nDep poverty
    [charge .pit "Philadelphia income-based wage tax" wages id
       (fun x => divR .halfUp (x * rate) 100000)
       (level := .local) (statute := s!"Phila. Code § 19-1508; {g.year}")]

-- USC-PA-c255743a | Phila. Code §§ 19-1500, 19-1806, 19-2600
-- Source: https://www.phila.gov/documents/tax-rate-schedule/ (fetched 2026-12-04)
-- Quotes:
--   NPT: "2025: 3.74% of net profits [Resident], 3.43% of net profits [Non-resident]; 2026: 3.735% of net profits [Resident], 3.425% of net profits [Non-resident]" (1.5% reduced rate for PA Schedule SP).
--   BIRT: "2025: 1.410 mills on gross receipts and 5.71% on taxable net income; 2026: 1.395 mills on gross receipts and 5.65% on taxable net income".
--   SIT: "2025: 3.74% on unearned income; 2026: 3.735% on unearned income".
-- Conditions: 2025-2026 rates by year; NPT resident/nonresident and scheduleSp flags modeled; BIRT net income and gross receipts bases supplied as inputs; SIT resident unearned income supplied as input.
def r_c255743a (g : CanonGlobal) : List Charge :=
  match input g "paPhilaBusinessAndSchoolTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nonres := boolField o "nonresident"
    let sp := boolField o "scheduleSp"
    let nptBase := pos (intField o "netProfits")
    let grBase := pos (intField o "grossReceipts")
    let niBase := pos (intField o "birtNetIncome")
    let sitBase := pos (intField o "unearnedIncome")
    let nptRate : Int :=
      if sp && !nonres then 1500
      else if g.year == 2025 then (if nonres then 3430 else 3740)
      else (if nonres then 3425 else 3735)
    let grMills : Int := if g.year == 2025 then 1410 else 1395
    let niBp : Int := if g.year == 2025 then 571 else 565
    let sitRate : Int := if g.year == 2025 then 3740 else 3735
    (if nptBase > 0 then
      [charge .pit "Philadelphia net profits tax" nptBase id
         (fun x => divR .halfUp (x * nptRate) 100000)
         (level := .local) (statute := s!"Phila. Code § 19-1500; {g.year}")]
     else []) ++
    (if grBase > 0 then
      [charge .other "Philadelphia BIRT gross receipts tax" grBase id
         (fun x => divR .halfUp (x * grMills) 1000000)
         (level := .local) (statute := s!"Phila. Code § 19-2600; {g.year}")]
     else []) ++
    (if niBase > 0 then
      [charge .cit "Philadelphia BIRT net income tax" niBase id
         (fun x => divR .halfUp (x * niBp) 10000)
         (level := .local) (statute := s!"Phila. Code § 19-2600; {g.year}")]
     else []) ++
    (if sitBase > 0 then
      [charge .pit "Philadelphia school income tax" sitBase id
         (fun x => divR .halfUp (x * sitRate) 100000)
         (level := .local) (statute := s!"Phila. Code § 19-1806; {g.year}")]
     else [])

-- USC-PA-f77bd9ca | 75 Pa.C.S. §§ 1904(c)(3), 1913
-- Source: PennDOT MV-70S (4-26), https://www.pa.gov/content/dam/copapwp-pagov/en/penndot/documents/public/dvspubsforms/bmv/bmv-forms/mv-70s.pdf (fetched 2026-12-04)
-- Quote: "MOTOR HOME REGISTRATION FEES | Registered Gross Weight in Lbs. | One Year | Two Year: 8,000 or less: $88.00 / $176.00; 8,001 to 11,000: $123.00 / $246.00; 11,001 or more: $158.00 / $316.00"
-- Conditions: tax year 2026 schedule (pre-July 2025 statutory rates not in fetched official text); grossWeightLbs weight class modeled; optional twoYear flag modeled.
def paMotorHomeFee (grossWeightLbs : Int) (twoYear : Bool) : Int :=
  if grossWeightLbs ≤ 0 then 0
  else
    let oneYr := if grossWeightLbs ≤ 8000 then 88 else if grossWeightLbs ≤ 11000 then 123 else 158
    if twoYear then oneYr * 2 else oneYr

def r_f77bd9ca (g : CanonGlobal) : List Charge :=
  match input g "paMotorHomeRegistration" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let wt := pos (intField o "grossWeightLbs")
    if wt == 0 then [] else
    let fee := paMotorHomeFee wt (boolField o "twoYear")
    [charge .other "Pennsylvania motor home registration fee" wt id (fun _ => fee)
       (level := .state) (statute := s!"75 Pa.C.S. §§ 1904(c)(3), 1913; {g.year}")]

#guard paPhilaLowIncomeRatePer100k 2026 false false 1 15000 == 1500
#guard paPhilaLowIncomeRatePer100k 2026 false false 0 30000 == 3735
#guard paPhilaLowIncomeRatePer100k 2026 true false 1 15000 == 3425
#guard paMotorHomeFee 8000 false == 88
#guard paMotorHomeFee 8001 false == 123
#guard paMotorHomeFee 11000 false == 123
#guard paMotorHomeFee 11001 false == 158
#guard paMotorHomeFee 11001 true == 316

-- snippet de598303
-- USC-MA-de598303 | M.G.L. c. 40, § 56; c. 59, § 2A
-- Sources (fetched 2026-12-04):
--   City of Boston Assessing, "How We Tax Your Property" (updated 2026-01-01, sha256 a5504e567254...):
--     https://www.boston.gov/departments/assessing/how-we-tax-your-property
--     FY 2026 tax rates: Residential $12.40 per $1,000; Commercial/Industrial/Personal Property $26.96 per $1,000.
--   City of Worcester, "Real Estate Tax" (sha256 a55035351f45...):
--     https://www.worcesterma.gov/finance/taxes-assessments/real-estate-tax
--     FY 2026 tax rates: Residential $13.28 per $1,000; Commercial/Industrial/Personal Property $29.06 per $1,000.
-- Conditions: local-option split classification (M.G.L. c. 40, § 56) into residential, openSpace, commercial,
--   industrial, personalProperty (c. 59, § 2A). Year guarded to 2026 only.
def r_de598303 (g : CanonGlobal) : List Charge :=
  match input g "maMunicipalClassification" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let muni := strField o "municipality"
    let cls := strField o "propertyClass"
    let isCip := cls == "commercial" || cls == "industrial" || cls == "personalProperty"
    let isOpen := cls == "openSpace"
    let defRes := if muni == "Worcester" then 1328 else 1240
    let defCip := if muni == "Worcester" then 2906 else 2696
    let resRate := if intField o "residentialRatePer1000Bp" > 0 then intField o "residentialRatePer1000Bp" else defRes
    let cipRate := if intField o "cipRatePer1000Bp" > 0 then intField o "cipRatePer1000Bp" else defCip
    let openDisc := min 2500 (pos (intField o "openSpaceDiscountBp"))
    let effRate :=
      if isCip then cipRate
      else if isOpen then divR .halfUp (resRate * (10000 - openDisc)) 10000
      else resRate
    let av := pos (intField o "assessedValue")
    [charge .propertyRecurrent s!"Massachusetts municipal split-rate property tax" av id
       (fun x => divR .halfUp (x * effRate) 100000)
       (level := .local) (statute := s!"M.G.L. c. 40, § 56; c. 59, § 2A; {g.year}")]

-- snippet ed654716
-- USC-MA-ed654716 | M.G.L. c. 59, § 5C
-- Sources (fetched 2026-12-04):
--   City of Boston Assessing, "Residential Exemption" (updated 2026-07-01, sha256 64e18d354aed...):
--     https://www.boston.gov/departments/assessing/residential-exemption
--     "Last fiscal year [FY 2026], the residential exemption saved qualified Boston homeowners up to $4,353.74
--      on their tax bill." ($351,108 assessed value exemption at $12.40/$1,000);
--     "the taxable value of your property can't be below 10 percent of the assessed value".
-- Conditions: ownerOccupied (modeled), local adoption (Boston FY2026 default $351,108 / $12.40 per $1,000 or custom
--   avgResidentialValue * min(exemptionPctBp, 3500)/10000), 10% taxable value floor (modeled). Year guarded to 2026.
def r_ed654716 (g : CanonGlobal) : List Charge :=
  match input g "maResidentialExemption" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let av := pos (intField o "assessedValue")
    let ownerOcc := boolField o "ownerOccupied"
    let muni := strField o "municipality"
    let ratePer100k := if intField o "residentialRatePer1000Bp" > 0 then intField o "residentialRatePer1000Bp" else 1240
    let pctBp := min 3500 (pos (intField o "exemptionPctBp"))
    let avgVal := pos (intField o "avgResidentialValue")
    let exVal :=
      if avgVal > 0 && pctBp > 0 then divR .halfUp (avgVal * pctBp) 10000
      else if muni == "Boston" || muni == "" then 351108
      else 0
    let floorVal := divR .halfUp (av * 10) 100
    let taxable := if ownerOcc then max (pos (av - exVal)) floorVal else av
    [charge .propertyRecurrent s!"Massachusetts local residential-exemption property tax" taxable id
       (fun x => divR .halfUp (x * ratePer100k) 100000)
       (level := .local) (statute := s!"M.G.L. c. 59, § 5C; {g.year}")]

-- snippet d474abda
-- USC-MA-d474abda | M.G.L. c. 59, §§ 2, 18
-- Sources (fetched 2026-12-04):
--   City of Worcester, "Personal Property Tax" (sha256 3ec61eb8a01c...) & "Real Estate Tax" (sha256 a55035351f45...):
--     https://www.worcesterma.gov/finance/taxes-assessments/personal-property-tax
--     Tangible business personal property & unregistered vehicles taxed at municipal CIP rate ($29.06/$1,000 Worcester).
--   City of Boston Assessing, "Personal Property Tax" (updated 2026-03-25, sha256 06ce7801925b...):
--     https://www.boston.gov/departments/assessing/personal-property-tax
--     Taxed at CIP rate ($26.96/$1,000 Boston); manufacturing machinery and exempt excluded.
-- Conditions: non-exempt tangible business personal property + unregistered vehicles; statutory exemptions
--   (isManufacturingCorp, exemptToolsOrInventory) input flags. Year guarded to 2026.
def r_d474abda (g : CanonGlobal) : List Charge :=
  match input g "maPersonalProperty" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let exempt := boolField o "isManufacturingCorp" || boolField o "exemptToolsOrInventory"
    let taxable := if exempt then 0 else pos (intField o "assessedValue") + pos (intField o "unregisteredVehicleValue")
    let muni := strField o "municipality"
    let defRate := if muni == "Boston" then 2696 else 2906
    let ratePer100k := if intField o "cipRatePer1000Bp" > 0 then intField o "cipRatePer1000Bp" else defRate
    [charge .propertyRecurrent s!"Massachusetts business tangible personal property tax" taxable id
       (fun x => divR .halfUp (x * ratePer100k) 100000)
       (level := .local) (statute := s!"M.G.L. c. 59, §§ 2, 18; {g.year}")]

-- snippet eade8825
-- USC-MA-eade8825 | M.G.L. c. 59, § 5, cls. 17D, 18, 22, 37A, 41C
-- Sources (fetched 2026-12-04, City of Boston Assessing, FY2026/FY2027 = July 1, 2026-June 30, 2027):
--   Clause 41C (sha256 2794c3ad16d8...): https://www.boston.gov/departments/assessing/elderly-exemption-41c ($1,000 relief; also FY2026 in boston_cpa.txt)
--   Clause 37A (sha256 7d41f138d2e3...): https://www.boston.gov/departments/assessing/blind-exemption-37a ($500 relief)
--   Clause 17D (sha256 49621c8e674d...): https://www.boston.gov/departments/assessing/surviving-spouse-minor-child-deceased-parent-elderly-exemption-17d ($431 relief)
--   Clause 22  (sha256 9e889a989cbd...): https://www.boston.gov/departments/assessing/veterans-exemption-22 ($423 relief; 22D full)
--   Clause 18  (sha256 12710569c4d5...): https://www.boston.gov/departments/assessing/hardship-exemption-clause-18 (discretionary abatement)
-- Conditions: statutory domicile/age/income/asset qualification (input flags ownerOccupied, qualified); optional
--   residential exemption applied first with 10% taxable floor; clause tax relief deducted, floored at 0. Year guarded to 2026.
def r_eade8825 (g : CanonGlobal) : List Charge :=
  match input g "maPersonalExemption" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let av := pos (intField o "assessedValue")
    let ratePer100k := if intField o "residentialRatePer1000Bp" > 0 then intField o "residentialRatePer1000Bp" else 1240
    let taxableAv :=
      if boolField o "residentialExemptionApplied" then
        max (pos (av - 351108)) (divR .halfUp (av * 10) 100)
      else av
    let grossTax := divR .halfUp (taxableAv * ratePer100k) 100000
    let qual := if has o "qualified" then boolField o "qualified" else true
    let cls := strField o "clause"
    let baseRelief :=
      if !qual then 0
      else if cls == "41C" then 1000
      else if cls == "37A" then 500
      else if cls == "17D" then 431
      else if cls == "22" then 423
      else if cls == "22D" then grossTax
      else if cls == "18" then pos (intField o "hardshipApprovedAmount")
      else 0
    let netDue := pos (grossTax - baseRelief)
    [charge .propertyRecurrent s!"Massachusetts personal-exemption real estate tax" av id
       (fun _ => netDue)
       (level := .local) (statute := s!"M.G.L. c. 59, § 5, cls. 17D, 18, 22, 37A, 41C; {g.year}")]

-- snippet cb26485a
-- USC-MA-cb26485a | M.G.L. c. 44B, § 3
-- Sources (fetched 2026-12-04):
--   City of Boston Assessing, "Community Preservation Act" (updated 2026-04-01, sha256 1d32e588afbe...):
--     https://www.boston.gov/departments/assessing/community-preservation-act
--     "We calculate the CPA surcharge by first deducting $100,000 from the value of your property. Next, we recalculate
--      the tax and apply your residential exemption and any personal exemptions ... Your CPA surcharge is 1% of the
--      revised net tax." (FY 2026 worked example: $600k Comm -> ($600k-$100k)*$26.96/1000 = $13,480 -> 1% = $134.80).
--   City of Worcester, "Community Preservation Act" (sha256 0f9dc3578023...):
--     https://www.worcesterma.gov/finance/taxes-assessments/community-preservation-act
--     1.5% surcharge on real estate tax after $100,000 exemption; low-income / low-moderate-income senior exempt.
-- Conditions: local adoption up to 3% statutory cap (cpaRateBp capped at 300), $100,000 exemption (first100kExempt,
--   default true), lowIncomeExempt flag (-> 0), residential & personal exemption tax offsets. Year guarded to 2026.
def r_cb26485a (g : CanonGlobal) : List Charge :=
  match input g "maCpaSurcharge" with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let av := pos (intField o "assessedValue")
    let muni := strField o "municipality"
    let cls := strField o "propertyClass"
    let isCip := cls == "commercial" || cls == "industrial"
    let defCpaBp := if muni == "Worcester" then 150 else 100
    let cpaBp := min 300 (if intField o "cpaRateBp" > 0 then intField o "cpaRateBp" else defCpaBp)
    let defTaxRate :=
      if muni == "Worcester" then (if isCip then 2906 else 1328)
      else (if isCip then 2696 else 1240)
    let taxRate := if intField o "taxRatePer1000Bp" > 0 then intField o "taxRatePer1000Bp" else defTaxRate
    let exempt100k := if has o "first100kExempt" then boolField o "first100kExempt" else true
    let cpaAv := if exempt100k then pos (av - 100000) else av
    let resExTax := pos (intField o "residentialExemptionTax")
    let persExTax := pos (intField o "personalExemptionTax")
    let lowInc := boolField o "lowIncomeExempt"
    let baseTaxCents := pos (divR .halfUp (cpaAv * taxRate) 1000 - (resExTax + persExTax) * 100)
    let due := if lowInc then 0 else divR .halfUp (baseTaxCents * cpaBp) 1000000
    [charge .propertyRecurrent s!"Massachusetts Community Preservation Act surcharge" cpaAv id
       (fun _ => due)
       (level := .local) (statute := s!"M.G.L. c. 44B, § 3; {g.year}")]

def family : Family :=
  { name := "1200 usb4g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_023eb6ff g ++ r_02491227 g ++ r_086adced g ++ r_0bb7813d g ++ r_128cb4bb g ++ r_15d8fdcb g ++ r_16622a8c g ++ r_18357203 g ++ r_186032eb g ++ r_187f5093 g ++ r_19094ea2 g ++ r_1c43352d g ++ r_21df6a5d g ++ r_22a92cf2 g ++ r_2582172b g ++ r_27587e40 g ++ r_27c50e15 g ++ r_2f5a231b g ++ r_2f9be387 g ++ r_300a5812 g ++ r_318754c5 g ++ r_32f359bb g ++ r_35021b28 g ++ r_3ab5b836 g ++ r_3e2e3a60 g ++ r_3e4fc012 g ++ r_410347b8 g ++ r_4206e84f g ++ r_4710cd12 g ++ r_47fcfa1c g ++ r_4977f941 g ++ r_4a6a671f g ++ r_4b2b7ab7 g ++ r_4b38da74 g ++ r_524f24c9 g ++ r_526bf25c g ++ r_526fc495 g ++ r_563e22b7 g ++ r_57adca30 g ++ r_58db4aa1 g ++ r_5ab50153 g ++ r_5d9c4038 g ++ r_5f4f1b6c g ++ r_60836450 g ++ r_64d396d2 g ++ r_679b27e2 g ++ r_6cab9972 g ++ r_6cc20ff4 g ++ r_6d588463 g ++ r_700e32e3 g ++ r_70cd88f6 g ++ r_7140d962 g ++ r_72190919 g ++ r_7241fb81 g ++ r_7479f2bb g ++ r_781805a2 g ++ r_7a327d2d g ++ r_7b06b719 g ++ r_7b89d722 g ++ r_7ce0b4da g ++ r_7dcef756 g ++ r_7fb9d464 g ++ r_805a7548 g ++ r_80c435b5 g ++ r_82459fab g ++ r_8331c4f2 g ++ r_8550257f g ++ r_8886ebfd g ++ r_8992c940 g ++ r_89bd4922 g ++ r_8c8071b6 g ++ r_8f875fce g ++ r_91c976de g ++ r_953cc964 g ++ r_9718c014 g ++ r_98830275 g ++ r_992d5fd0 g ++ r_99451c04 g ++ r_99a70655 g ++ r_99d60454 g ++ r_9c0dbedb g ++ r_9cca6670 g ++ r_a40f1d3e g ++ r_a4da5772 g ++ r_a6b16c1a g ++ r_a923cbc3 g ++ r_ac51e8f3 g ++ r_ad1ee4c4 g ++ r_b090b69c g ++ r_bbd4a536 g ++ r_bc54fdaf g ++ r_bd01356f g ++ r_bda976a3 g ++ r_c28689d7 g ++ r_c2d6fdb9 g ++ r_c4309b58 g ++ r_c6a60080 g ++ r_c9b6a4f8 g ++ r_ca1dd799 g ++ r_ca3e729b g ++ r_ca8b4e99 g ++ r_ce1fc927 g ++ r_ceadc06f g ++ r_cf795790 g ++ r_cfde938a g ++ r_cfe9b199 g ++ r_d015bfdb g ++ r_d181e4ec g ++ r_d316202c g ++ r_d6a43dc8 g ++ r_d6eebba8 g ++ r_dd065eff g ++ r_e0b60486 g ++ r_e40959b8 g ++ r_e49e9dae g ++ r_e55bfb40 g ++ r_e7eca23b g ++ r_ea314a7b g ++ r_eb6cb73e g ++ r_ec6d37f9 g ++ r_ecddf975 g ++ r_eef29417 g ++ r_f45dd514 g ++ r_f56b0831 g ++ r_fd609209 g ++ r_feea9f1d g ++ r_ff1bff2d g ++ r_ff70e7a3 g ++ r_b232b56c g ++ r_b8f4c9c0 g ++ r_271f29c5 g ++ r_842f46fb g ++ r_7340f8b8 g ++ r_bef87184 g ++ r_c255743a g ++ r_f77bd9ca g  ++ r_de598303 g ++ r_ed654716 g ++ r_d474abda g ++ r_eade8825 g ++ r_cb26485a g }

def families : List Family := [family]

end UsGlobal.Usb4gTaxes

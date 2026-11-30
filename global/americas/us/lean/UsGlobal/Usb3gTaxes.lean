import UsGlobal.Pit

/-!
# TX, TN: rules added (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb3gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb3g/ -/

-- snippet 08981f73
-- USC-TN-08981f73 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(2)
def r_08981f73 (g : CanonGlobal) : List Charge :=
  match input g "tnCommercialProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee commercial property tax" (pos (intField o "value"))
       (fun v => v * 4000 / 10000) (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(2); {g.year}")]

-- snippet 2b1d065d
-- USC-TX-2b1d065d | Tex. Tax Code § 151.318
def r_2b1d065d (g : CanonGlobal) : List Charge :=
  match input g "txManufacturingEquip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas manufacturing equipment sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "directManufacturing" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.318; {g.year}")]

-- snippet 2c0680e1
-- USC-TN-2c0680e1 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-901(a)(1)
def r_2c0680e1 (g : CanonGlobal) : List Charge :=
  match input g "tnBusinessPersonalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee business tangible personal property tax" (pos (intField o "value"))
       (fun v => v * 3000 / 10000) (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-901(a)(1); {g.year}")]

-- snippet 2c288824
-- USC-TN-2c288824 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(3)
def r_2c288824 (g : CanonGlobal) : List Charge :=
  match input g "tnResidentialProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee residential property tax" (pos (intField o "value"))
       (fun v => v * 2500 / 10000) (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(3); {g.year}")]

-- snippet 31d2789e
-- USC-TX-31d2789e | Tex. Tax Code § 151.3595
def r_31d2789e (g : CanonGlobal) : List Charge :=
  match input g "txLargeDataCenter" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas large data center sales tax" (pos (intField o "price")) id
       (fun x => if intField o "investment" >= 500000000 && intField o "newJobs" >= 40 && intField o "sqFt" >= 250000 && boolField o "qualifyingWage" && intField o "yearsElapsed" <= 20 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3595; {g.year}")]

-- snippet 54d2b25b
-- USC-TN-54d2b25b | Tenn. Code Ann. § 67-4-1402(a)
def r_54d2b25b (g : CanonGlobal) : List Charge :=
  match input g "tnLocalLodgingTax" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee local lodging occupancy tax" (pos (intField o "lodgingCharges")) id
       (fun x => x * min (pos (intField o "rateBp")) 400 / 10000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-4-1402(a); {g.year}")]

-- snippet 563b8730
-- USC-TX-563b8730 | Tex. Tax Code § 151.351
def r_563b8730 (g : CanonGlobal) : List Charge :=
  match input g "txDataProcessingService" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas data processing sales tax" (pos (intField o "price"))
       (fun x => x * 8000 / 10000) (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.351; {g.year}")]

-- snippet 5a1f6a56
-- USC-TN-5a1f6a56 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(1)
def r_5a1f6a56 (g : CanonGlobal) : List Charge :=
  match input g "tnUtilityProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee public utility property tax" (pos (intField o "value"))
       (fun v => v * 5500 / 10000) (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(1); {g.year}")]

-- snippet 739ed285
-- USC-TN-739ed285 | Tenn. Code Ann. § 67-6-501
def r_739ed285 (g : CanonGlobal) : List Charge :=
  match input g "tnRemoteSeller" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee remote seller sales tax" (pos (intField o "sales")) id
       (fun x => if x > 100000 then x * 700 / 10000 else 0)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-6-501; {g.year}")]

-- snippet 7c217ad1
-- USC-TX-7c217ad1 | Tex. Tax Code § 151.0101
def r_7c217ad1 (g : CanonGlobal) : List Charge :=
  match input g "txTaxableService" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas enumerated service sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "enumeratedService" then x * 625 / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.0101; {g.year}")]

-- snippet 87054fc3
-- USC-TN-87054fc3 | Tenn. Code Ann. § 67-6-393
def r_87054fc3 (g : CanonGlobal) : List Charge :=
  match input g "tnBackToSchoolHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee back-to-school sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "holiday" && ((boolField o "isComputer" && x <= 1500) || (!boolField o "isComputer" && x <= 100)) then 0 else x * 700 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-6-393; {g.year}")]

-- snippet 8e03b941
-- USC-TX-8e03b941 | Tex. Tax Code § 151.326
def r_8e03b941 (g : CanonGlobal) : List Charge :=
  match input g "txBackToSchoolHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas back-to-school sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "holiday" && boolField o "qualifyingItem" && x < 100 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.326; {g.year}")]

-- snippet 8e6a51de
-- USC-TN-8e6a51de | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-901(a)(3)
def r_8e6a51de (g : CanonGlobal) : List Charge :=
  match input g "tnHouseholdPersonalty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee household tangible personal property tax" (pos (intField o "value"))
       (fun v => max (v - (if boolField o "married" then 15000 else 7500)) 0 * 500 / 10000)
       (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-901(a)(3); {g.year}")]

-- snippet 9ee483fa
-- USC-TN-9ee483fa | Tenn. Code Ann. § 67-4-409(a)(6)
def r_9ee483fa (g : CanonGlobal) : List Charge :=
  match input g "tnQuitclaimTransfer" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Tennessee quitclaim deed transfer tax" (pos (intField o "actualConsideration")) id
       (fun x => x * 37 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-4-409(a)(6); {g.year}")]

-- snippet a72b48bd
-- USC-TX-a72b48bd | Tex. Tax Code § 151.314
def r_a72b48bd (g : CanonGlobal) : List Charge :=
  match input g "txGrocerySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas groceries sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "unpreparedFood" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.314; {g.year}")]

-- snippet ab08e66e
-- USC-TX-ab08e66e | Tex. Tax Code § 151.313
def r_ab08e66e (g : CanonGlobal) : List Charge :=
  match input g "txMedicalSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas medical sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "qualifyingMedical" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.313; {g.year}")]

-- snippet ab78cd24
-- USC-TX-ab78cd24 | Tex. Tax Code § 151.313(a)(17)-(20)
def r_ab78cd24 (g : CanonGlobal) : List Charge :=
  match input g "txFamilyCareSales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas family care sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "exemptCareItem" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.313(a)(17)-(20); {g.year}")]

-- snippet aefba536
-- USC-TN-aefba536 | Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B)
def r_aefba536 (g : CanonGlobal) : List Charge :=
  match input g "tnEvSupplementalFee" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee electric vehicle supplemental fee" (pos (intField o "vehicles")) id
       (fun n => n * (if g.year == 2025 then 200 else 274))
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B); {g.year}")]

-- snippet afd5c8f5
-- USC-TX-afd5c8f5 | Tex. Tax Code §§ 151.333, 151.3335
def r_afd5c8f5 (g : CanonGlobal) : List Charge :=
  match input g "txMemorialDayHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas Memorial Day holiday sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "memorialDayHoliday" && ((boolField o "isEnergyStarAc" && x <= 6000) || (boolField o "isEnergyStarFridge" && x <= 2000) || boolField o "isWaterSense") then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.333, 151.3335; {g.year}")]

-- snippet b07012a9
-- USC-TN-b07012a9 | Tenn. Code Ann. § 67-7-203
def r_b07012a9 (g : CanonGlobal) : List Charge :=
  match input g "tnMineralSeverance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Tennessee county mineral severance tax" (pos (intField o "tons")) id
       (fun x => x * min (pos (intField o "centsPerTon")) 15 / 100)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-7-203; {g.year}")]

-- snippet b88e4198
-- USC-TN-b88e4198 | Tenn. Code Ann. § 67-5-704
def r_b88e4198 (g : CanonGlobal) : List Charge :=
  match input g "tnVeteranResidenceRelief" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee disabled veteran residence property tax" (pos (intField o "value"))
       (fun v => (if boolField o "disabledVeteran" then max (v - 175000) 0 else v) * 2500 / 10000)
       (fun a => a * pos (intField o "millage") / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-704; {g.year}")]

-- snippet b96b5898
-- USC-TX-b96b5898 | Tex. Tax Code § 151.3182
def r_b96b5898 (g : CanonGlobal) : List Charge :=
  match input g "txResearchEquip" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas qualified research equipment sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "qualifiedResearch" && !boolField o "claimedFranchiseCredit" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3182; {g.year}")]

-- snippet c094d7f9
-- USC-TX-c094d7f9 | Tex. Tax Code § 151.3565
def r_c094d7f9 (g : CanonGlobal) : List Charge :=
  match input g "txEmergencyPrepHoliday" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas emergency preparation sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "emergencyHoliday" && ((boolField o "isGenerator" && x <= 3000) || (boolField o "isShutterOrLadder" && x <= 300) || (boolField o "isOtherSupply" && x <= 75)) then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3565; {g.year}")]

-- snippet c3b42e4b
-- USC-TX-c3b42e4b | Tex. Tax Code § 151.317
def r_c3b42e4b (g : CanonGlobal) : List Charge :=
  match input g "txResidentialUtilitySales" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas residential utility sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "residentialUse" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.317; {g.year}")]

-- snippet cfc2cd5f
-- USC-TN-cfc2cd5f | Tenn. Code Ann. § 67-4-1901(a)
def r_cfc2cd5f (g : CanonGlobal) : List Charge :=
  match input g "tnCarRentalSurcharge" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Tennessee car rental surcharge" (pos (intField o "carRentalCharges")) id
       (fun x => x * (300 + min (pos (intField o "localRateBp")) 200) / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-4-1901(a); {g.year}")]

-- snippet d99885dc
-- USC-TN-d99885dc | Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103
def r_d99885dc (g : CanonGlobal) : List Charge :=
  match input g "tnPassengerVehicleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee passenger vehicle registration fee" (pos (intField o "vehicles")) id
       (fun n => n * 2650 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103; {g.year}")]

-- snippet e020b50a
-- USC-TN-e020b50a | Tenn. Code Ann. § 55-4-111(a)(1) Class (A)
def r_e020b50a (g : CanonGlobal) : List Charge :=
  match input g "tnMotorcycleReg" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee motorcycle registration fee" (pos (intField o "vehicles")) id
       (fun n => n * 1675 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-111(a)(1) Class (A); {g.year}")]

-- snippet 03cbfead
-- USC-TX-03cbfead | Tex. Tax Code § 23.231; Tex. Const. art. VIII, § 1(n)
def r_03cbfead (g : CanonGlobal) : List Charge :=
  match input g "txCircuitBreakerProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capLimit := if g.year == 2025 then 5160000 else 5320000
    [charge .propertyRecurrent s!"Texas circuit-breaker non-homestead property tax" (pos (intField o "marketValue"))
       (fun x =>
         if !(boolField o "homestead") && x <= capLimit && pos (intField o "priorAppraisedValue") > 0 then
           min x (pos (intField o "priorAppraisedValue") * 120 / 100 + pos (intField o "newImprovements"))
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 23.231; {g.year}")]

-- snippet 06c9c727
-- USC-TX-06c9c727 | Tex. Tax Code § 11.131
def r_06c9c727 (g : CanonGlobal) : List Charge :=
  match input g "txDisabledVeteranHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas 100% disabled veteran homestead property tax" (pos (intField o "propertyValue"))
       (fun x =>
         if boolField o "homestead" && (pos (intField o "vaDisabilityPct") >= 100 || boolField o "individuallyUnemployable" || boolField o "qualifyingSurvivingSpouse") then 0
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.131; {g.year}")]

-- snippet 0de9a86d
-- USC-TX-0de9a86d | Tex. Gov't Code Ch. 403, Subch. T
def r_0de9a86d (g : CanonGlobal) : List Charge :=
  match input g "txJetiProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas JETI school M&O limitation property tax" (pos (intField o "propertyValue"))
       (fun x =>
         if boolField o "jetiProject" then
           if boolField o "opportunityZone" then x * 2500 / 10000 else x * 5000 / 10000
         else x)
       (fun x => x * pos (intField o "schoolMoRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Gov't Code Ch. 403, Subch. T; {g.year}")]

-- snippet 1dc46b73
-- USC-TX-1dc46b73 | Tex. Tax Code § 11.27
def r_1dc46b73 (g : CanonGlobal) : List Charge :=
  match input g "txSolarWindExemption" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas solar or wind device exemption property tax" (pos (intField o "propertyValue"))
       (fun x => max (x - pos (intField o "solarDeviceValue")) 0)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.27; {g.year}")]

-- snippet 2f7de211
-- USC-TX-2f7de211 | Tex. Const. art. VIII, § 1(b); Tex. Tax Code § 11.01
def r_2f7de211 (g : CanonGlobal) : List Charge :=
  match input g "txGeneralProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local ad valorem property tax" (pos (intField o "propertyValue"))
       (fun x => if boolField o "constitutionallyExempt" then 0 else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Const. art. VIII, § 1(b); Tex. Tax Code § 11.01; {g.year}")]

-- snippet 3c4db687
-- USC-TX-3c4db687 | Tex. Tax Code § 151.107; 34 TAC § 3.286
def r_3c4db687 (g : CanonGlobal) : List Charge :=
  match input g "txRemoteSellerUse" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas remote seller use tax" (pos (intField o "price")) id
       (fun x => if pos (intField o "txRevenue12Mo") >= 500000 then x * 625 / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.107; 34 TAC § 3.286; {g.year}")]

-- snippet 56625a42
-- USC-TX-56625a42 | Tex. Tax Code § 151.302
def r_56625a42 (g : CanonGlobal) : List Charge :=
  match input g "txSaleForResale" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas sale for resale sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "validResaleCert" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.302; {g.year}")]

-- snippet 5e066147
-- USC-TX-5e066147 | Tex. Tax Code § 151.325; 47 U.S.C. § 151 note
def r_5e066147 (g : CanonGlobal) : List Charge :=
  match input g "txInternetAccessService" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas internet access sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "internetAccess" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.325; 47 U.S.C. § 151 note; {g.year}")]

-- snippet 6c9e2fef
-- USC-TX-6c9e2fef | Tex. Tax Code §§ 151.309, 151.310
def r_6c9e2fef (g : CanonGlobal) : List Charge :=
  match input g "txExemptOrgPurchase" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas exempt organization purchase sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "exemptBuyer" then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.309, 151.310; {g.year}")]

-- snippet 6cf230b9
-- USC-TX-6cf230b9 | Tex. Tax Code § 11.22
def r_6cf230b9 (g : CanonGlobal) : List Charge :=
  match input g "txDisabledVeteranPartial" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas partial disabled veteran property tax" (pos (intField o "propertyValue"))
       (fun x =>
         let rating := pos (intField o "vaDisabilityPct")
         let ex :=
           if rating >= 70 || (rating >= 10 && pos (intField o "age") >= 65) then 12000
           else if rating >= 50 then 10000
           else if rating >= 30 then 7500
           else if rating >= 10 then 5000
           else 0
         max (x - ex) 0)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.22; {g.year}")]

-- snippet 7c32c3cf
-- USC-TX-7c32c3cf | Tex. Tax Code §§ 11.251, 11.253
def r_7c32c3cf (g : CanonGlobal) : List Charge :=
  match input g "txFreeportProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas freeport and goods-in-transit property tax" (pos (intField o "inventoryValue"))
       (fun x => if (boolField o "freeportQualified" || boolField o "goodsInTransitQualified") && !(boolField o "localUnitOptOut") then 0 else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 11.251, 11.253; {g.year}")]

-- snippet 7d345b9d
-- USC-TX-7d345b9d | Tex. Tax Code §§ 23.51-23.59, 23.71-23.79
def r_7d345b9d (g : CanonGlobal) : List Charge :=
  match input g "txAgProductivityProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas 1-d-1 agricultural productivity property tax" (pos (intField o "marketValue"))
       (fun x => if boolField o "qualified1d1" then pos (intField o "productivityValue") else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 23.51-23.59, 23.71-23.79; {g.year}")]

-- snippet 82dd282b
-- USC-TX-82dd282b | Tex. Tax Code § 151.0595
def r_82dd282b (g : CanonGlobal) : List Charge :=
  match input g "txSingleLocalUseRate" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas remote seller single local use tax" (pos (intField o "price")) id
       (fun x => if boolField o "singleLocalRateElection" then x * 175 / 10000 else x * pos (intField o "destLocalRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 151.0595; {g.year}")]

-- snippet 88ee2948
-- USC-TX-88ee2948 | Tex. Tax Code § 11.26; Tex. Const. art. VIII, § 1-b(d)
def r_88ee2948 (g : CanonGlobal) : List Charge :=
  match input g "txSchoolTaxCeiling" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas school district ceiling property tax" (pos (intField o "propertyValue")) id
       (fun x =>
         let unCapped := x * pos (intField o "isdRateBp") / 10000
         if boolField o "homestead" && (pos (intField o "age") >= 65 || boolField o "disabled") && pos (intField o "priorIsdTaxCeiling") > 0 then
           min unCapped (pos (intField o "priorIsdTaxCeiling"))
         else unCapped)
       (level := .local) (statute := s!"Tex. Tax Code § 11.26; {g.year}")]

-- snippet 8cf5f7f0
-- USC-TX-8cf5f7f0 | Tex. Tax Code §§ 151.423, 151.424
def r_8cf5f7f0 (g : CanonGlobal) : List Charge :=
  match input g "txVendorSalesRemittance" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas net sales tax after vendor discount" (pos (intField o "salesTaxCollected")) id
       (fun x =>
         let discBp := (if boolField o "timelyFiled" then 50 else 0) + (if boolField o "prepaid" then 125 else 0)
         max (x - x * discBp / 10000) 0)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.423, 151.424; {g.year}")]

-- snippet 8d402464
-- USC-TX-8d402464 | Tex. Tax Code § 23.23; Tex. Const. art. VIII, § 1(i)
def r_8d402464 (g : CanonGlobal) : List Charge :=
  match input g "txHomesteadAppraisalCap" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas homestead capped-appraisal property tax" (pos (intField o "marketValue"))
       (fun x =>
         if boolField o "homestead" && pos (intField o "priorAppraisedValue") > 0 then
           min x (pos (intField o "priorAppraisedValue") * 110 / 100 + pos (intField o "newImprovements"))
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 23.23; {g.year}")]

-- snippet 9108a43a
-- USC-TX-9108a43a | Tex. Tax Code § 11.13(n)
def r_9108a43a (g : CanonGlobal) : List Charge :=
  match input g "txLocalHomesteadPct" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local percentage homestead property tax" (pos (intField o "propertyValue"))
       (fun x =>
         if boolField o "homestead" then
           let pct := min (pos (intField o "localHomesteadPct")) 20
           let ex := if pct > 0 then max (x * pct / 100) 5000 else 0
           max (x - ex) 0
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(n); {g.year}")]

-- snippet 9226880f
-- USC-TX-9226880f | Tex. Tax Code § 11.13(d), (f)
def r_9226880f (g : CanonGlobal) : List Charge :=
  match input g "txLocalSeniorHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local senior or disabled homestead property tax" (pos (intField o "propertyValue"))
       (fun x =>
         if boolField o "homestead" && (pos (intField o "age") >= 65 || boolField o "disabled") then
           let rawEx := pos (intField o "localSeniorExemption")
           let ex := if rawEx > 0 then max rawEx 3000 else 0
           max (x - ex) 0
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(d), (f); {g.year}")]

-- snippet ae670279
-- USC-TX-ae670279 | Tex. Tax Code § 11.261
def r_ae670279 (g : CanonGlobal) : List Charge :=
  match input g "txLocalTaxFreeze" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas optional local freeze property tax" (pos (intField o "propertyValue")) id
       (fun x =>
         let unCapped := x * pos (intField o "localRateBp") / 10000
         if boolField o "homestead" && boolField o "freezeAdopted" && (pos (intField o "age") >= 65 || boolField o "disabled") && pos (intField o "priorLocalTaxCeiling") > 0 then
           min unCapped (pos (intField o "priorLocalTaxCeiling"))
         else unCapped)
       (level := .local) (statute := s!"Tex. Tax Code § 11.261; {g.year}")]

-- snippet aeff330e
-- USC-TX-aeff330e | Tex. Tax Code § 151.303(c)
def r_aeff330e (g : CanonGlobal) : List Charge :=
  match input g "txUseTaxCredit" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas use tax after out-of-state credit" (pos (intField o "price")) id
       (fun x => max (x * 625 / 10000 - pos (intField o "otherStateSalesTaxPaid")) 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.303(c); {g.year}")]

-- snippet cc3a179b
-- USC-TX-cc3a179b | Tex. Tax Code §§ 11.132, 11.133, 11.134, 11.136
def r_cc3a179b (g : CanonGlobal) : List Charge :=
  match input g "txSurvivorVeteranHomestead" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas surviving spouse and donated veteran homestead property tax" (pos (intField o "propertyValue"))
       (fun x =>
         if !(boolField o "homestead") then x
         else if boolField o "survivingSpouseFirstResponder" || boolField o "survivingSpouseMilitaryKia" then 0
         else if boolField o "charityDonatedHome" then
           let pct := min (pos (intField o "vaDisabilityPct")) 100
           max (x - x * pct / 100) 0
         else x)
       (fun x => x * pos (intField o "localRateBp") / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 11.132, 11.133, 11.134, 11.136; {g.year}")]

-- snippet d66970d5
-- USC-TX-d66970d5 | Tex. Tax Code § 151.304
def r_d66970d5 (g : CanonGlobal) : List Charge :=
  match input g "txOccasionalSale" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas occasional sale sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "occasionalSale" && pos (intField o "salesCount12Mo") <= 2 && x <= 3000 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.304; {g.year}")]

-- snippet e1142a6a
-- USC-TX-e1142a6a | Tex. Tax Code §§ 26.04, 26.07, 26.08
def r_e1142a6a (g : CanonGlobal) : List Charge :=
  match input g "txVoterApprovalProperty" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas voter-approval rate capped M&O property tax" (pos (intField o "propertyValue")) id
       (fun x =>
         let nnr := pos (intField o "noNewRevenueRateBp")
         let maxRateBp := if boolField o "isSchoolDistrict" then nnr * 10250 / 10000 else nnr * 10350 / 10000
         let effRateBp := if boolField o "voterApproved" then pos (intField o "proposedMoRateBp") else min (pos (intField o "proposedMoRateBp")) maxRateBp
         x * effRateBp / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 26.04, 26.07, 26.08; {g.year}")]

-- snippet feee1383
-- USC-TX-feee1383 | Tex. Tax Code § 151.0242
def r_feee1383 (g : CanonGlobal) : List Charge :=
  match input g "txMarketplaceProvider" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas marketplace provider sales tax" (pos (intField o "price")) id
       (fun x => if boolField o "marketplaceProvider" then x * (625 + pos (intField o "localRateBp")) / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.0242; {g.year}")]

def family : Family :=
  { name := "1200 usb3g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_08981f73 g ++ r_2b1d065d g ++ r_2c0680e1 g ++ r_2c288824 g ++ r_31d2789e g ++ r_54d2b25b g ++ r_563b8730 g ++ r_5a1f6a56 g ++ r_739ed285 g ++ r_7c217ad1 g ++ r_87054fc3 g ++ r_8e03b941 g ++ r_8e6a51de g ++ r_9ee483fa g ++ r_a72b48bd g ++ r_ab08e66e g ++ r_ab78cd24 g ++ r_aefba536 g ++ r_afd5c8f5 g ++ r_b07012a9 g ++ r_b88e4198 g ++ r_b96b5898 g ++ r_c094d7f9 g ++ r_c3b42e4b g ++ r_cfc2cd5f g ++ r_d99885dc g ++ r_e020b50a g ++ r_03cbfead g ++ r_06c9c727 g ++ r_0de9a86d g ++ r_1dc46b73 g ++ r_2f7de211 g ++ r_3c4db687 g ++ r_56625a42 g ++ r_5e066147 g ++ r_6c9e2fef g ++ r_6cf230b9 g ++ r_7c32c3cf g ++ r_7d345b9d g ++ r_82dd282b g ++ r_88ee2948 g ++ r_8cf5f7f0 g ++ r_8d402464 g ++ r_9108a43a g ++ r_9226880f g ++ r_ae670279 g ++ r_aeff330e g ++ r_cc3a179b g ++ r_d66970d5 g ++ r_e1142a6a g ++ r_feee1383 g }

def families : List Family := [family]

end UsGlobal.Usb3gTaxes

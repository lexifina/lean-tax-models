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

-- snippet 3265d312
-- USC-TN-3265d312 | Tenn. Code Ann. § 50-7-403(b)(1)(A)
def r_3265d312 (g : CanonGlobal) : List Charge :=
  match input g "tnNewEmployerUi" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployer s!"Tennessee new employer UI tax" (pos (intField o "employeeWages"))
       (fun w => min w 7000) (fun w => w * 270 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 50-7-403(b)(1)(A); {g.year}")]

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

-- snippet 8ec0777b
-- USC-TN-8ec0777b | Tenn. Code Ann. § 50-7-213(a)
def r_8ec0777b (g : CanonGlobal) : List Charge :=
  match input g "tnUiWageBase" with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .sscEmployer s!"Tennessee employer UI wage base tax" (pos (intField o "employeeWages"))
       (fun w => min w 7000)
       (fun w => w * (if intField o "rateBp" > 0 then intField o "rateBp" else 270) / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 50-7-213(a); {g.year}")]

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

def family : Family :=
  { name := "1200 usb3g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_9ee483fa g ++ r_aefba536 g ++ r_b07012a9 g ++ r_d99885dc g ++ r_e020b50a g ++ r_08981f73 g ++ r_2b1d065d g ++ r_2c0680e1 g ++ r_2c288824 g ++ r_31d2789e g ++ r_3265d312 g ++ r_54d2b25b g ++ r_563b8730 g ++ r_5a1f6a56 g ++ r_739ed285 g ++ r_7c217ad1 g ++ r_87054fc3 g ++ r_8e03b941 g ++ r_8e6a51de g ++ r_8ec0777b g ++ r_a72b48bd g ++ r_ab08e66e g ++ r_ab78cd24 g ++ r_afd5c8f5 g ++ r_b88e4198 g ++ r_b96b5898 g ++ r_c094d7f9 g ++ r_c3b42e4b g ++ r_cfc2cd5f g }

def families : List Family := [family]

end UsGlobal.Usb3gTaxes

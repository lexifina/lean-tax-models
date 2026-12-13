import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TX, TN: rules added by builder usb3g (30 Nov 2026)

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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb3g/ -/

-- snippet 014768f0
-- USC-DC-014768f0 | D.C. Code § 47-3702(a-1)(1)
def r_014768f0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcEstateBrackets» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let zbaRaw := TaxKernel.K.«zeroBracketAmount».int o
    let zba := if zbaRaw > 0 then zbaRaw else 4000000
    [charge .estate s!"District of Columbia estate tax" (pos (TaxKernel.K.«taxableEstate».int o)) id
       (fun x =>
         max (min x 1500000 - max 1000000 zba) 0 * 640 / 10000 +
         max (min x 2000000 - max 1500000 zba) 0 * 720 / 10000 +
         max (min x 2500000 - max 2000000 zba) 0 * 800 / 10000 +
         max (min x 3000000 - max 2500000 zba) 0 * 880 / 10000 +
         max (min x 3500000 - max 3000000 zba) 0 * 960 / 10000 +
         max (min x 4000000 - max 3500000 zba) 0 * 1040 / 10000 +
         max (min x 5000000 - max 4000000 zba) 0 * 1120 / 10000 +
         max (min x 6000000 - max 5000000 zba) 0 * 1200 / 10000 +
         max (min x 7000000 - max 6000000 zba) 0 * 1280 / 10000 +
         max (min x 8000000 - max 7000000 zba) 0 * 1360 / 10000 +
         max (min x 9000000 - max 8000000 zba) 0 * 1440 / 10000 +
         max (min x 10000000 - max 9000000 zba) 0 * 1520 / 10000 +
         max (x - max 10000000 zba) 0 * 1600 / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-3702(a-1)(1); {g.year}")]

-- snippet 02e28704
-- USC-KS-02e28704 | K.S.A. 12-189; 12-192
def r_02e28704 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksLocalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kansas local retailers sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"K.S.A. 12-189; 12-192; {g.year}")]

-- snippet 033b9d5a
-- USC-ME-033b9d5a | 36 M.R.S. ch. 215 (§§ 1861-1865)
def r_033b9d5a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gen := pos (TaxKernel.K.«generalPurchases».int o)
    let food := pos (TaxKernel.K.«preparedFood@amount».int o)
    let lodg := pos (TaxKernel.K.«lodging».int o)
    let auto := pos (TaxKernel.K.«shortTermAutoRental».int o)
    let cann := pos (TaxKernel.K.«adultUseCannabis».int o)
    let cannBp := if g.year <= 2025 then 1000 else 1400
    let gross := gen * 550 / 10000 + food * 800 / 10000 + lodg * 900 / 10000 + auto * 1000 / 10000 + cann * cannBp / 10000
    let net := pos (gross - pos (TaxKernel.K.«outOfStateTaxPaid».int o))
    [charge .salesTax s!"Maine use tax" (gen + food + lodg + auto + cann) id (fun _ => net)
       (level := .state) (statute := s!"36 M.R.S. §§ 1861, 1811; {g.year}")]

-- snippet 03a4d20a
-- USC-ND-03a4d20a | N.D.C.C. § 57-02-08.8
def r_03a4d20a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndDisabledVetCreditNet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxableVal := pos (TaxKernel.K.«taxableValue».int o)
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    let effPct :=
      if TaxKernel.K.«unemployable».bool o || TaxKernel.K.«dicSurvivingSpouse».bool o then 100
      else if TaxKernel.K.«disabledVeteran».bool o && TaxKernel.K.«disabilityPct».int o >= 50 then min (pos (TaxKernel.K.«disabilityPct».int o)) 100
      else 0
    let exemptTaxable := (min taxableVal 9000) * effPct / 100
    let netTaxable := max (taxableVal - exemptTaxable) 0
    [charge .propertyRecurrent s!"North Dakota property tax after disabled veteran credit" netTaxable id
       (fun x => x * localRateBp / 10000)
       (level := .local) (statute := s!"N.D.C.C. § 57-02-08.8(1); {g.year}")]

-- snippet 03bbb193
-- USC-TX-03bbb193 | Tex. Tax Code §§ 154.021, 154.022
def r_03bbb193 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txCigaretteTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas cigarette tax" (pos (TaxKernel.K.«cigarettesPacks».int o)) id
       (fun x => if TaxKernel.K.«overThreeLbsPerThousand».bool o then x * 1452 / 1000 else x * 141 / 100)
       (level := .state) (statute := s!"Tex. Tax Code §§ 154.021, 154.022; {g.year}")]

-- snippet 03cbfead
-- USC-TX-03cbfead | Tex. Tax Code § 23.231; Tex. Const. art. VIII, § 1(n)
def r_03cbfead (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txCircuitBreakerProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let capLimit := if g.year == 2025 then 5160000 else 5320000
    [charge .propertyRecurrent s!"Texas circuit-breaker non-homestead property tax" (pos (TaxKernel.K.«marketValue».int o))
       (fun x =>
         if !(TaxKernel.K.«homestead».bool o) && x <= capLimit && pos (TaxKernel.K.«priorAppraisedValue».int o) > 0 then
           min x (pos (TaxKernel.K.«priorAppraisedValue».int o) * 120 / 100 + pos (TaxKernel.K.«newImprovements».int o))
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 23.231; {g.year}")]

-- snippet 04842ac9
-- USC-KS-04842ac9 | K.S.A. 79-201x; K.S.A. 72-5142
def r_04842ac9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksSchoolLevyResidential» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Kansas statewide school levy residential property tax" (pos (TaxKernel.K.«appraisedValue».int o))
       (fun x => if TaxKernel.K.«residential».bool o then max (x - 75000) 0 * 115 / 1000 else x * 250 / 1000)
       (fun a => a * 20 / 1000)
       (level := .state) (statute := s!"K.S.A. 79-201x; K.S.A. 72-5142; {g.year}")]

-- snippet 04dad652
-- USC-TX-04dad652 | Tex. Tax Code §§ 152.021, 152.022
def r_04dad652 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMotorVehicleSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let net := max (pos (TaxKernel.K.«vehiclePurchasePrice».int o) - pos (TaxKernel.K.«tradeInValue».int o)) 0
    [charge .salesTax s!"Texas motor vehicle sales and use tax" net id
       (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 152.021, 152.022; {g.year}")]

-- snippet 0611cd4f
-- USC-TX-0611cd4f | Tex. Tax Code §§ 152.047, 152.063
def r_0611cd4f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSellerFinancedVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas seller-financed motor vehicle sales tax" (pos (TaxKernel.K.«paymentsReceived».int o)) id
       (fun x => if TaxKernel.K.«sellerFinancedVehicle».bool o then x * 625 / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code §§ 152.047, 152.063; {g.year}")]

-- snippet 06366b28
-- USC-AR-06366b28 | DFA Miscellaneous Tax Descriptions
def r_06366b28 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arAgAssessments» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cattle := pos (TaxKernel.K.«cattleHead».int o)
    let riceBu := pos (TaxKernel.K.«riceBushels».int o)
    let grainBu := pos (TaxKernel.K.«cornWheatBushels».int o)
    let soyVal := pos (TaxKernel.K.«soybeanValue».int o)
    let base := cattle + riceBu + grainBu + soyVal
    let tax := cattle + (riceBu * 270 + grainBu * 100) / 10000 + soyVal * 50 / 10000
    [charge .excise s!"Arkansas agricultural commodity assessment" base id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"DFA Miscellaneous Tax Descriptions; {g.year}")]

-- snippet 06aea0c0
-- USC-US-CNTY-06aea0c0 | Cook County, IL Code § 74-102(a)
def r_06aea0c0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookTransferBase» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := pos (TaxKernel.K.«transferPrice».int o - TaxKernel.K.«continuingMortgage».int o)
    [charge .transactions s!"Cook County real property transfer tax" netVal id
       (fun x => if x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-102(a); {g.year}")]

-- snippet 06c9c727
-- USC-TX-06c9c727 | Tex. Tax Code § 11.131
def r_06c9c727 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txDisabledVeteranHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas 100% disabled veteran homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         if TaxKernel.K.«homestead».bool o && (pos (TaxKernel.K.«vaDisabilityPct».int o) >= 100 || TaxKernel.K.«individuallyUnemployable».bool o || TaxKernel.K.«qualifyingSurvivingSpouse».bool o) then 0
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.131; {g.year}")]

-- snippet 08302dd1
-- USC-DC-08302dd1 | D.C. Code § 47-812(b-12)(3); § 47-813(c-9)(2)(B)
def r_08302dd1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcClass1bProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let thresh := if g.year == 2025 then 2500000 else 2558000
    [charge .propertyRecurrent s!"District of Columbia Class 1B residential property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => (min x thresh) * 85 / 10000 + (max (x - thresh) 0) * 100 / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-812(b-12)(3); § 47-813(c-9)(2)(B); {g.year}")]

-- snippet 08981f73
-- USC-TN-08981f73 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(2)
def r_08981f73 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnCommercialProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee commercial property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => v * 4000 / 10000) (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(2); {g.year}")]

-- snippet 0a23841f
-- USC-ND-0a23841f | N.D.C.C. Ch. 57-51.1
def r_0a23841f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndOilExtractionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«exempt5751103».bool o then 0
      else if TaxKernel.K.«onReservationTrust».bool o && TaxKernel.K.«wtiTriggerMet».bool o then 600
      else 500
    [charge .excise s!"North Dakota oil extraction tax" (pos (TaxKernel.K.«oilExtractionValue».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-51.1-02, 57-51.1-03; {g.year}")]

-- snippet 0b2f5ff1
-- USC-AR-0b2f5ff1 | Ark. Code § 26-58-111
def r_0b2f5ff1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arSaltWaterSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let swBarrels := pos (TaxKernel.K.«saltWaterBarrels».int o)
    let otherVal := pos (TaxKernel.K.«otherResourceValue».int o)
    let base := swBarrels + otherVal
    let tax := swBarrels * 245 / 100000 + otherVal * 500 / 10000
    [charge .excise s!"Arkansas salt water and resource severance tax" base id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"Ark. Code § 26-58-111; {g.year}")]

-- snippet 0de9a86d
-- USC-TX-0de9a86d | Tex. Gov't Code Ch. 403, Subch. T
def r_0de9a86d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txJetiProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas JETI school M&O limitation property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         if TaxKernel.K.«jetiProject».bool o then
           if TaxKernel.K.«opportunityZone».bool o then x * 2500 / 10000 else x * 5000 / 10000
         else x)
       (fun x => x * pos (TaxKernel.K.«schoolMoRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Gov't Code Ch. 403, Subch. T; {g.year}")]

-- snippet 108f2769
-- USC-TN-108f2769 | Tenn. Code Ann. § 55-4-116(a)(2)(A)-(B), (b)(1)
def r_108f2769 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnHybridVehicleFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := max (pos (TaxKernel.K.«vehicles@count».int o)) (if TaxKernel.K.«hybrid».bool o || TaxKernel.K.«plugInHybrid».bool o then 1 else 0)
    [charge .other s!"Tennessee hybrid vehicle supplemental registration fee" cnt id
       (fun x => x * 100)
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-116(a)(2)(A)-(B), (b)(1); {g.year}")]

-- snippet 1202a976
-- USC-TX-1202a976 | Tex. Tax Code §§ 160.021, 160.022, 160.026
def r_1202a976 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txBoatSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas boat and boat motor sales tax" (pos (TaxKernel.K.«boatPurchasePrice».int o)) id
       (fun x => min (x * 625 / 10000) 18750)
       (level := .state) (statute := s!"Tex. Tax Code §§ 160.021, 160.022, 160.026; {g.year}")]

-- snippet 12fe14fa
-- USC-US-CNTY-12fe14fa | Wake County, NC FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 42
def r_12fe14fa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeArt42SalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County Article 42 sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wake County FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 42; {g.year}")]

-- snippet 1393e6da
-- USC-NE-1393e6da | Neb. Rev. Stat. § 77-2701.16
def r_1393e6da (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neEnumeratedServicesSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Nebraska enumerated services sales tax" (pos (TaxKernel.K.«servicePurchase».int o)) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2701.16; {g.year}")]

-- snippet 143c0ec1
-- USC-ID-143c0ec1 | Idaho Code § 63-2701
def r_143c0ec1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idKilowattHourTax» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exemptIndustrialOrMining».bool o then [] else
    [charge .excise s!"Idaho hydroelectric kilowatt hour tax" (pos (TaxKernel.K.«kilowattHours».int o)) id (fun x => x * 5 / 10000)
       (level := .state) (statute := s!"Idaho Code § 63-2701; {g.year}")]

-- snippet 179b9ead
-- USC-VT-179b9ead | 32 V.S.A. § 9744
def r_179b9ead (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtUseTaxCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let paidAmt := pos (TaxKernel.K.«otherStateTaxPaid».int o)
    let otherBp := pos (TaxKernel.K.«otherStateTaxRateBp».int o)
    [charge .salesTax s!"Vermont use tax after out-of-state credit" (pos (TaxKernel.K.«outOfStatePurchases».int o)) id
       (fun x =>
         let vtTax := x * 600 / 10000
         let cred := if TaxKernel.K.«noReciprocity».bool o then 0 else (if paidAmt > 0 then paidAmt else x * otherBp / 10000)
         max (vtTax - cred) 0)
       (level := .state) (statute := s!"32 V.S.A. § 9744; {g.year}")]

-- snippet 18f214fc
-- USC-ND-18f214fc | N.D.C.C. § 57-02-27
def r_18f214fc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndClassifiedProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let assessed := pos (TaxKernel.K.«trueFullValue».int o) * 5000 / 10000
    let taxable := assessed * (if TaxKernel.K.«isResidential».bool o then 900 else 1000) / 10000
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"North Dakota classified property tax" taxable id
       (fun x => x * localRateBp / 10000)
       (level := .local) (statute := s!"N.D.C.C. §§ 57-02-01(3), 57-02-27(1)-(2); {g.year}")]

-- snippet 19506a39
-- USC-VT-19506a39 | 32 V.S.A. § 7402
def r_19506a39 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEstateThreshold» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«grossEstate».int o) + pos (TaxKernel.K.«recentGifts».int o)
    [charge .estate s!"Vermont estate filing and payment threshold tax" base id
       (fun x => max (x - 5000000) 0 * 1600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 7402; {g.year}")]

-- snippet 197adeb5
-- USC-AR-197adeb5 | Ark. Code §§ 20-79-401, 23-17-101
def r_197adeb5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arTelecomRelaySurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let lines := pos (TaxKernel.K.«cmrsNumbers».int o) + pos (TaxKernel.K.«lecAccessLines».int o)
    let months := max (pos (TaxKernel.K.«months».int o)) 1
    [charge .excise s!"Arkansas telecommunications relay surcharge" lines id
       (fun x => x * months * 2 / 100)
       (level := .state) (statute := s!"Ark. Code §§ 20-79-401, 23-17-101; {g.year}")]

-- snippet 19f86792
-- USC-DE-19f86792 | 22 Del. C. § 1601
def r_19f86792 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deMunicipalRealtyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := min (pos (TaxKernel.K.«rateBp».int o)) 150
    if rateBp == 0 then [] else
    [charge .transactions s!"Delaware municipal realty transfer tax" (pos (TaxKernel.K.«price».int o)) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"22 Del. C. § 1601; {g.year}")]

-- snippet 1b1a8ff8
-- USC-CO-1b1a8ff8 | Colo. Rev. Stat. § 39-13-102
def r_1b1a8ff8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coRealEstateDocumentaryFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Colorado real estate documentary fee" (pos (TaxKernel.K.«consideration».int o)) id
       (fun x => if x <= 500 then 0 else ((x + 49) / 100) / 100)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-13-102(2)(a)-(b); {g.year}")]

-- snippet 1ba5d40a
-- USC-ND-1ba5d40a | N.D.C.C. Ch. 57-51
def r_1ba5d40a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndOilGrossProduction» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let oilVal := pos (TaxKernel.K.«oilGrossValue».int o)
    let gasMcf := pos (TaxKernel.K.«gasMcf».int o)
    let gasRateTenThousandths := pos (TaxKernel.K.«gasRateTenThousandths».int o)
    let due := oilVal * 500 / 10000 + gasMcf * gasRateTenThousandths / 10000
    [charge .excise s!"North Dakota oil and gas gross production tax" oilVal id
       (fun _ => due)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-51-02, 57-51-02.2; {g.year}")]

-- snippet 1d8bd019
-- USC-TX-1d8bd019 | Tex. Tax Code § 11.13(c); Tex. Const. art. VIII, § 1-b(c)
def r_1d8bd019 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSchoolSeniorHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas senior or disabled school homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x => if TaxKernel.K.«homestead».bool o && (pos (TaxKernel.K.«age».int o) >= 65 || TaxKernel.K.«disabled».bool o) then max (x - 60000) 0 else x)
       (fun x => x * pos (TaxKernel.K.«isdRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(c); Tex. Const. art. VIII, § 1-b(c); {g.year}")]

-- snippet 1dc46b73
-- USC-TX-1dc46b73 | Tex. Tax Code § 11.27
def r_1dc46b73 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSolarWindExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas solar or wind device exemption property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x => max (x - pos (TaxKernel.K.«solarDeviceValue».int o)) 0)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.27; {g.year}")]

-- snippet 1e7cde26
-- USC-KS-1e7cde26 | K.S.A. 79-3603
def r_1e7cde26 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksStarBondSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kansas STAR bond district sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«starBondDistrict».bool o then x * 200 / 10000 else 0)
       (level := .state) (statute := s!"K.S.A. 79-3603; {g.year}")]

-- snippet 20324099
-- USC-MS-20324099 | Miss. Code Ann. § 27-65-17(1)(n); 2025 HB 1 § 3
def r_20324099 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msGrocerySalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«snapPurchase».bool o then 0
      else if g.year == 2025 && TaxKernel.K.«beforeJuly2025».bool o then 700
      else 500
    [charge .salesTax s!"Mississippi grocery retail sales tax" (pos (TaxKernel.K.«amount».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(n); 2025 HB 1 § 3; {g.year}")]

-- snippet 22f9b533
-- USC-US-CNTY-22f9b533 | Cook County, IL Code § 74-102(d)
def r_22f9b533 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookTransfereeIncidence» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let shifted := TaxKernel.K.«transferorStateLawExempt».bool o
    [charge .transactions s!"Cook County transferee shifted transfer tax" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if !shifted || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-102(d); {g.year}")]

-- snippet 230f23eb
-- USC-TX-230f23eb | Tex. Tax Code §§ 156.051, 156.052, 156.101
def r_230f23eb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txStateHotelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := pos (TaxKernel.K.«hotelRoomRate».int o)
    let nights := pos (TaxKernel.K.«nights».int o)
    [charge .excise s!"Texas state hotel occupancy tax" (rate * nights) id
       (fun x => if rate < 15 || nights >= 30 || TaxKernel.K.«permanentResident».bool o then 0 else x * 600 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 156.051, 156.052, 156.101; {g.year}")]

-- snippet 24333ff5
-- USC-DC-24333ff5 | D.C. Code § 47-3702(a-1)(2)
def r_24333ff5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcEstateOutOfDistrict» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let zbaRaw := TaxKernel.K.«zeroBracketAmount».int o
    let zba := if zbaRaw > 0 then zbaRaw else 4000000
    let outProp := pos (TaxKernel.K.«outOfDcProperty».int o)
    let grossIn := pos (TaxKernel.K.«grossEstate».int o)
    [charge .estate s!"District of Columbia prorated estate tax" (pos (TaxKernel.K.«taxableEstate».int o)) id
       (fun x =>
         let baseTax :=
           max (min x 1500000 - max 1000000 zba) 0 * 640 / 10000 +
           max (min x 2000000 - max 1500000 zba) 0 * 720 / 10000 +
           max (min x 2500000 - max 2000000 zba) 0 * 800 / 10000 +
           max (min x 3000000 - max 2500000 zba) 0 * 880 / 10000 +
           max (min x 3500000 - max 3000000 zba) 0 * 960 / 10000 +
           max (min x 4000000 - max 3500000 zba) 0 * 1040 / 10000 +
           max (min x 5000000 - max 4000000 zba) 0 * 1120 / 10000 +
           max (min x 6000000 - max 5000000 zba) 0 * 1200 / 10000 +
           max (min x 7000000 - max 6000000 zba) 0 * 1280 / 10000 +
           max (min x 8000000 - max 7000000 zba) 0 * 1360 / 10000 +
           max (min x 9000000 - max 8000000 zba) 0 * 1440 / 10000 +
           max (min x 10000000 - max 9000000 zba) 0 * 1520 / 10000 +
           max (x - max 10000000 zba) 0 * 1600 / 10000
         let gross := if grossIn > 0 then grossIn else x
         if gross <= 0 then 0 else baseTax - baseTax * (min outProp gross) / gross)
       (level := .state) (statute := s!"D.C. Code § 47-3702(a-1)(2); {g.year}")]

-- snippet 260cd238
-- USC-MO-260cd238 | RSMo Ch. 311, Ch. 313; §§ 311.550, 313.822
def r_260cd238 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moAlcoholGamingExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spirits := pos (TaxKernel.K.«spiritsGallons».int o)
    let wine := pos (TaxKernel.K.«wineGallons».int o)
    let agr := pos (TaxKernel.K.«gamingAgr».int o)
    let wineAgCents := if g.year >= 2026 && TaxKernel.K.«onOrAfterJuly2026».bool o then wine * 21 else 0
    let due := spirits * 2 + wineAgCents / 100 + agr * 2100 / 10000
    [charge .excise s!"Missouri liquor and gaming excise tax" (spirits + wine + agr) id (fun _ => due)
       (level := .state) (statute := s!"RSMo §§ 311.550, 313.822; {g.year}")]

-- snippet 29f98643
-- USC-US-CNTY-29f98643 | Cook County, IL Code §§ 74-106(9), 74-106(10)
def r_29f98643 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookCorpReorgExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«parentSubsidiaryReorg».bool o
    [charge .transactions s!"Cook County corporate reorganization transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code §§ 74-106(9), 74-106(10); {g.year}")]

-- snippet 2a2d53cb
-- USC-ID-2a2d53cb | Idaho Code § 63-2402
def r_2a2d53cb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exemptDyedOrGaseous».bool o then [] else
    [charge .excise s!"Idaho motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 32 / 100)
       (level := .state) (statute := s!"Idaho Code § 63-2402; {g.year}")]

-- snippet 2b1d065d
-- USC-TX-2b1d065d | Tex. Tax Code § 151.318
def r_2b1d065d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txManufacturingEquip» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas manufacturing equipment sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«directManufacturing».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.318; {g.year}")]

-- snippet 2c0680e1
-- USC-TN-2c0680e1 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-901(a)(1)
def r_2c0680e1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnBusinessPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee business tangible personal property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => v * 3000 / 10000) (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-901(a)(1); {g.year}")]

-- snippet 2c288824
-- USC-TN-2c288824 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(3)
def r_2c288824 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnResidentialProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee residential property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => v * 2500 / 10000) (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(3); {g.year}")]

-- snippet 2c40e45c
-- USC-AR-2c40e45c | Ark. Code § 26-58-111(6)
def r_2c40e45c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arOilSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if pos (TaxKernel.K.«barrelsPerDay».int o) <= 10 then 400 else 500
    [charge .excise s!"Arkansas oil severance tax" (pos (TaxKernel.K.«marketValue».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"Ark. Code § 26-58-111(6); {g.year}")]

-- snippet 2cc5fa30
-- USC-SC-2cc5fa30 | S.C. Code § 12-21-2420
def r_2cc5fa30 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scAdmissionsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Carolina admissions license tax" (pos (TaxKernel.K.«admissionsReceipts».int o)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"S.C. Code § 12-21-2420; {g.year}")]

-- snippet 2cf564ac
-- USC-TX-2cf564ac | Tex. Tax Code §§ 162.101, 162.102
def r_2cf564ac (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txGasolineTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas gasoline motor fuel tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 20 / 100)
       (level := .state) (statute := s!"Tex. Tax Code §§ 162.101, 162.102; {g.year}")]

-- snippet 2f7de211
-- USC-TX-2f7de211 | Tex. Const. art. VIII, § 1(b); Tex. Tax Code § 11.01
def r_2f7de211 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txGeneralProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local ad valorem property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x => if TaxKernel.K.«constitutionallyExempt».bool o then 0 else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Const. art. VIII, § 1(b); Tex. Tax Code § 11.01; {g.year}")]

-- snippet 2fe87839
-- USC-TX-2fe87839 | Tex. Alco. Bev. Code §§ 201.03, 201.04, 201.42, 203.01
def r_2fe87839 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txAlcoholExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spirits := pos (TaxKernel.K.«spiritsGallons».int o)
    let wine := pos (TaxKernel.K.«wineGallons».int o)
    let sparkling := pos (TaxKernel.K.«sparklingWineGallons».int o)
    let malt := pos (TaxKernel.K.«maltBarrels».int o)
    [charge .excise s!"Texas alcoholic beverage excise tax" (spirits + wine + sparkling + malt) id
       (fun _ => (spirits * 2400 + wine * 204 + sparkling * 516 + malt * 6000) / 1000)
       (level := .state) (statute := s!"Tex. Alco. Bev. Code §§ 201.03, 201.04, 201.42, 203.01; {g.year}")]

-- snippet 30497270
-- USC-TX-30497270 | Tex. Tax Code § 11.13(b); Tex. Const. art. VIII, § 1-b(c)
def r_30497270 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSchoolHomesteadExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas school homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x => if TaxKernel.K.«homestead».bool o then max (x - 140000) 0 else x)
       (fun x => x * pos (TaxKernel.K.«isdRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(b); Tex. Const. art. VIII, § 1-b(c); {g.year}")]

-- snippet 3134f796
-- USC-US-CNTY-3134f796 | Cook County, IL Code § 74-110
def r_3134f796 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookContingentEarnoutTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Cook County contingent consideration transfer tax" (pos (TaxKernel.K.«contingentEarnoutPaid».int o)) id
       (fun x => if x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-110; {g.year}")]

-- snippet 31d2789e
-- USC-TX-31d2789e | Tex. Tax Code § 151.3595
def r_31d2789e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLargeDataCenter» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas large data center sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«investment».int o >= 500000000 && TaxKernel.K.«newJobs».int o >= 40 && TaxKernel.K.«sqFt».int o >= 250000 && TaxKernel.K.«qualifyingWage».bool o && TaxKernel.K.«yearsElapsed».int o <= 20 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3595; {g.year}")]

-- snippet 339d170d
-- USC-AR-339d170d | Ark. Code § 26-57-904
def r_339d170d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arSoftDrinkTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let syrupGal := pos (TaxKernel.K.«syrupGallons».int o)
    let drinkGal := pos (TaxKernel.K.«bottledOrPowderGallons».int o)
    let totalGal := syrupGal + drinkGal
    let tax := (syrupGal * 1260 + drinkGal * 206) / 1000
    [charge .excise s!"Arkansas soft drink excise tax" totalGal id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"Ark. Code § 26-57-904; {g.year}")]

-- snippet 35f154f3
-- USC-TX-35f154f3 | Tex. Tax Code § 152.024
def r_35f154f3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVehicleEvenExchangeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let parties := max (pos (TaxKernel.K.«parties».int o)) (if TaxKernel.K.«vehicleEvenExchange».bool o then 1 else 0)
    [charge .transactions s!"Texas even exchange motor vehicle tax" parties id
       (fun x => x * 5)
       (level := .state) (statute := s!"Tex. Tax Code § 152.024; {g.year}")]

-- snippet 37db4d43
-- USC-TX-37db4d43 | Tex. Bus. & Com. Code § 102.052
def r_37db4d43 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSobEntryFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas sexually oriented business entry fee" (pos (TaxKernel.K.«sobEntries».int o)) id
       (fun x => x * 5)
       (level := .state) (statute := s!"Tex. Bus. & Com. Code § 102.052; {g.year}")]

-- snippet 387a5399
-- USC-TX-387a5399 | Tex. Ins. Code §§ 221.002, 222.003, 223.003, 225.004
def r_387a5399 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txInsurancePremiumTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas insurance premium tax" (pos (TaxKernel.K.«grossPremiums».int o)) id
       (fun x =>
         if TaxKernel.K.«surplusLines».bool o then x * 485 / 10000
         else if TaxKernel.K.«titleInsurance».bool o then x * 135 / 10000
         else if TaxKernel.K.«lifeHealth».bool o then min x 450000 * 875 / 100000 + max (x - 450000) 0 * 175 / 10000
         else x * 160 / 10000)
       (level := .state) (statute := s!"Tex. Ins. Code §§ 221.002, 222.003, 223.003, 225.004; {g.year}")]

-- snippet 39079f2b
-- USC-ND-39079f2b | N.D.C.C. § 57-02-27.1
def r_39079f2b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndTrueFullValueProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let baseVal := if TaxKernel.K.«isAgricultural».bool o then pos (TaxKernel.K.«agProductivityValue».int o) else pos (TaxKernel.K.«propertyValue».int o)
    let assessed := baseVal * 5000 / 10000
    let pctBp := if !TaxKernel.K.«isAgricultural».bool o && TaxKernel.K.«isResidential».bool o then 900 else 1000
    let taxable := assessed * pctBp / 10000
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"North Dakota property tax on true and full value" taxable id
       (fun x => x * localRateBp / 10000)
       (level := .local) (statute := s!"N.D.C.C. § 57-02-27.1(1); {g.year}")]

-- snippet 3a25f896
-- USC-SC-3a25f896 | S.C. Code § 12-20-40
def r_3a25f896 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scCorporateLicenseMin» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exempt1220110».bool o then [] else
    [charge .cit s!"South Carolina initial corporate license fee" (pos (TaxKernel.K.«filings».int o)) id (fun x => x * 25)
       (level := .state) (statute := s!"S.C. Code § 12-20-40; {g.year}")]

-- snippet 3a7f31d3
-- USC-TX-3a7f31d3 | Tex. Tax Code §§ 162.201, 162.202
def r_3a7f31d3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txDieselTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas diesel motor fuel tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 20 / 100)
       (level := .state) (statute := s!"Tex. Tax Code §§ 162.201, 162.202; {g.year}")]

-- snippet 3c4db687
-- USC-TX-3c4db687 | Tex. Tax Code § 151.107; 34 TAC § 3.286
def r_3c4db687 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txRemoteSellerUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas remote seller use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if pos (TaxKernel.K.«txRevenue12Mo».int o) >= 500000 then x * 625 / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.107; 34 TAC § 3.286; {g.year}")]

-- snippet 3ca537fa
-- USC-KY-3ca537fa | KRS 138.220; KRS 138.228
def r_3ca537fa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyMotorFuelExcise» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let gGas := pos (TaxKernel.K.«gasolineGallons».int o)
    let gLpg := pos (TaxKernel.K.«lpgGallons».int o)
    let gSpec := pos (TaxKernel.K.«specialFuelGallons».int o)
    let tot := gGas + gLpg + gSpec
    let fee := if TaxKernel.K.«exemptAssuranceFee».bool o then 0 else (gGas + gSpec) * 14
    if tot == 0 then [] else
    [charge .excise s!"Kentucky motor fuel excise tax" tot id (fun _ => (gGas * 250 + gLpg * 250 + gSpec * 220 + fee) / 1000)
       (level := .state) (statute := s!"KRS 138.220; KRS 138.228; {g.year}")]

-- snippet 3e2d6145
-- USC-TX-3e2d6145 | Tex. Tax Code § 152.0412
def r_3e2d6145 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVehicleSpvTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let actual := pos (TaxKernel.K.«privatePartyVehiclePrice».int o)
    let spv := pos (TaxKernel.K.«standardPresumptiveValue».int o)
    let taxBase := max actual (spv * 80 / 100)
    [charge .salesTax s!"Texas motor vehicle standard presumptive value tax" taxBase id
       (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 152.0412; {g.year}")]

-- snippet 3f54e13d
-- USC-TX-3f54e13d | Tex. Tax Code §§ 183.021, 183.0212
def r_3f54e13d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMixedBeverageGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas mixed beverage gross receipts tax" (pos (TaxKernel.K.«grossReceipts».int o)) id
       (fun x => x * 670 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 183.021, 183.0212; {g.year}")]

-- snippet 406aac44
-- USC-TX-406aac44 | Tex. Tax Code §§ 201.051, 201.052, 201.057
def r_406aac44 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txGasProductionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let redBp := min (pos (TaxKernel.K.«highCostReductionBp».int o)) 750
    [charge .excise s!"Texas natural gas production tax" (pos (TaxKernel.K.«gasProductionValue».int o)) id
       (fun x => x * (750 - redBp) / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 201.051, 201.052, 201.057; {g.year}")]

-- snippet 41400058
-- USC-CO-41400058 | Colo. Rev. Stat. §§ 39-26-106, 39-26-202
def r_41400058 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSalesUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Colorado state sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => x * 290 / 10000)
       (level := .state) (statute := s!"Colo. Rev. Stat. §§ 39-26-106(1)(a)(II), 39-26-202(1)(b); {g.year}")]

-- snippet 41cb83f6
-- USC-VT-41cb83f6 | 32 V.S.A. § 9771
def r_41cb83f6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtSalesUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont sales and use tax" (pos (TaxKernel.K.«taxablePurchases».int o)) id
       (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 9771; {g.year}")]

-- snippet 45ef5b33
-- USC-US-CNTY-45ef5b33 | Cook County, IL Code §§ 74-106(6), 74-106(13)
def r_45ef5b33 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookForeclosureTaxDeedExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«foreclosureOrTaxDeed».bool o
    [charge .transactions s!"Cook County foreclosure and tax deed transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code §§ 74-106(6), 74-106(13); {g.year}")]

-- snippet 478b92cc
-- USC-ND-478b92cc | N.D.C.C. § 57-02-08.1
def r_478b92cc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndSeniorHomesteadCreditNet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let qualifies := TaxKernel.K.«age».int o >= 65 || TaxKernel.K.«disabled».bool o
    let income := pos (TaxKernel.K.«income».int o)
    let taxableVal := pos (TaxKernel.K.«taxableValue».int o)
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    let due :=
      if TaxKernel.K.«homeowner».bool o then
        let red :=
          if !qualifies || income > 70000 then 0
          else if income <= 40000 then min taxableVal 9000
          else min (taxableVal * 5000 / 10000) 4500
        max (taxableVal - red) 0 * localRateBp / 10000
      else
        let rent := pos (TaxKernel.K.«annualRent».int o)
        let refund := if !qualifies || income > 70000 then 0 else min (max (rent * 2000 / 10000 - income * 400 / 10000) 0) 600
        max (pos (TaxKernel.K.«taxBeforeCredits».int o) - refund) 0
    [charge .propertyRecurrent s!"North Dakota property tax after senior homestead credit" taxableVal id
       (fun _ => due)
       (level := .local) (statute := s!"N.D.C.C. § 57-02-08.1; {g.year}")]

-- snippet 4960acca
-- USC-AK-4960acca | Juneau CBJ FY26 Budget; CBJ Code 69.05
def r_4960acca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«akJuneauSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alaska Juneau local sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => x * 500 / 10000)
       (level := .local) (statute := s!"Juneau CBJ FY26 Budget; CBJ Code 69.05; {g.year}")]

-- snippet 4afe850f
-- USC-US-CNTY-4afe850f | Cook County, IL Code § 74-111(a)
def r_4afe850f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookUnfiledDeclarationPenalty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let triggered := TaxKernel.K.«unfiledDeclaration».bool o || TaxKernel.K.«falsifiedDeclaration».bool o
    let fine := min (pos (TaxKernel.K.«fineAmount».int o)) 1000
    [charge .other s!"Cook County unfiled transfer declaration penalty" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if !triggered || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100 + fine)
       (level := .local) (statute := s!"Cook County, IL Code § 74-111(a); {g.year}")]

-- snippet 4c672a4c
-- USC-DC-4c672a4c | D.C. Code § 42-1103(a)(3)(A)-(B), (a-4)
def r_4c672a4c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcSecurityInstrumentTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netDebt := max (pos (TaxKernel.K.«securityInstrumentDebt».int o) - pos (TaxKernel.K.«priorRecordedDebt».int o)) 0
    [charge .transactions s!"District of Columbia security interest recordation tax" netDebt id
       (fun x =>
         if TaxKernel.K.«exemptResidentialMortgage».bool o then 0
         else x * (if TaxKernel.K.«isResidentialClass1».bool o && x < 400000 then 110 else 145) / 10000)
       (level := .state) (statute := s!"D.C. Code § 42-1103(a)(3)(A)-(B), (a-4); {g.year}")]

-- snippet 4d147ba2
-- USC-TX-4d147ba2 | Tex. Transp. Code § 502.360
def r_4d147ba2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txEvRegistrationFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := max (pos (TaxKernel.K.«vehicles@count».int o)) (if TaxKernel.K.«electricVehicle».bool o then 1 else 0)
    [charge .other s!"Texas electric vehicle registration fee" cnt id
       (fun x => if TaxKernel.K.«hybrid».bool o || !TaxKernel.K.«electricVehicle».bool o then 0 else x * (if TaxKernel.K.«newVehicle».bool o then 400 else 200))
       (level := .state) (statute := s!"Tex. Transp. Code § 502.360; {g.year}")]

-- snippet 4f5c91f8
-- USC-AR-4f5c91f8 | Ark. Code §§ 26-58-111(5), 26-58-201
def r_4f5c91f8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arNaturalGasSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«marginalOrHighCostWell».bool o then 125
      else if TaxKernel.K.«newDiscoveryWell».bool o then 150
      else 500
    [charge .excise s!"Arkansas natural gas severance tax" (pos (TaxKernel.K.«marketValue».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"Ark. Code §§ 26-58-111(5), 26-58-201; {g.year}")]

-- snippet 4fa07d9b
-- USC-TX-4fa07d9b | Tex. Tax Code §§ 321.203, 323.203; 34 TAC § 3.334
def r_4fa07d9b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalSalesSourcing» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp :=
      if TaxKernel.K.«texasSeller».bool o then min (pos (TaxKernel.K.«originRateBp».int o)) 200
      else if TaxKernel.K.«singleLocalRate».bool o then 175
      else min (pos (TaxKernel.K.«destRateBp».int o)) 200
    [charge .salesTax s!"Texas local sales tax sourcing" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 321.203, 323.203; 34 TAC § 3.334; {g.year}")]

-- snippet 4fcb64c1
-- USC-DC-4fcb64c1 | D.C. Code § 47-2002(a)
def r_4fcb64c1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcGeneralSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let octOrLater := TaxKernel.K.«onOrAfterOct1».bool o
    -- D.C. Code § 47-2002(a) (current text): "6.0% before October 1, 2027, and 7.0% beginning on October 1, 2027"
    -- (A9 law fix 2026-12-11: was 6.5 % from 1 Oct 2025 and 7 % from 1 Oct 2026)
    let rateBp :=
      if g.year >= 2028 || (g.year == 2027 && octOrLater) then 700 else 600
    [charge .salesTax s!"District of Columbia general sales tax" (pos (TaxKernel.K.«retailSales».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-2002(a); {g.year}")]

-- snippet 4ff2b69b
-- USC-TX-4ff2b69b | Tex. Tax Code §§ 191.082, 191.083
def r_4ff2b69b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txOilWellServiceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas oil well service occupation tax" (pos (TaxKernel.K.«oilWellServiceReceipts».int o)) id
       (fun x => x * 242 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 191.082, 191.083; {g.year}")]

-- snippet 513633e9
-- USC-MN-513633e9 | Minn. Stat. § 295.81
def r_513633e9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnCannabisGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«cannabisSales».int o)
    let exempt := TaxKernel.K.«isMedical».bool o || TaxKernel.K.«isTribalLand».bool o || (TaxKernel.K.«isPersonalImport».bool o && sales <= 100)
    [charge .excise s!"Minnesota cannabis gross receipts tax" sales id
       (fun x => if exempt then 0 else x * 1500 / 10000)
       (level := .state) (statute := s!"Minn. Stat. § 295.81 subds. 2-4 (1Sp2025 c 13 art 3 s 3); {g.year}")]

-- snippet 52d24cd2
-- USC-DC-52d24cd2 | D.C. Code § 36-621.15(a)(2)
def r_52d24cd2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcSportsWagering» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cls := TaxKernel.K.«operatorClassCode».int o
    let rateBp :=
      if TaxKernel.K.«isClassC».bool o || cls == 3 then 3000
      else if TaxKernel.K.«isClassB».bool o || cls == 2 then 1000
      else 2000
    [charge .excise s!"District of Columbia sports wagering gross revenue tax" (pos (TaxKernel.K.«sportsWageringGrossRevenue».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 36-621.15(a)(2); {g.year}")]

-- snippet 540f072a
-- USC-ND-540f072a | N.D.C.C. Ch. 57-39.6
def r_540f072a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAlcoholGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota alcoholic beverage gross receipts tax" (pos (TaxKernel.K.«alcoholSales».int o)) id
       (fun x => x * 700 / 10000)
       (level := .state) (statute := s!"N.D.C.C. § 57-39.6-02; {g.year}")]

-- snippet 546fcde0
-- USC-ME-546fcde0 | 36 M.R.S. ch. 111 (§§ 1481-1491), ch. 112 (§§ 1501-1506)
def r_546fcde0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meVehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let yrRaw := TaxKernel.K.«vehicleAgeYears».int o
    let yr := if yrRaw <= 1 then 1 else yrRaw
    let tenthMills :=
      if yr == 1 then 240
      else if yr == 2 then 175
      else if yr == 3 then 135
      else if yr == 4 then 100
      else if yr == 5 then 65
      else 40
    let due := if msrp == 0 then 0 else max 5 (msrp * tenthMills / 10000)
    [charge .excise s!"Maine motor vehicle excise tax" msrp id (fun _ => due)
       (level := .local) (statute := s!"36 M.R.S. § 1482(1)(C); {g.year}")]

-- snippet 54a03e94
-- USC-VT-54a03e94 | 32 V.S.A. § 9701
def r_54a03e94 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtRetailAlcoholSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Vermont retail alcoholic beverage sales tax" (pos (TaxKernel.K.«alcoholRetailPurchases».int o)) id
       (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 9701; {g.year}")]

-- snippet 54d2b25b
-- USC-TN-54d2b25b | Tenn. Code Ann. § 67-4-1402(a)
def r_54d2b25b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnLocalLodgingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee local lodging occupancy tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id
       (fun x => x * min (pos (TaxKernel.K.«rateBp».int o)) 400 / 10000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-4-1402(a); {g.year}")]

-- snippet 55a51ef7
-- USC-US-ST-55a51ef7 | N.Y. Tax Law §§ 1101(b)(8)(iv), 1105, 1131(1)
def r_55a51ef7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyRemoteSellerNexus» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«nyRemoteSales».int o)
    let txns := pos (TaxKernel.K.«nyTransactions».int o)
    let hasNexus := sales > 500000 && txns > 100
    let base := if TaxKernel.K.«taxableSales».has o then pos (TaxKernel.K.«taxableSales».int o) else sales
    [charge .salesTax s!"New York remote-seller sales tax" base id
       (fun x => if hasNexus then bpOf x 400 else 0)
       (level := .state) (statute := s!"N.Y. Tax Law §§ 1101(b)(8)(iv), 1105, 1131(1); {g.year}")]

-- snippet 563b8730
-- USC-TX-563b8730 | Tex. Tax Code § 151.351
def r_563b8730 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txDataProcessingService» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas data processing sales tax" (pos (TaxKernel.K.«price».int o))
       (fun x => x * 8000 / 10000) (fun x => x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.351; {g.year}")]

-- snippet 56625a42
-- USC-TX-56625a42 | Tex. Tax Code § 151.302
def r_56625a42 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSaleForResale» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas sale for resale sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«validResaleCert».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.302; {g.year}")]

-- snippet 56f4cdf1
-- USC-TX-56f4cdf1 | Tex. Tax Code §§ 162.351, 162.353
def r_56f4cdf1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txNaturalGasFuelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas CNG and LNG motor fuel tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 15 / 100)
       (level := .state) (statute := s!"Tex. Tax Code §§ 162.351, 162.353; {g.year}")]

-- snippet 57b31b4f
-- USC-US-CNTY-57b31b4f | San Mateo County, CA Ord. Code § 2909; Cal. Rev. & Tax. Code § 11911
def r_57b31b4f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caSanMateoTransferTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := pos (TaxKernel.K.«transferConsideration».int o - TaxKernel.K.«continuingLiens».int o)
    [charge .transactions s!"San Mateo County real property transfer tax" netVal id
       (fun x => if x <= 100 then 0 else ((x + 499) / 500) * 55 / 100)
       (level := .local) (statute := s!"San Mateo County Ord. Code § 2909; Cal. Rev. & Tax. Code § 11911; {g.year}")]

-- snippet 581fadc9
-- USC-US-CNTY-581fadc9 | Wake County, NC FY2027 Budget p. 96
def r_581fadc9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeShortTermLeaseAlt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let shortTerm := !TaxKernel.K.«leaseDays».has o || TaxKernel.K.«leaseDays».int o < 365
    [charge .salesTax s!"Wake County short-term vehicle lease tax" (pos (TaxKernel.K.«shortTermVehicleLeaseReceipts».int o)) id
       (fun x => if shortTerm then bpOf x 150 else 0)
       (level := .local) (statute := s!"Wake County FY2027 Budget p. 96; {g.year}")]

-- snippet 590a8211
-- USC-ND-590a8211 | N.D.C.C. Ch. 57-40.2
def r_590a8211 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndWatercraftUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"North Dakota watercraft use tax" (pos (TaxKernel.K.«watercraftPrice».int o)) id
       (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.2-02.1(1); {g.year}")]

-- snippet 5a1f6a56
-- USC-TN-5a1f6a56 | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-801(a)(1)
def r_5a1f6a56 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnUtilityProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee public utility property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => v * 5500 / 10000) (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-801(a)(1); {g.year}")]

-- snippet 5c833bed
-- USC-TX-5c833bed | Tex. Health & Safety Code §§ 361.138, 771.071, 771.0711
def r_5c833bed (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txBatteryAnd911Fees» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let smallBat := pos (TaxKernel.K.«smallBatteries».int o)
    let stdBat := pos (TaxKernel.K.«leadAcidBatteries».int o)
    let wireless := pos (TaxKernel.K.«wirelessLineMonths».int o)
    let wireline := pos (TaxKernel.K.«wirelineMonths».int o)
    [charge .excise s!"Texas battery and 911 emergency service fees" (smallBat + stdBat + wireless + wireline) id
       (fun _ => smallBat * 2 + stdBat * 3 + (wireless + wireline) * 50 / 100)
       (level := .state) (statute := s!"Tex. Health & Safety Code §§ 361.138, 771.071, 771.0711; {g.year}")]

-- snippet 5e066147
-- USC-TX-5e066147 | Tex. Tax Code § 151.325; 47 U.S.C. § 151 note
def r_5e066147 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txInternetAccessService» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas internet access sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«internetAccess».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.325; 47 U.S.C. § 151 note; {g.year}")]

-- snippet 634a4bcc
-- USC-TX-634a4bcc | Tex. Tax Code § 152.0215
def r_634a4bcc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txTerpDieselSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wt := pos (TaxKernel.K.«dieselTruckWeightLbs».int o)
    let yr := pos (TaxKernel.K.«modelYear».int o)
    [charge .excise s!"Texas emissions reduction plan diesel surcharge" (pos (TaxKernel.K.«vehiclePurchasePrice».int o)) id
       (fun x =>
         if wt <= 14000 then 0
         else if yr > 0 && yr <= 1996 then x * 250 / 10000
         else x * 100 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 152.0215; {g.year}")]

-- snippet 654c4422
-- USC-US-CNTY-654c4422 | Cook County, IL Code § 74-106(4)
def r_654c4422 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookCorrectiveDeedExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«correctiveDeedNoConsideration».bool o
    [charge .transactions s!"Cook County corrective deed transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-106(4); {g.year}")]

-- snippet 66740b7b
-- USC-TX-66740b7b | Tex. Tax Code §§ 351.003, 352.003; Tex. Loc. Gov't Code Ch. 334
def r_66740b7b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalHotelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cityCap := if TaxKernel.K.«selectHigherCapCity».bool o then 900 else 700
    let rateBp := min (pos (TaxKernel.K.«cityRateBp».int o)) cityCap + min (pos (TaxKernel.K.«countyRateBp».int o)) 700 + min (pos (TaxKernel.K.«venueRateBp».int o)) 200
    [charge .salesTax s!"Texas local hotel occupancy tax" (pos (TaxKernel.K.«roomReceipts».int o)) id
       (fun x => if TaxKernel.K.«permanentResident30Days».bool o then 0 else x * rateBp / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 351.003, 352.003; Tex. Loc. Gov't Code Ch. 334; {g.year}")]

-- snippet 6c7092b1
-- USC-CO-6c7092b1 | Colo. Rev. Stat. § 39-26-704
def r_6c7092b1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coFoodEnergyExemptSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let totalSales := pos (TaxKernel.K.«sales@amount».int o)
    let exemptAmt := pos (TaxKernel.K.«exemptFoodAndEnergy».int o)
    let taxable := if TaxKernel.K.«isFoodForHome».bool o || TaxKernel.K.«isResidentialEnergy».bool o then 0 else max (totalSales - exemptAmt) 0
    [charge .salesTax s!"Colorado sales tax after food and energy exemption" taxable id
       (fun x => x * 290 / 10000)
       (level := .state) (statute := s!"Colo. Rev. Stat. §§ 39-26-707(1)(e), 39-26-715(1)(a)(II), (2)(c); {g.year}")]

-- snippet 6c9e2fef
-- USC-TX-6c9e2fef | Tex. Tax Code §§ 151.309, 151.310
def r_6c9e2fef (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txExemptOrgPurchase» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas exempt organization purchase sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«exemptBuyer».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.309, 151.310; {g.year}")]

-- snippet 6cf230b9
-- USC-TX-6cf230b9 | Tex. Tax Code § 11.22
def r_6cf230b9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txDisabledVeteranPartial» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas partial disabled veteran property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         let rating := pos (TaxKernel.K.«vaDisabilityPct».int o)
         let ex :=
           if rating >= 70 || (rating >= 10 && pos (TaxKernel.K.«age».int o) >= 65) then 12000
           else if rating >= 50 then 10000
           else if rating >= 30 then 7500
           else if rating >= 10 then 5000
           else 0
         max (x - ex) 0)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.22; {g.year}")]

-- snippet 6e7fa276
-- USC-DC-6e7fa276 | D.C. Code § 47-1805.02b
def r_6e7fa276 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcCombinedFinnigan» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nexusRec := pos (TaxKernel.K.«nexusDcReceipts».int o)
    let nonNexusRec := pos (TaxKernel.K.«nonNexusMemberReceipts».int o)
    let totalRec := pos (TaxKernel.K.«everywhereReceipts».int o)
    let dcNum := if g.year == 2025 then nexusRec else nexusRec + nonNexusRec
    [charge .cit s!"District of Columbia combined group apportioned franchise tax" (pos (TaxKernel.K.«combinedTaxableIncome».int o)) id
       (fun x =>
         if totalRec <= 0 then 0
         else (x * (min dcNum totalRec) / totalRec) * 825 / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-1805.02b; {g.year}")]

-- snippet 6f6f7ee7
-- USC-KY-6f6f7ee7 | KRS 132.810; Ky. Const. § 170
def r_6f6f7ee7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyHomesteadProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := if TaxKernel.K.«age».int o >= 65 || TaxKernel.K.«disabled».bool o then 49100 else 0
    let taxable := pos (pos (TaxKernel.K.«assessedValue».int o) - exempt)
    let rateBp := pos (TaxKernel.K.«rateBp».int o)
    if taxable == 0 || rateBp == 0 then [] else
    [charge .propertyRecurrent s!"Kentucky homestead property tax" taxable id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"KRS 132.810; Ky. Const. § 170; {g.year}")]

-- snippet 70287530
-- USC-US-CNTY-70287530 | Cook County, IL Code §§ 74-101, 74-102(b)
def r_70287530 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookLeaseTrustTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let covered := TaxKernel.K.«isLandTrustBeneficialInterest».bool o || TaxKernel.K.«groundLeaseYearsWithRenewals».int o >= 30
    [charge .transactions s!"Cook County land trust and long-term lease transfer tax" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if !covered || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code §§ 74-101, 74-102(b); {g.year}")]

-- snippet 735adc7b
-- USC-ND-735adc7b | N.D.C.C. Ch. 57-43.2
def r_735adc7b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndSpecialFuelsExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hwy := pos (TaxKernel.K.«dieselGallons».int o)
    let nonHwy := pos (TaxKernel.K.«nonHighwayGallons».int o)
    let lpgVal := pos (TaxKernel.K.«nonHighwayLpgValue».int o)
    [charge .excise s!"North Dakota special fuels excise tax" (hwy + nonHwy + lpgVal) id
       (fun _ => (hwy * 23 + nonHwy * 4) / 100 + lpgVal * 200 / 10000)
       (level := .state) (statute := s!"N.D.C.C. Ch. 57-43.2; {g.year}")]

-- snippet 739ed285
-- USC-TN-739ed285 | Tenn. Code Ann. § 67-6-501
def r_739ed285 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnRemoteSeller» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee remote seller sales tax" (pos (TaxKernel.K.«sales@amount».int o)) id
       (fun x => if x > 100000 then x * 700 / 10000 else 0)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-6-501; {g.year}")]

-- snippet 7553a9c5
-- USC-TX-7553a9c5 | Tex. Tax Code § 151.0595
def r_7553a9c5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txRemoteSellerSingleLocalUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas remote seller single local use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«remoteSellerSingleLocalRate».bool o then x * 175 / 10000 else x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 151.0595; {g.year}")]

-- snippet 75acfb65
-- USC-WY-75acfb65 | W.S. 39-16-104(a)-(b) (2025); W.S. 39-15-103(a)(i)(A), 39-15-104(a)-(b) (2026)
def r_75acfb65 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyStateUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cite := if g.year == 2025 then "W.S. 39-16-104(a)-(b)" else "W.S. 39-15-103(a)(i)(A), 39-15-104(a)-(b)"
    [charge .salesTax s!"Wyoming state use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => max (x * 400 / 10000 - pos (TaxKernel.K.«otherStateSalesTaxPaid».int o)) 0)
       (level := .state) (statute := s!"{cite}; {g.year}")]

-- snippet 7690602f
-- USC-TX-7690602f | Tex. Tax Code §§ 155.021, 155.0211
def r_7690602f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txTobaccoProductsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ozUnits := max (pos (TaxKernel.K.«tobaccoOunces».int o)) (pos (TaxKernel.K.«tobaccoCans».int o))
    let smallCigars := pos (TaxKernel.K.«smallCigars».int o)
    let largeCigars := pos (TaxKernel.K.«largeCigars».int o)
    [charge .excise s!"Texas cigars and tobacco products excise tax" (ozUnits + smallCigars + largeCigars) id
       (fun _ => (ozUnits * 122 + smallCigars / 10 + largeCigars * 15 / 10) / 100)
       (level := .state) (statute := s!"Tex. Tax Code §§ 155.021, 155.0211; {g.year}")]

-- snippet 7b764bdc
-- USC-KS-7b764bdc | K.S.A. 79-32,110(c)(1)-(2)
def r_7b764bdc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksCorporateIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kansas corporate income tax" (pos (TaxKernel.K.«ksTaxableIncome».int o)) id
       (fun x => x * 400 / 10000 + max (x - 50000) 0 * 300 / 10000)
       (level := .state) (statute := s!"K.S.A. 79-32,110(c)(1)-(2); {g.year}")]

-- snippet 7c217ad1
-- USC-TX-7c217ad1 | Tex. Tax Code § 151.0101
def r_7c217ad1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txTaxableService» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas enumerated service sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«enumeratedService».bool o then x * 625 / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.0101; {g.year}")]

-- snippet 7c32c3cf
-- USC-TX-7c32c3cf | Tex. Tax Code §§ 11.251, 11.253
def r_7c32c3cf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txFreeportProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas freeport and goods-in-transit property tax" (pos (TaxKernel.K.«inventoryValue».int o))
       (fun x => if (TaxKernel.K.«freeportQualified».bool o || TaxKernel.K.«goodsInTransitQualified».bool o) && !(TaxKernel.K.«localUnitOptOut».bool o) then 0 else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 11.251, 11.253; {g.year}")]

-- snippet 7d345b9d
-- USC-TX-7d345b9d | Tex. Tax Code §§ 23.51-23.59, 23.71-23.79
def r_7d345b9d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txAgProductivityProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas 1-d-1 agricultural productivity property tax" (pos (TaxKernel.K.«marketValue».int o))
       (fun x => if TaxKernel.K.«qualified1d1».bool o then pos (TaxKernel.K.«productivityValue».int o) else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 23.51-23.59, 23.71-23.79; {g.year}")]

-- snippet 7d6cf984
-- USC-US-CNTY-7d6cf984 | Wake County, NC FY2027 Budget p. 95; N.C. Gen. Stat. ch. 105, art. 39
def r_7d6cf984 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeArt39SalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County Article 39 sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id
       (fun x => bpOf x 100)
       (level := .local) (statute := s!"Wake County FY2027 Budget p. 95; N.C. Gen. Stat. ch. 105, art. 39; {g.year}")]

-- snippet 7e3dba9c
-- USC-CO-7e3dba9c | Colo. Rev. Stat. § 42-3-107
def r_7e3dba9c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSpecificOwnershipTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let age := pos (TaxKernel.K.«vehicleAge».int o)
    let taxableValue := msrp * 8500 / 10000
    let tax :=
      if age <= 1 then taxableValue * 210 / 10000
      else if age == 2 then taxableValue * 150 / 10000
      else if age == 3 then taxableValue * 120 / 10000
      else if age == 4 then taxableValue * 90 / 10000
      else if age <= 9 then taxableValue * 45 / 10000
      else 3
    [charge .excise s!"Colorado vehicle specific ownership tax" taxableValue id
       (fun _ => tax)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 42-3-107(9)(a), (10)(a); {g.year}")]

-- snippet 80634db8
-- USC-TX-80634db8 | Tex. Tax Code §§ 202.051, 202.052
def r_80634db8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txOilProductionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let bbls := pos (TaxKernel.K.«barrels».int o)
    [charge .excise s!"Texas oil production severance tax" (pos (TaxKernel.K.«oilProductionValue».int o)) id
       (fun x => if TaxKernel.K.«enhancedRecovery».bool o then max (x * 230 / 10000) (bbls * 23 / 1000) else max (x * 460 / 10000) (bbls * 46 / 1000))
       (level := .state) (statute := s!"Tex. Tax Code §§ 202.051, 202.052; {g.year}")]

-- snippet 8284cbec
-- USC-VT-8284cbec | 32 V.S.A. § 9773
def r_8284cbec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtUseTaxTable» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let agi := pos (TaxKernel.K.«agi».int o)
    let under1000 := pos (TaxKernel.K.«untaxedPurchasesUnder1000».int o)
    let over1000 := pos (TaxKernel.K.«untaxedPurchases1000OrMore».int o)
    let tableAmt :=
      if agi <= 20000 then 0
      else if agi <= 30000 then 10
      else if agi <= 40000 then 15
      else if agi <= 50000 then 20
      else if agi <= 60000 then 25
      else if agi <= 70000 then 30
      else if agi <= 80000 then 35
      else if agi <= 90000 then 40
      else if agi <= 100000 then 45
      else min (agi * 5 / 10000) 150
    let smallTax := if TaxKernel.K.«useExactMethod».bool o then under1000 * 600 / 10000 else (if under1000 > 0 || TaxKernel.K.«electTable».bool o then tableAmt else 0)
    [charge .salesTax s!"Vermont individual use tax" (under1000 + over1000 + agi) id
       (fun _ => smallTax + over1000 * 600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 9773; {g.year}")]

-- snippet 82dd282b
-- USC-TX-82dd282b | Tex. Tax Code § 151.0595
def r_82dd282b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSingleLocalUseRate» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas remote seller single local use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«singleLocalRateElection».bool o then x * 175 / 10000 else x * pos (TaxKernel.K.«destLocalRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 151.0595; {g.year}")]

-- snippet 834a2088
-- USC-DC-834a2088 | D.C. Code §§ 47-1807.14, 47-1808.14
def r_834a2088 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcSmallRetailerCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«retailGrossReceipts».int o)
    let threshRaw := TaxKernel.K.«receiptsThreshold».int o
    let thresh := if threshRaw > 0 then threshRaw else 3000000
    let capRaw := TaxKernel.K.«maxCredit».int o
    let cap := if capRaw > 0 then capRaw else 10000
    let propTax := pos (TaxKernel.K.«propertyTaxPaid».int o)
    let rent := pos (TaxKernel.K.«commercialRent».int o)
    let rawCred := if propTax > 0 then propTax else rent * 1000 / 10000
    let credit := if receipts < thresh && !TaxKernel.K.«disqualified».bool o then min rawCred cap else 0
    [charge .cit s!"District of Columbia franchise tax after small retailer credit" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x => max (x * 825 / 10000 - credit) 0)
       (level := .state) (statute := s!"D.C. Code §§ 47-1807.14, 47-1808.14; {g.year}")]

-- snippet 84fad157
-- USC-US-CNTY-84fad157 | Wake County, NC FY2027 Budget p. 96; N.C. Gen. Stat. § 105-228.30
def r_84fad157 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeDeedExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Wake County real property transfer excise tax" (pos (TaxKernel.K.«deedValuation».int o)) id
       (fun x => if x <= 0 then 0 else (x + 499) / 500)
       (level := .local) (statute := s!"Wake County FY2027 Budget p. 96; N.C. Gen. Stat. § 105-228.30; {g.year}")]

-- snippet 86665f97
-- USC-TX-86665f97 | Tex. Tax Code Ch. 327
def r_86665f97 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txStreetMaintenanceSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let ratePer100k := if TaxKernel.K.«eighthPercentRate».bool o then 125 else 250
    let roomPer100k := max (2000 - pos (TaxKernel.K.«otherLocalRatePer100k».int o)) 0
    let effPer100k := min ratePer100k roomPer100k
    [charge .salesTax s!"Texas municipal street maintenance sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * effPer100k / 100000)
       (level := .local) (statute := s!"Tex. Tax Code Ch. 327; {g.year}")]

-- snippet 87054fc3
-- USC-TN-87054fc3 | Tenn. Code Ann. § 67-6-393
def r_87054fc3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnBackToSchoolHoliday» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Tennessee back-to-school sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«holiday».bool o && ((TaxKernel.K.«isComputer».bool o && x <= 1500) || (!TaxKernel.K.«isComputer».bool o && x <= 100)) then 0 else x * 700 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-6-393; {g.year}")]

-- snippet 87659a12
-- USC-VT-87659a12 | 32 V.S.A. Ch. 124 (§ 3757(a))
def r_87659a12 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtLandUseChangeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fmv := if TaxKernel.K.«exemptTransfer».bool o then 0 else pos (TaxKernel.K.«developedFairMarketValue».int o)
    [charge .transactions s!"Vermont land use change tax" fmv id (fun x => x * 1000 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 3757(a); {g.year}")]

-- snippet 888cd4d1
-- USC-HI-888cd4d1 | HRS Ch. 243
def r_888cd4d1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiLiquidFuelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gasGal := pos (TaxKernel.K.«gasAndHighwayDieselGallons».int o)
    let nonHwyGal := pos (TaxKernel.K.«nonHwyDieselAviationGallons».int o)
    let naphthaGal := pos (TaxKernel.K.«naphthaGallons».int o)
    let petBbl := pos (TaxKernel.K.«petroleumBarrels».int o)
    let fossilMmbtu := pos (TaxKernel.K.«fossilMmbtu».int o)
    let due := gasGal * 16 / 100 + nonHwyGal * 1 / 100 + naphthaGal * 2 / 100 + petBbl * 105 / 100 + fossilMmbtu * 19 / 100
    [charge .excise s!"Hawaii state liquid fuel tax" (gasGal + nonHwyGal + naphthaGal + petBbl + fossilMmbtu) id
       (fun _ => due)
       (level := .state) (statute := s!"HRS §§ 243-3.5, 243-4; {g.year}")]

-- snippet 88d7cec0
-- USC-US-ST-88d7cec0 | Cal. Rev. & Tax. Code § 6406
def r_88d7cec0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caUseTaxCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let paid := pos (TaxKernel.K.«outOfStateSalesTaxPaid».int o)
    [charge .salesTax s!"California use tax after out-of-state credit" (pos (TaxKernel.K.«purchasePrice».int o)) id
       (fun x => max (bpOf x 725 - paid) 0)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6406; {g.year}")]

-- snippet 88ee2948
-- USC-TX-88ee2948 | Tex. Tax Code § 11.26; Tex. Const. art. VIII, § 1-b(d)
def r_88ee2948 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSchoolTaxCeiling» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas school district ceiling property tax" (pos (TaxKernel.K.«propertyValue».int o)) id
       (fun x =>
         let unCapped := x * pos (TaxKernel.K.«isdRateBp».int o) / 10000
         if TaxKernel.K.«homestead».bool o && (pos (TaxKernel.K.«age».int o) >= 65 || TaxKernel.K.«disabled».bool o) && pos (TaxKernel.K.«priorIsdTaxCeiling».int o) > 0 then
           min unCapped (pos (TaxKernel.K.«priorIsdTaxCeiling».int o))
         else unCapped)
       (level := .local) (statute := s!"Tex. Tax Code § 11.26; {g.year}")]

-- snippet 8abf477a
-- USC-AR-8abf477a | Ark. Code §§ 26-52-317(d)(2), 26-53-145(d)(2)
def r_8abf477a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arLocalFoodSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arkansas local food sales tax" (pos (TaxKernel.K.«grocerySales».int o)) id
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Ark. Code §§ 26-52-317(d)(2), 26-53-145(d)(2); {g.year}")]

-- snippet 8b270b1d
-- USC-ID-8b270b1d | Idaho Code § 67-4718
def r_8b270b1d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idTravelConvention» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«stayDays».int o > 30 || TaxKernel.K.«over30Days».bool o then [] else
    [charge .excise s!"Idaho travel and convention lodging tax" (pos (TaxKernel.K.«lodgingSpend».int o)) id (fun x => x * 200 / 10000)
       (level := .state) (statute := s!"Idaho Code § 67-4718; {g.year}")]

-- snippet 8bf2061c
-- USC-US-CNTY-8bf2061c | Cook County, IL Code § 74-106(2)
def r_8bf2061c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookGovCharitableExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«charitableTransferee».bool o || TaxKernel.K.«governmentParty».bool o
    [charge .transactions s!"Cook County charitable or governmental transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-106(2); {g.year}")]

-- snippet 8c318a79
-- USC-NE-8c318a79 | Neb. Rev. Stat. § 76-901
def r_8c318a79 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neDocumentaryStamp» with
  | none => []
  | some o =>
    if g.year != 2026 || TaxKernel.K.«beforeJul18_2026».bool o then [] else
    [charge .transactions s!"Nebraska documentary stamp tax" (pos (TaxKernel.K.«realEstateTransfer».int o)) id (fun x => ((x + 999) / 1000) * 332 / 100)
       (level := .state) (statute := s!"Neb. Rev. Stat. § 76-901; NE DOR PAD Documentary Stamp Tax; {g.year}")]

-- snippet 8cf5f7f0
-- USC-TX-8cf5f7f0 | Tex. Tax Code §§ 151.423, 151.424
def r_8cf5f7f0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVendorSalesRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas net sales tax after vendor discount" (pos (TaxKernel.K.«salesTaxCollected».int o)) id
       (fun x =>
         let discBp := (if TaxKernel.K.«timelyFiled».bool o then 50 else 0) + (if TaxKernel.K.«prepaid».bool o then 125 else 0)
         max (x - x * discBp / 10000) 0)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.423, 151.424; {g.year}")]

-- snippet 8d402464
-- USC-TX-8d402464 | Tex. Tax Code § 23.23; Tex. Const. art. VIII, § 1(i)
def r_8d402464 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txHomesteadAppraisalCap» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas homestead capped-appraisal property tax" (pos (TaxKernel.K.«marketValue».int o))
       (fun x =>
         if TaxKernel.K.«homestead».bool o && pos (TaxKernel.K.«priorAppraisedValue».int o) > 0 then
           min x (pos (TaxKernel.K.«priorAppraisedValue».int o) * 110 / 100 + pos (TaxKernel.K.«newImprovements».int o))
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 23.23; {g.year}")]

-- snippet 8e03b941
-- USC-TX-8e03b941 | Tex. Tax Code § 151.326
def r_8e03b941 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txBackToSchoolHoliday» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas back-to-school sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«holiday».bool o && TaxKernel.K.«qualifyingItem».bool o && x < 100 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.326; {g.year}")]

-- snippet 8e6a51de
-- USC-TN-8e6a51de | Tenn. Const. art. II, § 28; Tenn. Code Ann. § 67-5-901(a)(3)
def r_8e6a51de (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnHouseholdPersonalty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee household tangible personal property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => max (v - (if TaxKernel.K.«married».bool o then 15000 else 7500)) 0 * 500 / 10000)
       (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-901(a)(3); {g.year}")]

-- snippet 8f065dfc
-- USC-US-ST-8f065dfc | Tex. Tax Code §§ 171.1011, 171.106
def r_8f065dfc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMultistateFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let txRec := pos (TaxKernel.K.«texasReceipts».int o)
    let allRec := pos (TaxKernel.K.«everywhereReceipts».int o)
    let totRev := pos (TaxKernel.K.«totalRevenue».int o)
    let noTaxDue := if g.year <= 2025 then 2470000 else 2650000
    let margin := if TaxKernel.K.«taxableMargin».has o then pos (TaxKernel.K.«taxableMargin».int o) else totRev * 70 / 100
    let nexusOk := txRec >= 500000 && totRev > noTaxDue && allRec > 0
    let apportioned := if nexusOk then margin * txRec / allRec else 0
    let taxDue := if TaxKernel.K.«retailOrWholesale».bool o then apportioned * 375 / 100000 else bpOf apportioned 75
    [charge .cit s!"Texas multistate franchise tax" apportioned id (fun _ => taxDue)
       (level := .state) (statute := s!"Tex. Tax Code §§ 171.1011, 171.106; {g.year}")]

-- snippet 9108a43a
-- USC-TX-9108a43a | Tex. Tax Code § 11.13(n)
def r_9108a43a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalHomesteadPct» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local percentage homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         if TaxKernel.K.«homestead».bool o then
           let pct := min (pos (TaxKernel.K.«localHomesteadPct».int o)) 20
           let ex := if pct > 0 then max (x * pct / 100) 5000 else 0
           max (x - ex) 0
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(n); {g.year}")]

-- snippet 910ad5e4
-- USC-AR-910ad5e4 | DFA Miscellaneous Tax Descriptions
def r_910ad5e4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arTireFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let newT := pos (TaxKernel.K.«newTires».int o)
    let usedT := pos (TaxKernel.K.«usedImportedTires».int o)
    let genT := pos (TaxKernel.K.«commercialGeneratorTires».int o)
    let totalT := newT + usedT + genT
    let gross := newT * 3 + usedT + genT * 3
    let tax := if TaxKernel.K.«vendorRetainsFivePct».bool o then gross * 95 / 100 else gross
    [charge .excise s!"Arkansas rim removal tire fee" totalT id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"DFA Miscellaneous Tax Descriptions; {g.year}")]

-- snippet 9166cca6
-- USC-ND-9166cca6 | N.D.C.C. Ch. 57-43.3
def r_9166cca6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAviationFuelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota aviation fuel tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 8 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-43.3-02(1); {g.year}")]

-- snippet 9226880f
-- USC-TX-9226880f | Tex. Tax Code § 11.13(d), (f)
def r_9226880f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalSeniorHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas local senior or disabled homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         if TaxKernel.K.«homestead».bool o && (pos (TaxKernel.K.«age».int o) >= 65 || TaxKernel.K.«disabled».bool o) then
           let rawEx := pos (TaxKernel.K.«localSeniorExemption».int o)
           let ex := if rawEx > 0 then max rawEx 3000 else 0
           max (x - ex) 0
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.13(d), (f); {g.year}")]

-- snippet 93477c27
-- USC-ID-93477c27 | Idaho Code § 63-2506
def r_93477c27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Idaho cigarette excise tax" (pos (TaxKernel.K.«packs».int o)) id (fun x => x * 57 / 100)
       (level := .state) (statute := s!"Idaho Code § 63-2506; {g.year}")]

-- snippet 9414ac45
-- USC-US-ST-9414ac45 | Cal. Rev. & Tax. Code § 6203(c)(4)
def r_9414ac45 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caRemoteSellerNexus» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hasNexus := pos (TaxKernel.K.«caRemoteSales».int o) > 500000
    let base := if TaxKernel.K.«consumption».has o then pos (TaxKernel.K.«consumption@amount».int o) else pos (TaxKernel.K.«caRemoteSales».int o)
    [charge .salesTax s!"California remote-seller sales and use tax" base id
       (fun x => if hasNexus then bpOf x 725 else 0)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6203(c)(4); {g.year}")]

-- snippet 943cacc0
-- USC-SC-943cacc0 | S.C. Code § 12-39-70
def r_943cacc0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scBusinessPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netVal := max (pos (TaxKernel.K.«depreciatedValue».int o)) (pos (TaxKernel.K.«originalCost».int o) * 1000 / 10000)
    let assessed := netVal * 1050 / 10000
    let mills := pos (TaxKernel.K.«mills».int o)
    if assessed == 0 || mills == 0 then [] else
    [charge .propertyRecurrent s!"South Carolina business personal property tax" assessed id (fun x => x * mills / 1000)
       (level := .local) (statute := s!"S.C. Code § 12-39-70; {g.year}")]

-- snippet 951899f9
-- USC-CO-951899f9 | Colo. Const. art. X, § 3.5; Colo. Rev. Stat. § 39-3-203
def r_951899f9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coSeniorVeteranHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let homeVal := pos (TaxKernel.K.«homeValue».int o)
    let qualifies := (TaxKernel.K.«age».int o >= 65 && TaxKernel.K.«residentYears».int o >= 10) || TaxKernel.K.«disabledVeteran».bool o
    let exemptVal := if qualifies then min homeVal 200000 / 2 else 0
    let taxableVal := max (homeVal - exemptVal) 0
    let assessed := taxableVal * pos (TaxKernel.K.«assessmentRateBp».int o) / 10000
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"Colorado property tax after homestead exemption" assessed id
       (fun x => x * localRateBp / 10000)
       (level := .local) (statute := s!"Colo. Const. art. X, § 3.5; Colo. Rev. Stat. § 39-3-203; {g.year}")]

-- snippet 96578aed
-- USC-HI-96578aed | HRS Ch. 245
def r_96578aed (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sticks := pos (TaxKernel.K.«cigarettePacks».int o) * 20 + pos (TaxKernel.K.«cigaretteSticks».int o)
    let stickCents := if g.year == 2025 then 16 else 18
    let otpWholesale := pos (TaxKernel.K.«otherTobaccoWholesale».int o)
    let cigarWholesale := pos (TaxKernel.K.«largeCigarWholesale».int o)
    let due := sticks * stickCents / 100 + otpWholesale * 7000 / 10000 + cigarWholesale * 5000 / 10000
    [charge .excise s!"Hawaii tobacco and cigarette excise tax" (sticks + otpWholesale + cigarWholesale) id
       (fun _ => due)
       (level := .state) (statute := s!"HRS § 245-3(a); {g.year}")]

-- snippet 98231b2c
-- USC-DC-98231b2c | D.C. Code § 47-812(b-12)(2); § 47-813(c-9)(2)(A)
def r_98231b2c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcClass1aProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"District of Columbia Class 1A residential property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * 85 / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-812(b-12)(2); § 47-813(c-9)(2)(A); {g.year}")]

-- snippet 98458458
-- USC-KS-98458458 | K.S.A. 79-3703
def r_98458458 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksCompensatingUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kansas compensating use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«foodAndFoodIngredients».bool o then 0 else max (x * 650 / 10000 - pos (TaxKernel.K.«otherStateTaxPaid».int o)) 0)
       (level := .state) (statute := s!"K.S.A. 79-3703; {g.year}")]

-- snippet 99f06e43
-- USC-TX-99f06e43 | Tex. Tax Code §§ 181.001, 181.002
def r_99f06e43 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txCementProductionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas cement production tax" (pos (TaxKernel.K.«cementHundredweight».int o)) id
       (fun x => x * 275 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 181.001, 181.002; {g.year}")]

-- snippet 9b31fefb
-- USC-US-CNTY-9b31fefb | Wake County, NC FY2027 Major Facilities Ord. § 1(A)
def r_9b31fefb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeMajorFacilitiesOccupancy» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«isNonprofitExempt».bool o || TaxKernel.K.«consecutiveDays».int o >= 90
    [charge .salesTax s!"Wake County room occupancy tax" (pos (TaxKernel.K.«lodgingGrossReceipts».int o)) id
       (fun x => if exempt then 0 else bpOf x 600)
       (level := .local) (statute := s!"Wake County FY2027 Major Facilities Ord. § 1(A); {g.year}")]

-- snippet 9cfd76da
-- USC-VT-9cfd76da | 32 V.S.A. § 7402
def r_9cfd76da (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEstateTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netEstate := max (pos (TaxKernel.K.«grossEstate».int o) - pos (TaxKernel.K.«deductions».int o)) 0
    let gifts := pos (TaxKernel.K.«recentGifts».int o)
    [charge .estate s!"Vermont estate tax" (netEstate + gifts) id
       (fun x => max (x - 5000000) 0 * 1600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 7402; {g.year}")]

-- snippet 9ee483fa
-- USC-TN-9ee483fa | Tenn. Code Ann. § 67-4-409(a)(6)
def r_9ee483fa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnQuitclaimTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Tennessee quitclaim deed transfer tax" (pos (TaxKernel.K.«actualConsideration».int o)) id
       (fun x => x * 37 / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-4-409(a)(6); {g.year}")]

-- snippet 9f325b1c
-- USC-AR-9f325b1c | Ark. Code §§ 3-7-104, 3-5-409
def r_9f325b1c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arSpirituousLiquorExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arkansas spirituous liquor excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * 250 / 100)
       (level := .state) (statute := s!"Ark. Code §§ 3-7-104, 3-5-409; {g.year}")]

-- snippet 9fa224a5
-- USC-TX-9fa224a5 | Tex. Occ. Code § 2001.502
def r_9fa224a5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txBingoPrizeFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas bingo prize fee" (pos (TaxKernel.K.«bingoPrize».int o)) id
       (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"Tex. Occ. Code § 2001.502; {g.year}")]

-- snippet 9fe66c72
-- USC-US-ST-9fe66c72 | Cal. Rev. & Tax. Code §§ 6042-6043
def r_9fe66c72 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caMarketplaceFacilitator» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let combined := pos (TaxKernel.K.«caFacilitatedSales».int o) + pos (TaxKernel.K.«caDirectSales».int o)
    let hasNexus := TaxKernel.K.«isMarketplaceFacilitator».bool o && combined > 500000
    let base := if TaxKernel.K.«taxableSales».has o then pos (TaxKernel.K.«taxableSales».int o) else pos (TaxKernel.K.«caFacilitatedSales».int o)
    [charge .salesTax s!"California marketplace facilitator sales and use tax" base id
       (fun x => if hasNexus then bpOf x 725 else 0)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code §§ 6042-6043; {g.year}")]

-- snippet a040888c
-- USC-US-ST-a040888c | Cal. Rev. & Tax. Code § 6203(c)(4)(B)
def r_a040888c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caRelatedPartyNexus» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let combined := pos (TaxKernel.K.«caRemoteSales».int o) + pos (TaxKernel.K.«relatedPartyCaSales».int o)
    let hasNexus := combined > 500000
    let base := if TaxKernel.K.«taxableSales».has o then pos (TaxKernel.K.«taxableSales».int o) else pos (TaxKernel.K.«caRemoteSales».int o)
    [charge .salesTax s!"California related-party aggregated remote-seller sales tax" base id
       (fun x => if hasNexus then bpOf x 725 else 0)
       (level := .state) (statute := s!"Cal. Rev. & Tax. Code § 6203(c)(4)(B); {g.year}")]

-- snippet a06aef64
-- USC-TX-a06aef64 | Tex. Tax Code § 152.025
def r_a06aef64 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVehicleGiftTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := max (pos (TaxKernel.K.«transfers@amount».int o)) (if TaxKernel.K.«vehicleFamilyGift».bool o then 1 else 0)
    [charge .transactions s!"Texas motor vehicle gift tax" cnt id
       (fun x => x * 10)
       (level := .state) (statute := s!"Tex. Tax Code § 152.025; {g.year}")]

-- snippet a2fd4b50
-- USC-TX-a2fd4b50 | Tex. Tax Code §§ 183.041, 183.042
def r_a2fd4b50 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMixedBeverageSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas mixed beverage sales tax" (pos (TaxKernel.K.«purchaseAmount».int o)) id
       (fun x => x * 825 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 183.041, 183.042; {g.year}")]

-- snippet a5f9042e
-- USC-SC-a5f9042e | S.C. Code §§ 12-28-310, 12-28-2355(A)-(B)
def r_a5f9042e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scMotorFuelFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Carolina motor fuel user fee" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 2875 / 10000)
       (level := .state) (statute := s!"S.C. Code §§ 12-28-310, 12-28-2355(A)-(B); {g.year}")]

-- snippet a72b48bd
-- USC-TX-a72b48bd | Tex. Tax Code § 151.314
def r_a72b48bd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txGrocerySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas groceries sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«unpreparedFood».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.314; {g.year}")]

-- snippet a73e7298
-- USC-TX-a73e7298 | Tex. Tax Code § 152.026
def r_a73e7298 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVehicleRentalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := pos (TaxKernel.K.«rentalDays».int o)
    [charge .excise s!"Texas motor vehicle rental tax" (pos (TaxKernel.K.«vehicleRentalReceipts».int o)) id
       (fun x =>
         if days > 180 || days == 0 then 0
         else if days <= 30 then x * 1000 / 10000
         else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 152.026; {g.year}")]

-- snippet a88f44ee
-- USC-ND-a88f44ee | N.D.C.C. §§ 57-02-08.9, 57-02-08.10
def r_a88f44ee (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndPrimaryResidenceCreditNet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let baseTax := pos (TaxKernel.K.«propertyTaxAfterOtherCredits».int o)
    let special := pos (TaxKernel.K.«specialAssessments».int o)
    let credit := if TaxKernel.K.«primaryResidence».bool o then min baseTax 1600 else 0
    let netDue := max (baseTax - credit) 0 + special
    [charge .propertyRecurrent s!"North Dakota property tax after primary residence credit" baseTax id
       (fun _ => netDue)
       (level := .local) (statute := s!"N.D.C.C. §§ 57-02-08.9, 57-02-08.10; {g.year}")]

-- snippet a9b03d7d
-- USC-DC-a9b03d7d | D.C. Code § 42-1103(a)(2)
def r_a9b03d7d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcEconomicInterestTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"District of Columbia economic interest recordation tax" (pos (TaxKernel.K.«economicInterestConsideration».int o)) id
       (fun x =>
         let rateBp := if TaxKernel.K.«isCoopResidential».bool o && x < 400000 then 220 else 290
         x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 42-1103(a)(2); {g.year}")]

-- snippet ab08e66e
-- USC-TX-ab08e66e | Tex. Tax Code § 151.313
def r_ab08e66e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMedicalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas medical sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«qualifyingMedical».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.313; {g.year}")]

-- snippet ab1f1e34
-- USC-TX-ab1f1e34 | Tex. Tax Code §§ 201.055, 202.054
def r_ab1f1e34 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSeveranceWellRelief» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Texas severance tax well relief" (pos (TaxKernel.K.«oilProductionValue».int o)) id
       (fun x =>
         if TaxKernel.K.«inactiveWell».bool o || TaxKernel.K.«marginalWellExempt».bool o || TaxKernel.K.«flaredVentedExempt».bool o then 0
         else if TaxKernel.K.«enhancedOilRecovery».bool o then x * 230 / 10000
         else x * 460 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 201.055, 202.054; {g.year}")]

-- snippet ab78cd24
-- USC-TX-ab78cd24 | Tex. Tax Code § 151.313(a)(17)-(20)
def r_ab78cd24 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txFamilyCareSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas family care sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«exemptCareItem».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.313(a)(17)-(20); {g.year}")]

-- snippet ad6bb789
-- USC-AR-ad6bb789 | Ark. Code § 26-58-111
def r_ad6bb789 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arTimberMineralSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pine := pos (TaxKernel.K.«pineTons».int o)
    let otherTimber := pos (TaxKernel.K.«otherTimberTons».int o)
    let coal := pos (TaxKernel.K.«coalTons».int o)
    let stone := pos (TaxKernel.K.«stoneTons».int o)
    let gypsum := pos (TaxKernel.K.«gypsumTons».int o)
    let totalTons := pine + otherTimber + coal + stone + gypsum
    let tax := (pine * 178 + otherTimber * 125 + coal * 100 + stone * 40 + gypsum * 15) / 1000
    [charge .excise s!"Arkansas timber and mineral severance tax" totalTons id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"Ark. Code § 26-58-111; {g.year}")]

-- snippet ae670279
-- USC-TX-ae670279 | Tex. Tax Code § 11.261
def r_ae670279 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalTaxFreeze» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas optional local freeze property tax" (pos (TaxKernel.K.«propertyValue».int o)) id
       (fun x =>
         let unCapped := x * pos (TaxKernel.K.«localRateBp».int o) / 10000
         if TaxKernel.K.«homestead».bool o && TaxKernel.K.«freezeAdopted».bool o && (pos (TaxKernel.K.«age».int o) >= 65 || TaxKernel.K.«disabled».bool o) && pos (TaxKernel.K.«priorLocalTaxCeiling».int o) > 0 then
           min unCapped (pos (TaxKernel.K.«priorLocalTaxCeiling».int o))
         else unCapped)
       (level := .local) (statute := s!"Tex. Tax Code § 11.261; {g.year}")]

-- snippet aef14d11
-- USC-MO-aef14d11 | RSMo § 137.115.3, .5
def r_aef14d11 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moClassifiedProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let res := pos (TaxKernel.K.«residentialValue».int o)
    let ag := pos (TaxKernel.K.«agriculturalValue».int o)
    let comm := pos (TaxKernel.K.«commercialValue».int o)
    let grain := pos (TaxKernel.K.«grainValue».int o)
    let livestock := pos (TaxKernel.K.«livestockFarmValue».int o)
    let histSolar := pos (TaxKernel.K.«historicSolarValue».int o)
    let ezTools := pos (TaxKernel.K.«ezToolsValue».int o)
    let assessed := res * 1900 / 10000 + ag * 1200 / 10000 + comm * 3200 / 10000 + grain * 50 / 10000 + livestock * 1200 / 10000 + histSolar * 500 / 10000 + ezTools * 2500 / 10000
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"Missouri classified property tax" assessed id
       (fun x => x * localRateBp / 10000)
       (level := .local) (statute := s!"RSMo § 137.115.3, .5; {g.year}")]

-- snippet aefba536
-- USC-TN-aefba536 | Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B)
def r_aefba536 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnEvSupplementalFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- $200 for renewals from 1 January 2024 to 31 December 2026, $274 from 1 January 2027
    -- (TN DOR Revenue Help VR-5, "prior to January 1, 2027: $200"; TACIR 2026 Transportation Funding report: "In
    -- January 2027, the EV fee will increase to $274")
    [charge .other s!"Tennessee electric vehicle supplemental fee" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun n => n * (if g.year ≤ 2026 then 200 else 274))
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-116(a)(1)(A)-(B) ($200 before 1 January 2027, $274 in 2027); {g.year}")]

-- snippet aeff330e
-- USC-TX-aeff330e | Tex. Tax Code § 151.303(c)
def r_aeff330e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txUseTaxCredit» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas use tax after out-of-state credit" (pos (TaxKernel.K.«price».int o)) id
       (fun x => max (x * 625 / 10000 - pos (TaxKernel.K.«otherStateSalesTaxPaid».int o)) 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.303(c); {g.year}")]

-- snippet afd5c8f5
-- USC-TX-afd5c8f5 | Tex. Tax Code §§ 151.333, 151.3335
def r_afd5c8f5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMemorialDayHoliday» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas Memorial Day holiday sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«memorialDayHoliday».bool o && ((TaxKernel.K.«isEnergyStarAc».bool o && x <= 6000) || (TaxKernel.K.«isEnergyStarFridge».bool o && x <= 2000) || TaxKernel.K.«isWaterSense».bool o) then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code §§ 151.333, 151.3335; {g.year}")]

-- snippet b07012a9
-- USC-TN-b07012a9 | Tenn. Code Ann. § 67-7-203
def r_b07012a9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnMineralSeverance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Tennessee county mineral severance tax" (pos (TaxKernel.K.«tons».int o)) id
       (fun x => x * min (pos (TaxKernel.K.«centsPerTon».int o)) 15 / 100)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-7-203; {g.year}")]

-- snippet b0eca14e
-- USC-US-ST-b0eca14e | N.Y. Tax Law §§ 209(1)(b), 210(1)(a), 210-A
def r_b0eca14e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«nyCorporateNexusApportionment» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nyRec := pos (TaxKernel.K.«nyReceipts».int o)
    let allRec := pos (TaxKernel.K.«everywhereReceipts».int o)
    let netInc := pos (TaxKernel.K.«netIncome».int o)
    let grpRec := pos (TaxKernel.K.«unitaryGroupNyReceipts».int o)
    let hasNexus := nyRec >= 1283000 || (nyRec >= 12000 && grpRec >= 1283000) || TaxKernel.K.«physicalNexus».bool o || TaxKernel.K.«domesticCorp».bool o
    let apportioned := if hasNexus && allRec > 0 then netInc * min nyRec allRec / allRec else 0
    let rateBp := if apportioned > 5000000 then 725 else 650
    [charge .cit s!"New York corporate franchise tax" apportioned id
       (fun x => bpOf x rateBp)
       (level := .state) (statute := s!"N.Y. Tax Law §§ 209(1)(b), 210(1)(a), 210-A; {g.year}")]

-- snippet b295bef2
-- USC-KS-b295bef2 | K.S.A. 79-3603(c)
def r_b295bef2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksResidentialAgUtilitySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kansas residential and agricultural utility sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«residentialOrAgUtility».bool o then 0 else x * 650 / 10000)
       (level := .state) (statute := s!"K.S.A. 79-3603(c); {g.year}")]

-- snippet b708b1c1
-- USC-DC-b708b1c1 | D.C. Code § 47-1808.03(a)(8)
def r_b708b1c1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcUnincorpFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"District of Columbia unincorporated business franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x => x * 825 / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-1808.03(a)(8); {g.year}")]

-- snippet b88e4198
-- USC-TN-b88e4198 | Tenn. Code Ann. § 67-5-704
def r_b88e4198 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnVeteranResidenceRelief» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Tennessee disabled veteran residence property tax" (pos (TaxKernel.K.«value».int o))
       (fun v => (if TaxKernel.K.«disabledVeteran».bool o then max (v - 175000) 0 else v) * 2500 / 10000)
       (fun a => a * pos (TaxKernel.K.«millage».int o) / 1000)
       (level := .local) (statute := s!"Tenn. Code Ann. § 67-5-704; {g.year}")]

-- snippet b96b5898
-- USC-TX-b96b5898 | Tex. Tax Code § 151.3182
def r_b96b5898 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txResearchEquip» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas qualified research equipment sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«qualifiedResearch».bool o && !TaxKernel.K.«claimedFranchiseCredit».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3182; {g.year}")]

-- snippet bb168413
-- USC-US-CNTY-bb168413 | Cook County, IL Code §§ 74-106(3), 74-106(7)
def r_bb168413 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookDebtSecurityExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«deedSecuresOrReleasesDebt».bool o
    [charge .transactions s!"Cook County debt security or release transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code §§ 74-106(3), 74-106(7); {g.year}")]

-- snippet bdde4895
-- USC-DC-bdde4895 | D.C. Code § 47-1808.03(b)
def r_bdde4895 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcUnincorpMinFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«grossReceipts».int o)
    let inc := pos (TaxKernel.K.«taxableIncome».int o)
    [charge .cit s!"District of Columbia unincorporated business minimum franchise tax" (max receipts 1) id
       (fun _ => max (inc * 825 / 10000) (if receipts > 1000000 then 1000 else 250))
       (level := .state) (statute := s!"D.C. Code § 47-1808.03(b); {g.year}")]

-- snippet bea0a5a8
-- USC-VT-bea0a5a8 | 32 V.S.A. Ch. 135 (§ 5402)
def r_bea0a5a8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEducationPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«propertyValue».int o)
    let claRaw := TaxKernel.K.«claBp».int o
    let cla := if claRaw > 0 then claRaw else 10000
    let saRaw := TaxKernel.K.«saBp».int o
    let sa := if saRaw > 0 then saRaw else 7033
    let distRaw := TaxKernel.K.«districtRateTenThousandths».int o
    let nhRaw := TaxKernel.K.«nonhomesteadRateTenThousandths».int o
    let baseTenThousandths :=
      if TaxKernel.K.«homestead».bool o then (if distRaw > 0 then distRaw else 10000)
      else (if nhRaw > 0 then nhRaw else 16430)
    let effTenThousandths := baseTenThousandths * sa / cla
    [charge .propertyRecurrent s!"Vermont statewide education property tax" val id
       (fun x => x * effTenThousandths / 1000000)
       (level := .state) (statute := s!"32 V.S.A. § 5402; {g.year}")]

-- snippet bf5a5b88
-- USC-TX-bf5a5b88 | Tex. Tax Code §§ 182.021, 182.022
def r_bf5a5b88 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txUtilityMiscGrossReceipts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pop := pos (TaxKernel.K.«cityPopulation».int o)
    [charge .excise s!"Texas utility miscellaneous gross receipts tax" (pos (TaxKernel.K.«utilityGrossReceipts».int o)) id
       (fun x =>
         if pop >= 10000 then x * 1997 / 100000
         else if pop >= 2500 then x * 1070 / 100000
         else if pop > 1000 then x * 581 / 100000
         else 0)
       (level := .state) (statute := s!"Tex. Tax Code §§ 182.021, 182.022; {g.year}")]

-- snippet bfca038d
-- USC-TX-bfca038d | Tex. Transp. Code §§ 502.401, 502.402
def r_bfca038d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txLocalVehicleRegFees» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let perVehicle := min (pos (TaxKernel.K.«roadBridgeFee».int o)) 10 + min (pos (TaxKernel.K.«mobilityFee».int o)) 20
    [charge .other s!"Texas local vehicle registration fees" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun n => n * perVehicle)
       (level := .local) (statute := s!"Tex. Transp. Code §§ 502.401, 502.402; {g.year}")]

-- snippet bfe73749
-- USC-KY-bfe73749 | KRS 142.400
def r_bfe73749 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyTransientRoomTax» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«stayDays».int o >= 30 || TaxKernel.K.«thirtyDaysOrMore».bool o then [] else
    [charge .salesTax s!"Kentucky statewide transient room tax" (pos (TaxKernel.K.«lodgingReceipts».int o)) id (fun x => x * 100 / 10000)
       (level := .state) (statute := s!"KRS 142.400; {g.year}")]

-- snippet c094d7f9
-- USC-TX-c094d7f9 | Tex. Tax Code § 151.3565
def r_c094d7f9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txEmergencyPrepHoliday» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas emergency preparation sales tax" (pos (TaxKernel.K.«price».int o)) id
       -- Tex. Tax Code § 151.3565(b) (current text): generator "the sales price of which is less than $3,000", storm
       -- shutter / ladder "less than $300", other items "less than $75" (A9 law fix 2026-12-11: was <= at each limit)
       (fun x => if TaxKernel.K.«emergencyHoliday».bool o && ((TaxKernel.K.«isGenerator».bool o && x < 3000) || (TaxKernel.K.«isShutterOrLadder».bool o && x < 300) || (TaxKernel.K.«isOtherSupply».bool o && x < 75)) then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.3565; {g.year}")]

-- snippet c2138360
-- USC-US-CNTY-c2138360 | Wake County, NC FY2027 General Fund Ord. § 2(A)
def r_c2138360 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeGeneralRentalVehicle» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County rental vehicle gross receipts tax" (pos (TaxKernel.K.«shortTermVehicleLease».int o)) id
       (fun x => bpOf x 150)
       (level := .local) (statute := s!"Wake County FY2027 General Fund Ord. § 2(A); {g.year}")]

-- snippet c3b42e4b
-- USC-TX-c3b42e4b | Tex. Tax Code § 151.317
def r_c3b42e4b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txResidentialUtilitySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas residential utility sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«residentialUse».bool o then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.317; {g.year}")]

-- snippet c3cdda5b
-- USC-ME-c3cdda5b | 36 M.R.S. ch. 105, subch. 4-B; MRS Exemptions
def r_c3cdda5b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meHomesteadPropertyTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := pos (TaxKernel.K.«assessedValue».int o)
    let ratioRaw := TaxKernel.K.«assessmentRatioPct».int o
    let ratio := if ratioRaw > 0 then ratioRaw else 100
    let exempt := if TaxKernel.K.«permanentResident».bool o && g.year <= 2026 then 25000 * ratio / 100 else 0
    let taxable := pos (val - exempt)
    let millHundredths := pos (TaxKernel.K.«millRateHundredths».int o)
    [charge .propertyRecurrent s!"Maine municipal homestead property tax" taxable id
       (fun x => x * millHundredths / 100000)
       (level := .local) (statute := s!"36 M.R.S. § 683(1), (1-B); {g.year}")]

-- snippet c428163a
-- USC-MO-c428163a | RSMo §§ 135.010-135.030
def r_c428163a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moPropertyTaxCreditNet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let qualified := TaxKernel.K.«age».int o >= 65 || TaxKernel.K.«disabled».bool o || TaxKernel.K.«survivingSpouseAge».int o >= 60
    let homestead := TaxKernel.K.«isHomestead».bool o
    let married := TaxKernel.K.«isMarried».bool o
    let income := pos (TaxKernel.K.«income».int o)
    let taxPaid := pos (TaxKernel.K.«propertyTaxPaid».int o)
    let minBase := 14300
    let maxUpper :=
      if g.year <= 2025 then (if homestead then 30000 else 27500)
      else (if married then (if homestead then 48000 else 41000) else (if homestead then 42200 else 38200))
    let maxCredit :=
      if g.year <= 2025 then (if homestead then 1100 else 750)
      else (if homestead then 1550 else 1055)
    let step := if g.year <= 2025 then 300 else 495
    let maxSixteenths := if g.year <= 2025 then 64 else 32
    let sixteenths := if income <= minBase then 0 else min ((income - minBase + step - 1) / step) maxSixteenths
    let offset := income * sixteenths / 1600
    let credit := if !qualified || income > maxUpper then 0 else min (max (taxPaid - offset) 0) maxCredit
    let netTax := max (taxPaid - credit) 0
    [charge .propertyRecurrent s!"Missouri net property tax after circuit breaker credit" taxPaid id
       (fun _ => netTax)
       (level := .local) (statute := s!"RSMo § 135.030; {g.year}")]

-- snippet c8f51bae
-- USC-VT-c8f51bae | 32 V.S.A. Ch. 215 (§ 8701(b)-(c))
def r_c8f51bae (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtUniformCapacityTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let kw := pos (TaxKernel.K.«solarCapacityKw».int o)
    let kwh := pos (TaxKernel.K.«storageCapacityKwh».int o)
    let solarTax := if kw >= 50 then kw * 4 else 0
    let storageTax := if kwh >= 600 then kwh * 50 / 100 else 0
    [charge .propertyRecurrent s!"Vermont uniform capacity tax" (kw + kwh) id (fun _ => solarTax + storageTax)
       (level := .state) (statute := s!"32 V.S.A. § 8701(b)-(c); {g.year}")]

-- snippet c910a2f7
-- USC-SC-c910a2f7 | S.C. Code § 12-11-20
def r_c910a2f7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scBankFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Carolina bank franchise tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => x * 450 / 10000)
       (level := .state) (statute := s!"S.C. Code § 12-11-20; {g.year}")]

-- snippet c97298a9
-- USC-US-CNTY-c97298a9 | Cook County, IL Code § 74-106(5)
def r_c97298a9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookDeMinimisExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Cook County de minimis transfer tax exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if x < 100 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-106(5); {g.year}")]

-- snippet c9b6e790
-- USC-ME-c9b6e790 | 36 M.R.S. ch. 915 (§§ 6651-6665); MRS BETE
def r_c9b6e790 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meBusinessEquipmentTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let val := if TaxKernel.K.«beteExempt».bool o then 0 else pos (TaxKernel.K.«equipmentValue».int o)
    let gross := val * pos (TaxKernel.K.«millRateHundredths».int o) / 100000
    let yr := pos (TaxKernel.K.«reimbursementYear».int o)
    let reimbPct :=
      if !TaxKernel.K.«betrEligible».bool o || yr == 0 then 0
      else if yr <= 12 then 100
      else if yr == 13 then 75
      else if yr == 14 then 70
      else if yr == 15 then 65
      else if yr == 16 then 60
      else if yr == 17 then 55
      else 50
    let net := pos (gross - gross * reimbPct / 100)
    [charge .propertyRecurrent s!"Maine business equipment property tax" val id (fun _ => net)
       (level := .local) (statute := s!"36 M.R.S. § 6652(1), (4)(A)-(B); {g.year}")]

-- snippet c9bb3631
-- USC-ND-c9bb3631 | N.D.C.C. Ch. 57-43.1
def r_c9bb3631 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota motor vehicle fuel excise tax" (pos (TaxKernel.K.«gasolineGallons».int o)) id
       (fun x => x * 23 / 100)
       (level := .state) (statute := s!"N.D.C.C. Ch. 57-43.1; {g.year}")]

-- snippet ca404fe3
-- USC-VT-ca404fe3 | 32 V.S.A. Ch. 219 (§ 8903(a)-(d))
def r_ca404fe3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtMotorVehiclePurchaseUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxableCost := pos (pos (TaxKernel.K.«purchasePrice».int o) - pos (TaxKernel.K.«tradeInAllowance».int o))
    let rentalGross := pos (TaxKernel.K.«shortTermRentalGross».int o)
    let rawPurchaseTax := taxableCost * 600 / 10000
    let purchaseTax := if TaxKernel.K.«otherHeavyVehicle».bool o then min rawPurchaseTax 2486 else rawPurchaseTax
    let rentalTax := rentalGross * 900 / 10000
    [charge .excise s!"Vermont motor vehicle purchase and use tax" (taxableCost + rentalGross) id
       (fun _ => purchaseTax + rentalTax)
       (level := .state) (statute := s!"32 V.S.A. § 8903(a)-(d); {g.year}")]

-- snippet cc16c188
-- USC-ID-cc16c188 | Idaho Code §§ 63-3025, 63-3025A
def r_cc16c188 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exemptPl86272».bool o || TaxKernel.K.«exemptNonproductiveMining».bool o then [] else
    let inc := pos (TaxKernel.K.«taxableIncome».int o)
    [charge .cit s!"Idaho corporate income tax" (max 1 inc) id (fun _ => max 20 (inc * 530 / 10000))
       (level := .state) (statute := s!"Idaho Code §§ 63-3025, 63-3025A; {g.year}")]

-- snippet cc3a179b
-- USC-TX-cc3a179b | Tex. Tax Code §§ 11.132, 11.133, 11.134, 11.136
def r_cc3a179b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txSurvivorVeteranHomestead» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas surviving spouse and donated veteran homestead property tax" (pos (TaxKernel.K.«propertyValue».int o))
       (fun x =>
         if !(TaxKernel.K.«homestead».bool o) then x
         else if TaxKernel.K.«survivingSpouseFirstResponder».bool o || TaxKernel.K.«survivingSpouseMilitaryKia».bool o then 0
         else if TaxKernel.K.«charityDonatedHome».bool o then
           let pct := min (pos (TaxKernel.K.«vaDisabilityPct».int o)) 100
           max (x - x * pct / 100) 0
         else x)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 11.132, 11.133, 11.134, 11.136; {g.year}")]

-- snippet cf2a31da
-- USC-KS-cf2a31da | K.S.A. 79-3603(v),(w)
def r_cf2a31da (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksCharitableGamingSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Kansas charitable bingo and raffle sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«charitableBingoOrRaffle».bool o then 0 else x * 650 / 10000)
       (level := .state) (statute := s!"K.S.A. 79-3603(v),(w); {g.year}")]

-- snippet cfc2cd5f
-- USC-TN-cfc2cd5f | Tenn. Code Ann. § 67-4-1901(a)
def r_cfc2cd5f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnCarRentalSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Tennessee car rental surcharge" (pos (TaxKernel.K.«carRentalCharges».int o)) id
       (fun x => x * (300 + min (pos (TaxKernel.K.«localRateBp».int o)) 200) / 10000)
       (level := .state) (statute := s!"Tenn. Code Ann. § 67-4-1901(a); {g.year}")]

-- snippet d3939f0e
-- USC-VT-d3939f0e | 32 V.S.A. Ch. 225
def r_d3939f0e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtMealsAlcoholTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Vermont on-premises alcoholic beverage tax" (pos (TaxKernel.K.«onPremisesAlcoholPurchase».int o)) id
       (fun x => x * 1000 / 10000)
       (level := .state) (statute := s!"32 V.S.A. Ch. 225; {g.year}")]

-- snippet d5000071
-- USC-TX-d5000071 | Tex. Tax Code § 152.023
def r_d5000071 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txNewResidentVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := max (pos (TaxKernel.K.«vehicles@count».int o)) (if TaxKernel.K.«newResidentVehicle».bool o then 1 else 0)
    [charge .excise s!"Texas new resident motor vehicle use tax" cnt id
       (fun x => x * 90)
       (level := .state) (statute := s!"Tex. Tax Code § 152.023; {g.year}")]

-- snippet d66970d5
-- USC-TX-d66970d5 | Tex. Tax Code § 151.304
-- A22, 12 Dec 2026, LAW FIX: Tex. Tax Code § 151.304 (b) (1) (Global law united-states-texas-law@7211dde, current text):
-- "one or two sales of taxable items ... at retail during a 12-month period by a person who does not habitually engage ...
-- in the business of selling taxable items at retail" is an occasional sale at any price; the $3,000 of (b) (5) (D) is a
-- separate rule for an individual's personal-use property (calendar-year receipts, no permit), not a cap on (b) (1).
-- The rule exempted only sales of at most $3,000; now any sale within the one-or-two limit ((b) (5) not modelled).
def r_d66970d5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txOccasionalSale» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas occasional sale sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«occasionalSale».bool o && pos (TaxKernel.K.«salesCount12Mo».int o) <= 2 then 0 else x * 625 / 10000)
       (level := .state) (statute := s!"Tex. Tax Code § 151.304 (a), (b) (1): one or two sales in 12 months by a non-habitual seller exempt at any price; § 151.051 (b) 6.25 %; {g.year}")]

-- snippet d72bfce9
-- USC-US-CNTY-d72bfce9 | Cook County, IL Code § 74-106(11)
def r_d72bfce9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookChapter11Exemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«chapter11PlanTransfer».bool o
    [charge .transactions s!"Cook County Chapter 11 bankruptcy plan transfer exemption" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if exempt || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-106(11); {g.year}")]

-- snippet d7e2df73
-- USC-US-CNTY-d7e2df73 | Cook County, IL Code §§ 74-101, 74-102(e)
def r_d7e2df73 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookControllingEntityTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let withinWindow := !TaxKernel.K.«transferWindowMonths».has o || TaxKernel.K.«transferWindowMonths».int o <= 24
    let covered := TaxKernel.K.«entityInterestTransferredPct».int o >= 50 && TaxKernel.K.«realEstateAssetSharePct».int o > 75 && withinWindow
    [charge .transactions s!"Cook County controlling interest entity transfer tax" (pos (TaxKernel.K.«transferPrice».int o)) id
       (fun x => if !covered || x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code §§ 74-101, 74-102(e); {g.year}")]

-- snippet d862e401
-- USC-ID-d862e401 | Idaho Code §§ 63-3082..3087
def r_d862e401 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idPermanentBuildingFund» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Idaho permanent building fund tax" (pos (TaxKernel.K.«unitaryMembers».int o)) id (fun x => x * 10)
       (level := .state) (statute := s!"Idaho Code §§ 63-3082..3087; {g.year}")]

-- snippet d99885dc
-- USC-TN-d99885dc | Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103
def r_d99885dc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnPassengerVehicleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee passenger vehicle registration fee" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun n => n * 2650 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. §§ 55-4-111(a)(1), 55-4-103; {g.year}")]

-- snippet dc46ba4a
-- USC-DC-dc46ba4a | D.C. Code § 42-1103(a)(1), (a-4)
def r_dc46ba4a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcDeedRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := max (pos (TaxKernel.K.«deedConsideration».int o)) (pos (TaxKernel.K.«fairMarketValue».int o))
    [charge .transactions s!"District of Columbia deed recordation tax" base id
       (fun x =>
         let rateBp := if TaxKernel.K.«isResidential».bool o && x < 400000 then 110 else 145
         x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 42-1103(a)(1), (a-4); {g.year}")]

-- snippet dd7501e1
-- USC-US-CNTY-dd7501e1 | Wake County, NC FY2027 Major Facilities Ord. § 1(A)
def r_dd7501e1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeMajorFacilitiesPreparedFood» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County prepared food and beverage tax" (pos (TaxKernel.K.«preparedFoodSales».int o)) id
       (fun x => bpOf x 100)
       (level := .local) (statute := s!"Wake County FY2027 Major Facilities Ord. § 1(A); {g.year}")]

-- snippet ddf109ae
-- USC-MS-ddf109ae | Miss. Code Ann. § 27-65-17(1)(d), (2)
def r_ddf109ae (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msVehicleAircraftSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«aircraftHeavyTruckOrMobileHome».bool o then 300 else 500
    [charge .salesTax s!"Mississippi motor vehicle and aircraft sales tax" (pos (TaxKernel.K.«amount».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"Miss. Code Ann. § 27-65-17(1)(d), (2); {g.year}")]

-- snippet de09112a
-- USC-VT-de09112a | 32 V.S.A. § 7402
def r_de09112a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vtEstateTwoYearGifts» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := pos (TaxKernel.K.«grossEstate».int o) + pos (TaxKernel.K.«giftsWithin2Years».int o)
    [charge .estate s!"Vermont estate tax with 2-year gift inclusion" base id
       (fun x => max (x - 5000000) 0 * 1600 / 10000)
       (level := .state) (statute := s!"32 V.S.A. § 7402; {g.year}")]

-- snippet de457282
-- USC-MN-de457282 | Minn. Stat. § 290.06 subd. 1, § 290.0921
def r_de457282 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnCorporateFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let netIncome := pos (TaxKernel.K.«netIncome».int o)
    let amtExcess := pos (TaxKernel.K.«amtExcess».int o)
    [charge .cit s!"Minnesota corporate franchise tax" netIncome id
       (fun x => x * 980 / 10000 + amtExcess)
       (level := .state) (statute := s!"Minn. Stat. § 290.06 subd. 1, § 290.0921; {g.year}")]

-- snippet de6e8eb0
-- USC-ID-de6e8eb0 | Idaho Code § 23-1008
def r_de6e8eb0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«idBeerExcise231008» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gStd := pos (TaxKernel.K.«gallonsStandard».int o)
    let gStr := pos (TaxKernel.K.«gallonsStrong».int o)
    let tot := gStd + gStr
    if tot == 0 then [] else
    [charge .excise s!"Idaho beer excise tax" tot id (fun _ => (gStd * 15 + gStr * 45) / 100)
       (level := .state) (statute := s!"Idaho Code § 23-1008; {g.year}")]

-- snippet df252ec2
-- USC-MT-df252ec2 | Mont. Code Ann. § 15-70-403
def r_df252ec2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mtMotorFuelDistributor» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gGas := pos (TaxKernel.K.«gasolineGallons».int o)
    let gSpec := pos (TaxKernel.K.«specialFuelGallons».int o)
    let gAv := pos (TaxKernel.K.«aviationFuelGallons».int o)
    let tot := gGas + gSpec + gAv
    if tot == 0 then [] else
    [charge .excise s!"Montana motor fuel distributor tax" tot id (fun _ => (gGas * 3300 + gSpec * 2975 + gAv * 500) / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-70-403; {g.year}")]

-- snippet e020b50a
-- USC-TN-e020b50a | Tenn. Code Ann. § 55-4-111(a)(1) Class (A)
def r_e020b50a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«tnMotorcycleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Tennessee motorcycle registration fee" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun n => n * 1675 / 100)
       (level := .state) (statute := s!"Tenn. Code Ann. § 55-4-111(a)(1) Class (A); {g.year}")]

-- snippet e0fcf674
-- USC-AK-e0fcf674; USC-US-CITY-acea1fc1 | Juneau CBJ Charter § 9.7(c); Oct 7, 2025 Prop 1
-- Official held copy ak_juneau_election_2025_archive.pdf (SHA256 3f89d4e4...): "not levy on real or
-- personal property any tax exceeding the total of 9 mills plus that additional millage required to
-- service general obligation indebtedness"; https://juneau.org/finance/property-tax (SHA256 0c7d0ff2...):
-- "voters approved a cap on the Mill Rate at 9.0 Mills" (effective FY27 / TY 2026; 2025 unchanged at 12-mill cap).
-- USC-AK-e0fcf674 | Juneau CBJ FY26 Budget; Charter § 9.7
def r_e0fcf674 (g : CanonGlobal) : List Charge :=
  let direct2026 : Option Json :=
    if g.year == 2026 &&
       (TaxKernel.K.«usState».str g.household.raw).toUpper == "AK" &&
       (TaxKernel.K.«city».str g.household.raw).toLower == "juneau" &&
       pos (TaxKernel.K.«assessedValue».int g.household.raw) > 0 then
      some g.household.raw
    else none
  match (input g TaxKernel.K.«akJuneauPropertyTax»).orElse (fun _ => direct2026) with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nonDebtRaw := TaxKernel.K.«nonDebtMillsHundredths».int o
    let debtRaw := TaxKernel.K.«debtMillsHundredths».int o
    let debt := if TaxKernel.K.«zeroDebtMills».bool o then 0 else if debtRaw > 0 then debtRaw else 108
    if g.year >= 2026 then
      let nonDebtCap := if TaxKernel.K.«voterApprovedExceedCap».bool o then 100000 else 900
      let nonDebt := min (if nonDebtRaw > 0 then nonDebtRaw else 900) nonDebtCap
      [charge .propertyRecurrent s!"Alaska Juneau property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
         (fun x => divR .halfUp (x * (nonDebt + debt)) 100000)
         (level := .local) (statute := s!"Juneau CBJ Charter § 9.7(c) (Oct 7, 2025 Prop 1: 9.00-mill non-debt cap + GO debt); {g.year}")]
    else
      let nonDebt := min (if nonDebtRaw > 0 then nonDebtRaw else 916) 1200
      [charge .propertyRecurrent s!"Alaska Juneau property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
         (fun x => x * (nonDebt + debt) / 100000)
         (level := .local) (statute := s!"Juneau CBJ FY26 Budget; Charter § 9.7; {g.year}")]

-- snippet e1142a6a
-- USC-TX-e1142a6a | Tex. Tax Code §§ 26.04, 26.07, 26.08
def r_e1142a6a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVoterApprovalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas voter-approval rate capped M&O property tax" (pos (TaxKernel.K.«propertyValue».int o)) id
       (fun x =>
         let nnr := pos (TaxKernel.K.«noNewRevenueRateBp».int o)
         let maxRateBp := if TaxKernel.K.«isSchoolDistrict».bool o then nnr * 10250 / 10000 else nnr * 10350 / 10000
         let effRateBp := if TaxKernel.K.«voterApproved».bool o then pos (TaxKernel.K.«proposedMoRateBp».int o) else min (pos (TaxKernel.K.«proposedMoRateBp».int o)) maxRateBp
         x * effRateBp / 10000)
       (level := .local) (statute := s!"Tex. Tax Code §§ 26.04, 26.07, 26.08; {g.year}")]

-- snippet e2ad7f33
-- USC-SC-e2ad7f33 | S.C. Code Title 4 Ch. 10 & Ch. 37
def r_e2ad7f33 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scCountyLocalSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let count := max 1 (pos (TaxKernel.K.«activeOnePercentCount».int o))
    [charge .salesTax s!"South Carolina county local sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * (count * 100) / 10000)
       (level := .local) (statute := s!"S.C. Code Title 4 Ch. 10 & Ch. 37; {g.year}")]

-- snippet e3102302
-- USC-SC-e3102302 | S.C. Code §§ 12-43-217, 12-43-350, 12-37-220(B)(47)
def r_e3102302 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«scLocalPropertyMillage» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let mills := pos (TaxKernel.K.«countyMunicipalMills».int o) + pos (TaxKernel.K.«schoolDebtMills».int o) +
                 (if TaxKernel.K.«ownerOccupied».bool o then 0 else pos (TaxKernel.K.«schoolOperatingMills».int o))
    let assessed := pos (TaxKernel.K.«assessedValue».int o)
    if assessed == 0 || mills == 0 then [] else
    [charge .propertyRecurrent s!"South Carolina local real property tax" assessed id (fun x => x * mills / 1000)
       (level := .local) (statute := s!"S.C. Code §§ 12-43-217, 12-43-350, 12-37-220(B)(47); {g.year}")]

-- snippet e7afc537
-- USC-MT-e7afc537 | Mont. Code Ann. § 15-65-111
def r_e7afc537 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mtLodgingFacilityUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Montana lodging facility use tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Mont. Code Ann. § 15-65-111; {g.year}")]

-- snippet ebc11fde
-- USC-KS-ebc11fde | K.S.A. 79-1107(a)
def r_ebc11fde (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksBankPrivilegeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kansas bank privilege tax" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (x * 1940 + max (x - 25000) 0 * 2125) / 100000)
       (level := .state) (statute := s!"K.S.A. 79-1107(a); {g.year}")]

-- snippet ed76e9bb
-- USC-US-ST-ed76e9bb | Cal. Rev. & Tax. Code § 7262
def r_ed76e9bb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«caDistrictUseTaxNexus» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let combined := pos (TaxKernel.K.«statewideSales».int o) + pos (TaxKernel.K.«relatedPartyCaSales».int o)
    let hasNexus := combined > 500000
    let base := if TaxKernel.K.«deliverySales».has o then pos (TaxKernel.K.«deliverySales».int o) else pos (TaxKernel.K.«statewideSales».int o)
    let rateBp := pos (TaxKernel.K.«districtRateBp».int o)
    [charge .salesTax s!"California destination district use tax" base id
       (fun x => if hasNexus then x * rateBp / 10000 else 0)
       (level := .local) (statute := s!"Cal. Rev. & Tax. Code § 7262; {g.year}")]

-- snippet edc0a7e0
-- USC-US-CNTY-edc0a7e0 | Cook County, IL Code § 74-106(8)
def r_edc0a7e0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ilCookPartitionExcessTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let excess := pos (TaxKernel.K.«partitionExcessConsideration».int o)
    [charge .transactions s!"Cook County partition deed excess consideration transfer tax" excess id
       (fun x => if x <= 0 then 0 else ((x + 499) / 500) * 25 / 100)
       (level := .local) (statute := s!"Cook County, IL Code § 74-106(8); {g.year}")]

-- snippet eeec4701
-- USC-DC-eeec4701 | D.C. Code § 42-1103(a)(1)(B)
def r_eeec4701 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcLongTermLeaseRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let term := pos (TaxKernel.K.«leaseTermYears».int o)
    let addCons := pos (TaxKernel.K.«additionalConsideration».int o)
    let fmv := pos (TaxKernel.K.«fairMarketValue».int o)
    let stdCap := pos (TaxKernel.K.«averageAnnualRent».int o) * 10 + addCons
    let stdBase := if fmv > 0 then min stdCap fmv else stdCap
    let altBase := max (pos (TaxKernel.K.«minimumAverageAnnualRent».int o) * 105 / 100 * 10 + addCons) (pos (TaxKernel.K.«assessedValue».int o) * 150 / 100)
    let capBase := if TaxKernel.K.«indeterminableRent».bool o then altBase else stdBase
    [charge .transactions s!"District of Columbia long-term lease recordation tax" capBase id
       (fun x =>
         if term < 30 then 0
         else x * (if TaxKernel.K.«isResidential».bool o && x < 400000 then 110 else 145) / 10000)
       (level := .state) (statute := s!"D.C. Code § 42-1103(a)(1)(B); {g.year}")]

-- snippet eef3a987
-- USC-KY-eef3a987 | KRS 243.720; KRS 243.884
def r_eef3a987 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyAlcoholWholesale» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let receipts := pos (TaxKernel.K.«wholesaleReceipts».int o)
    let canGal := pos (TaxKernel.K.«cannabisBeverageGallons».int o)
    let base := receipts + canGal
    if base == 0 then [] else
    [charge .excise s!"Kentucky spirits and cannabis beverage tax" base id (fun _ => receipts * 1100 / 10000 + canGal * 192 / 100)
       (level := .state) (statute := s!"KRS 243.720; KRS 243.884; {g.year}")]

-- snippet efb4728a
-- USC-KY-efb4728a | KRS 160.613; KRS 160.614
def r_efb4728a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kySchoolUtilityTax» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«exemptDbs».bool o then [] else
    let rateBp := min (pos (TaxKernel.K.«rateBp».int o)) 300
    if rateBp == 0 then [] else
    [charge .excise s!"Kentucky school district utility tax" (pos (TaxKernel.K.«utilityReceipts».int o)) id (fun x => x * rateBp / 10000)
       (level := .local) (statute := s!"KRS 160.613; KRS 160.614; {g.year}")]

-- snippet f157a940
-- USC-DC-f157a940 | D.C. Code § 47-812; § 47-813(c-9)(3)
def r_f157a940 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcClass2CommercialProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"District of Columbia Class 2 commercial property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x =>
         let rateBp := if x <= 5000000 then 165 else if x <= 10000000 then 177 else 189
         x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-812; § 47-813(c-9)(3); {g.year}")]

-- snippet f2728384
-- USC-CO-f2728384 | Colo. Rev. Stat. § 39-26-105(1)(c)
def r_f2728384 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«coVendorNetSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let sales := pos (TaxKernel.K.«monthlyTaxableSales».int o)
    let grossTax := sales * 290 / 10000
    let vendorFee := if sales > 1000000 then 0 else min (grossTax * 400 / 10000) 1000
    let netTax := max (grossTax - vendorFee) 0
    [charge .salesTax s!"Colorado net vendor sales tax" sales id
       (fun _ => netTax)
       (level := .state) (statute := s!"Colo. Rev. Stat. § 39-26-105(1)(c), (1)(d); {g.year}")]

-- snippet f305e858
-- USC-DC-f305e858 | D.C. Code § 47-812; § 47-813(c-9)(4)-(5)
def r_f305e858 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dcVacantBlightedProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateBp := if TaxKernel.K.«isBlighted».bool o || TaxKernel.K.«propertyClass».int o == 4 then 1000 else 500
    [charge .propertyRecurrent s!"District of Columbia vacant and blighted property tax" (pos (TaxKernel.K.«assessedValue».int o)) id
       (fun x => x * rateBp / 10000)
       (level := .state) (statute := s!"D.C. Code § 47-812; § 47-813(c-9)(4)-(5); {g.year}")]

-- snippet f330b1fe
-- USC-AR-f330b1fe | Ark. Code § 26-57-101 et seq.
def r_f330b1fe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arVendingDecalFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let stdHigh := pos (TaxKernel.K.«devices25cOrMore».int o)
    let stdLow := pos (TaxKernel.K.«devicesUnder25c».int o)
    let bulkHigh := pos (TaxKernel.K.«bulk25cOrMore».int o)
    let bulkLow := pos (TaxKernel.K.«bulkUnder25c».int o)
    let manualHigh := pos (TaxKernel.K.«manual25cOrMore».int o)
    let totalDev := stdHigh + stdLow + bulkHigh + bulkLow + manualHigh
    let tax := (stdHigh * 9300 + stdLow * 1500 + bulkHigh * 750 + bulkLow * 250 + manualHigh * 3000) / 100
    [charge .excise s!"Arkansas vending device decal fee" totalDev id
       (fun x => if x <= 0 then 0 else tax)
       (level := .state) (statute := s!"Ark. Code § 26-57-101 et seq.; {g.year}")]

-- snippet f390d207
-- USC-MO-f390d207 | RSMo §§ 144.014, 144.610, 144.752
def r_f390d207 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moFoodAndUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let food := pos (TaxKernel.K.«foodPurchases».int o)
    let genUse := pos (TaxKernel.K.«generalUsePurchases».int o)
    let noNexus := TaxKernel.K.«isMarketplaceFacilitator».bool o && pos (TaxKernel.K.«annualMoGrossReceipts».int o) <= 100000
    let due := if noNexus then 0 else food * 1225 / 100000 + genUse * 4225 / 100000
    [charge .salesTax s!"Missouri state food and use tax" (food + genUse) id
       (fun _ => due)
       (level := .state) (statute := s!"RSMo §§ 144.014, 144.610, 144.752; Mo. Const. art. IV §§ 43(a), 47(a); {g.year}")]

-- snippet f9cc89ba
-- USC-TX-f9cc89ba | Tex. Transp. Code § 502.252
def r_f9cc89ba (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txPassengerVehicleReg» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wt := pos (TaxKernel.K.«vehicleWeightLbs».int o)
    let cnt := max (pos (TaxKernel.K.«vehicles@count».int o)) (if TaxKernel.K.«annualRegistration».bool o then 1 else 0)
    [charge .other s!"Texas passenger vehicle registration fee" cnt id
       (fun x => if wt == 0 then 0 else if wt <= 6000 then x * 5075 / 100 else x * 54)
       (level := .state) (statute := s!"Tex. Transp. Code § 502.252; {g.year}")]

-- snippet fa900e3e
-- USC-MO-fa900e3e | RSMo Ch. 301
def r_fa900e3e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let hp := pos (TaxKernel.K.«horsepower».int o)
    let fee :=
      if TaxKernel.K.«isMotorcycle».bool o then 8
      else if TaxKernel.K.«isMotortricycle».bool o then 10
      else if hp < 12 then 18
      else if hp <= 23 then 21
      else if hp <= 35 then 24
      else if hp <= 47 then 33
      else if hp <= 59 then 39
      else if hp <= 71 then 45
      else 51
    [charge .excise s!"Missouri motor vehicle registration fee" hp id
       (fun _ => fee)
       (level := .state) (statute := s!"RSMo § 301.055.1; {g.year}")]

-- snippet fb5f297b
-- USC-TX-fb5f297b | Tex. Loc. Gov't Code §§ 334.102, 334.103
def r_fb5f297b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txVenueVehicleRental» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let days := pos (TaxKernel.K.«rentalDays».int o)
    let rateBp := min (pos (TaxKernel.K.«venueRateBp».int o)) 500
    [charge .excise s!"Texas local venue short-term motor vehicle rental tax" (pos (TaxKernel.K.«rentalReceipts».int o)) id
       (fun x => if days > 0 && days <= 30 then x * rateBp / 10000 else 0)
       (level := .local) (statute := s!"Tex. Loc. Gov't Code §§ 334.102, 334.103; {g.year}")]

-- snippet fe0e9812
-- USC-TX-fe0e9812 | Tex. Tax Code § 183.051
def r_fe0e9812 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMixedBeverageLocalAlloc» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Texas local mixed beverage tax allocation" (pos (TaxKernel.K.«stateMixedBeverageTax».int o)) id
       (fun x => x * 107143 / 1000000)
       (level := .local) (statute := s!"Tex. Tax Code § 183.051; {g.year}")]

-- snippet fe433630
-- USC-ME-fe433630 | 36 M.R.S. ch. 907 - 908-B (§§ 6201-6281)
def r_fe433630 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«meSeniorHomesteadDeferral» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxAssessed := pos (TaxKernel.K.«propertyTaxAssessed».int o)
    let ageOk := TaxKernel.K.«age».int o >= 65 || TaxKernel.K.«disabled».bool o
    let assetCap := if TaxKernel.K.«jointApplication».bool o then 150000 else 100000
    let deferred := TaxKernel.K.«electDeferral».bool o && ageOk && TaxKernel.K.«householdIncome».int o < 80000 && TaxKernel.K.«liquidAssets».int o < assetCap
    let payable := if deferred then 0 else taxAssessed
    [charge .propertyRecurrent s!"Maine senior homestead property tax payable" taxAssessed id (fun _ => payable)
       (level := .local) (statute := s!"36 M.R.S. §§ 6251(1)(A)-(C), 6281; {g.year}")]

-- snippet feee1383
-- USC-TX-feee1383 | Tex. Tax Code § 151.0242
def r_feee1383 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txMarketplaceProvider» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Texas marketplace provider sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«marketplaceProvider».bool o then x * (625 + pos (TaxKernel.K.«localRateBp».int o)) / 10000 else 0)
       (level := .state) (statute := s!"Tex. Tax Code § 151.0242; {g.year}")]

-- snippet ff3feb7e
-- USC-AR-ff3feb7e | Ark. Code § 26-60-105
def r_ff3feb7e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arRealPropertyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Arkansas real property transfer tax" (pos (TaxKernel.K.«consideration».int o)) id
       (fun x => if x <= 100 then 0 else ((x + 999) / 1000) * 33 / 10)
       (level := .state) (statute := s!"Ark. Code § 26-60-105; {g.year}")]

-- snippet fff27108
-- USC-TX-fff27108 | Tex. Tax Code § 11.145
def r_fff27108 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«txBusinessPersonalProperty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Texas income-producing business personal property tax" (pos (TaxKernel.K.«businessPersonalPropertyValue».int o))
       (fun x =>
         if g.year == 2025 then
           if x < 2500 then 0 else x
         else max (x - 125000) 0)
       (fun x => x * pos (TaxKernel.K.«localRateBp».int o) / 10000)
       (level := .local) (statute := s!"Tex. Tax Code § 11.145; {g.year}")]

-- snippet 09ff3249
-- USC-HI-09ff3249 | HRS Ch. 238
def r_09ff3249 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Hawaii use tax" (pos (TaxKernel.K.«purchasePrice».int o)) id
       (fun x =>
         if TaxKernel.K.«forResale».bool o then bpOf x 50
         else if TaxKernel.K.«excludeCountySurcharge».bool o then bpOf x 400
         else if g.year <= 2030 then bpOf x 450
         else bpOf x 400)
       (level := .state) (statute := s!"HRS Ch. 238; {g.year}")]

-- snippet 14028b4f
-- USC-NE-14028b4f | Neb. Rev. Stat. §§ 77-3004, 77-3004.01
def r_14028b4f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neMechanicalAmusementDevice» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nonCash := pos (TaxKernel.K.«nonCashDecals».int o)
    let cash := pos (TaxKernel.K.«cashDecals».int o)
    let cashRate := if g.year >= 2027 then 350 else 250
    let nonCashRate := if g.year >= 2027 then 70 else 35
    [charge .excise s!"Nebraska mechanical amusement device tax" (nonCash + cash) id
       (fun _ => nonCash * nonCashRate + cash * cashRate)
       (level := .state) (statute := s!"Neb. Rev. Stat. §§ 77-3004, 77-3004.01; {g.year}")]

-- snippet 1e3c062e
-- USC-NE-1e3c062e | Neb. Rev. Stat. §§ 77-3803, 77-3804
def r_1e3c062e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neFinancialInstitutionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let deposits := pos (TaxKernel.K.«averageDeposits».int o)
    let netInc := pos (TaxKernel.K.«netFinancialIncome».int o)
    let depCentsPerK := if g.year == 2025 then 31 else 27
    let limBp := if g.year == 2025 then 254 else 222
    [charge .cit s!"Nebraska financial institution tax" deposits id
       (fun x => min (x * depCentsPerK / 100000) (bpOf netInc limBp))
       (level := .state) (statute := s!"Neb. Rev. Stat. §§ 77-3803, 77-3804; {g.year}")]

-- snippet 22d5e0c5
-- USC-WV-22d5e0c5 | W. Va. Code § 22-15-11(a)(1)-(2)
def r_22d5e0c5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvSolidWasteFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateCents :=
      if g.year < 2025 then 175
      else if g.year == 2025 then (if TaxKernel.K.«preJuly2025».bool o then 175 else 275)
      else 275
    [charge .excise s!"West Virginia solid waste assessment fee" (pos (TaxKernel.K.«solidWasteTons».int o)) id
       (fun x => x * rateCents / 100)
       (level := .state) (statute := s!"W. Va. Code § 22-15-11(a)(1)-(2); {g.year}")]

-- snippet 260f04e8
-- USC-WV-260f04e8 | W. Va. Code §§ 11-27-9, 11-27-10a
def r_260f04e8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvHealthCareProviderTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let inpatient := pos (TaxKernel.K.«inpatientGrossReceipts».int o)
    let med := pos (TaxKernel.K.«medicaidMemberMonths».int o)
    let nonMed := pos (TaxKernel.K.«nonMedicaidMemberMonths».int o)
    let medTax :=
      (min med 250000 * 362600 +
       max (min med 500000 - 250000) 0 * 207200 +
       max (med - 500000) 0 * 10360) / 10000
    let nonMedTax :=
      (min nonMed 150000 * 2590 +
       max (nonMed - 150000) 0 * 1036) / 10000
    [charge .excise s!"West Virginia health care provider tax" (inpatient + med + nonMed) id
       (fun _ => bpOf inpatient 250 + medTax + nonMedTax)
       (level := .state) (statute := s!"W. Va. Code §§ 11-27-9, 11-27-10a; {g.year}")]

-- snippet 4c7176d2
-- USC-WV-4c7176d2 | W. Va. Code §§ 7-18-1, 7-18-2
def r_4c7176d2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvLocalHotelOccupancy» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rateRaw := pos (TaxKernel.K.«localRateBp».int o)
    let rateBp := if rateRaw > 0 then min rateRaw 600 else 300
    [charge .salesTax s!"West Virginia local hotel occupancy tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id
       (fun x => bpOf x rateBp)
       (level := .local) (statute := s!"W. Va. Code §§ 7-18-1, 7-18-2; {g.year}")]

-- snippet 4f21362e
-- USC-HI-4f21362e | HRS § 431:7-202
def r_4f21362e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiInsurancePremiumsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let life := pos (TaxKernel.K.«lifePremiums».int o)
    let surplus := pos (TaxKernel.K.«surplusLinesPremiums».int o)
    let marine := pos (TaxKernel.K.«oceanMarineProfit».int o)
    let other := pos (TaxKernel.K.«otherPremiums».int o)
    let credit := pos (TaxKernel.K.«regulatoryOversightCredit».int o)
    let totalBase := life + surplus + marine + other
    [charge .excise s!"Hawaii insurance premiums tax" totalBase id
       (fun _ =>
         let gross := life * 2750 / 100000 + surplus * 4680 / 100000 + marine * 8775 / 1000000 + other * 4265 / 100000
         max (gross - credit) 0)
       (level := .state) (statute := s!"HRS § 431:7-202; {g.year}")]

-- snippet 6092c98e
-- USC-NE-6092c98e | Neb. Rev. Stat. §§ 60-3,186, 77-2703
def r_6092c98e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neMotorVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let msrp := pos (TaxKernel.K.«vehicleMsrp».int o)
    let ageRaw := TaxKernel.K.«vehicleAgeYears».int o
    let age := if ageRaw > 0 then ageRaw else 1
    let baseTax :=
      if msrp <= 0 then 0
      else if msrp < 4000 then 25
      else if msrp < 6000 then 35
      else if msrp < 8000 then 45
      else if msrp < 10000 then 60
      else if msrp < 100000 then 100 + ((msrp - 10000) / 2000) * 40
      else 1900
    let agePct :=
      if age <= 1 then (if TaxKernel.K.«priorModelYear».bool o then 95 else 100)
      else if age == 2 then 90
      else if age == 3 then 80
      else if age == 4 then 70
      else if age == 5 then 60
      else if age == 6 then 51
      else if age == 7 then 42
      else if age == 8 then 33
      else if age == 9 then 24
      else if age <= 11 then 15
      else if age <= 13 then 7
      else 0
    let purchasePrice := pos (TaxKernel.K.«purchasePrice».int o)
    let localRateBp := min (pos (TaxKernel.K.«localRateBp».int o)) 200
    [charge .propertyRecurrent s!"Nebraska motor vehicle tax" (msrp + purchasePrice) id
       (fun _ => baseTax * agePct / 100 + bpOf purchasePrice (550 + localRateBp))
       (level := .local) (statute := s!"Neb. Rev. Stat. §§ 60-3,186, 77-2703; {g.year}")]

-- snippet 62783a63
-- USC-WV-62783a63 | W. Va. Code § 11-22-2
def r_62783a63 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let price := pos (TaxKernel.K.«price».int o)
    let countyCentsRaw := pos (TaxKernel.K.«countyCentsPer500».int o)
    let countyCents := if countyCentsRaw > 0 then min countyCentsRaw 110 else 55
    [charge .transactions s!"West Virginia real estate transfer tax" price id
       (fun x => if x <= 0 then 0 else ((x + 499) / 500) * (110 + countyCents) / 100 + 20)
       (level := .state) (statute := s!"W. Va. Code § 11-22-2; {g.year}")]

-- snippet 79535fc2
-- USC-WV-79535fc2 | W. Va. Code §§ 11-16-13, 60-3-9d
def r_79535fc2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvAlcoholTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beerGal := pos (TaxKernel.K.«beerGallons».int o)
    let liquorWine := pos (TaxKernel.K.«liquorWinePurchasePrice».int o)
    [charge .excise s!"West Virginia alcohol excise tax" (beerGal + liquorWine) id
       (fun _ => beerGal * 550 / 3100 + bpOf liquorWine 500)
       (level := .state) (statute := s!"W. Va. Code §§ 11-16-13, 60-3-9d; {g.year}")]

-- snippet 92b41ead
-- USC-NE-92b41ead | Neb. Rev. Stat. §§ 86-903, 81-1558, 81-15,163
def r_92b41ead (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neWirelessLitterRecycling» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let wireless := pos (TaxKernel.K.«prepaidWirelessSales».int o)
    let wirelessBp := if TaxKernel.K.«douglasCounty».bool o then 550 else 590
    let litterGross := pos (TaxKernel.K.«litterGrossProceeds».int o)
    let locs := pos (TaxKernel.K.«qualifyingLocations».int o)
    [charge .excise s!"Nebraska prepaid wireless, litter and recycling fee" (wireless + litterGross) id
       (fun _ => bpOf wireless wirelessBp + litterGross * 175 / 1000000 + locs * 25)
       (level := .state) (statute := s!"Neb. Rev. Stat. §§ 86-903, 81-1558, 81-15,163; {g.year}")]

-- snippet 9d91b6e1
-- USC-HI-9d91b6e1 | HRS Ch. 251
def r_9d91b6e1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiRentalVehicleSurcharge» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rentalDays := pos (TaxKernel.K.«rentalDays».int o)
    let carShareDays := pos (TaxKernel.K.«carShareDays».int o)
    let carShareHalfHours := pos (TaxKernel.K.«carShareHalfHours».int o)
    let largeTourMonths := pos (TaxKernel.K.«largeTourVehicleMonths».int o)
    let smallTourMonths := pos (TaxKernel.K.«smallTourVehicleMonths».int o)
    -- HRS 251-2 (a): "$5 a day"; "Beginning January 1, 2022, and each subsequent year on January 1 until December 31, 2027,
    -- the rental motor vehicle surcharge tax shall increase by $0.50": 2025 $7.00, 2026 $7.50, 2027 $8.00 (A23 law fix: 2025 was 750)
    let dayCents := if g.year >= 2027 then 800 else if g.year == 2026 then 750 else 700
    let baseUnits := rentalDays + carShareDays + carShareHalfHours + largeTourMonths + smallTourMonths
    [charge .excise s!"Hawaii rental motor vehicle surcharge" baseUnits id
       (fun _ => ((rentalDays + carShareDays) * dayCents + carShareHalfHours * 25) / 100 + largeTourMonths * 66 + smallTourMonths * 16)
       (level := .state) (statute := s!"HRS Ch. 251; {g.year}")]

-- snippet 9e2bd5ca
-- USC-WV-9e2bd5ca | W. Va. Code § 17A-10-3
def r_9e2bd5ca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let classA := pos (TaxKernel.K.«classAVehicles».int o)
    let truckW := pos (TaxKernel.K.«classBTruckWeightLbs».int o)
    -- 17A-10-3(a)(2) Class B, in cents; "or fraction of one thousand pounds" = ceiling on the excess weight:
    -- (A) 10,001-16,000 lb: "$28 plus $5 for each one thousand pounds ... exceeds ten thousand pounds"
    -- (B) >16,000 and <55,000 lb: "$78.50 plus $10 for each one thousand ... exceeds sixteen thousand pounds"
    -- (C) 55,000 lb or more: "$737.50 plus $15.75 for each one thousand ... exceeds fifty-five thousand pounds"
    let kOver (t : Int) : Int := (max (truckW - t) 0 + 999) / 1000
    let truckCents : Int :=
      if truckW <= 0 then 0
      else if truckW <= 16000 then 2800 + kOver 10000 * 500
      else if truckW < 55000 then 7850 + kOver 16000 * 1000
      else 73750 + kOver 55000 * 1575
    [charge .other s!"West Virginia vehicle registration fee" (classA + truckW) id
       (fun _ => (classA * 5000 + truckCents + 50) / 100)
       (level := .state) (statute := s!"W. Va. Code § 17A-10-3; {g.year}")]

-- snippet a06bab16
-- USC-HI-a06bab16 | HRS Ch. 244D
def r_a06bab16 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiLiquorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let spirits := pos (TaxKernel.K.«distilledSpiritsGallons».int o)
    let sparkling := pos (TaxKernel.K.«sparklingWineGallons».int o)
    let still := pos (TaxKernel.K.«stillWineGallons».int o)
    let cooler := pos (TaxKernel.K.«coolerGallons».int o)
    let beer := pos (TaxKernel.K.«beerGallons».int o)
    let draft := pos (TaxKernel.K.«draftBeerGallons».int o)
    let totalGal := spirits + sparkling + still + cooler + beer + draft
    [charge .excise s!"Hawaii liquor tax" totalGal id
       (fun _ => (spirits * 598 + sparkling * 212 + still * 138 + cooler * 85 + beer * 93 + draft * 54) / 100)
       (level := .state) (statute := s!"HRS Ch. 244D; {g.year}")]

-- snippet a7722c18
-- USC-WV-a7722c18 | W. Va. Code §§ 11-17-3, 11-17-4b
def r_a7722c18 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvTobaccoTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let otp := pos (TaxKernel.K.«otpWholesalePrice».int o)
    let ecigMl := pos (TaxKernel.K.«eCigLiquidMl».int o)
    [charge .excise s!"West Virginia tobacco tax" (packs + otp + ecigMl) id
       (fun _ => (packs * 1200 + ecigMl * 75) / 1000 + bpOf otp 1200)
       (level := .state) (statute := s!"W. Va. Code §§ 11-17-3, 11-17-4b; {g.year}")]

-- snippet b9ce5333
-- USC-HI-b9ce5333 | HRS Ch. 249
def r_b9ce5333 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiVehicleRoadUsage» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let miles := pos (TaxKernel.K.«evMiles».int o)
    let hiRuc :=
      if TaxKernel.K.«militaryExempt».bool o then 0
      else if TaxKernel.K.«flatOption».bool o then 50
      else min 50 (miles * 8 / 1000)
    let latePenalty :=
      if TaxKernel.K.«lateRenewal».bool o then (if TaxKernel.K.«commercial».bool o then 40 else 16) else 0
    [charge .other s!"Hawaii vehicle road usage charge" miles id
       (fun _ => hiRuc + latePenalty)
       (level := .state) (statute := s!"HRS Ch. 249; {g.year}")]

-- snippet d155fbaa
-- USC-HI-d155fbaa | HRS § 46-1.5; Ch. 237D; Ch. 237
def r_d155fbaa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiCountyLocalTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let tatReceipts := pos (TaxKernel.K.«transientAccommodationsReceipts».int o)
    let ctatRateRaw := pos (TaxKernel.K.«ctatRateBp».int o)
    let ctatRate := if ctatRateRaw > 0 then min ctatRateRaw 300 else 300
    let getSales := pos (TaxKernel.K.«getTaxableSales».int o)
    let getSurcharge := if g.year <= 2030 then bpOf getSales 50 else 0
    [charge .salesTax s!"Hawaii county local tax" (tatReceipts + getSales) id
       (fun _ => bpOf tatReceipts ctatRate + getSurcharge)
       (level := .local) (statute := s!"HRS § 46-1.5; Ch. 237D; Ch. 237; {g.year}")]

-- snippet e5ff1913
-- USC-HI-e5ff1913 | HRS Ch. 239
def r_e5ff1913 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiPublicServiceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let utilGross := pos (TaxKernel.K.«utilityGrossIncome».int o)
    let utilNet := pos (TaxKernel.K.«utilityNetIncome».int o)
    let carrierGross := pos (TaxKernel.K.«carrierGrossIncome».int o)
    let wholesaleGross := pos (TaxKernel.K.«wholesaleGrossIncome».int o)
    let airlineGross := pos (TaxKernel.K.«airlineGrossIncome».int o)
    let rawExcess := if utilGross > 0 then min 42000 (max 18850 (267500 * utilNet / utilGross - 21275)) else 18850
    let excessPpm := if TaxKernel.K.«countyPropertyExempt».bool o then rawExcess else if utilNet > 0 then rawExcess else 0
    let airlineBp := if TaxKernel.K.«studentFareSchedule».bool o then 300 else 400
    let totalGross := utilGross + carrierGross + wholesaleGross + airlineGross
    [charge .excise s!"Hawaii public service company tax" totalGross id
       (fun _ =>
         utilGross * (40000 + excessPpm) / 1000000 +
         bpOf carrierGross 535 +
         bpOf wholesaleGross 50 +
         bpOf airlineGross airlineBp)
       (level := .state) (statute := s!"HRS Ch. 239; {g.year}")]

-- snippet eb236722
-- USC-WV-eb236722 | W. Va. Code § 11-19-2
def r_eb236722 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvSoftDrinkTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let bottled := pos (TaxKernel.K.«bottledUnits».int o)
    let syrup := pos (TaxKernel.K.«syrupGallons».int o)
    let dryOz := pos (TaxKernel.K.«dryOunces».int o)
    [charge .excise s!"West Virginia soft drink tax" (bottled + syrup + dryOz) id
       (fun _ => (bottled + dryOz + syrup * 80) / 100)
       (level := .state) (statute := s!"W. Va. Code § 11-19-2; {g.year}")]

-- snippet f29b01ba
-- USC-HI-f29b01ba | HRS Ch. 241
def r_f29b01ba (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«hiFinancialCorpFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Hawaii financial corporation franchise tax" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => bpOf x 792)
       (level := .state) (statute := s!"HRS Ch. 241; {g.year}")]

-- snippet f939e84a
-- USC-WV-f939e84a | W. Va. Code § 11-14C-5
def r_f939e84a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wvMotorFuelTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let awpCents := max (TaxKernel.K.«avgWholesalePriceCents».int o) 304
    let rateTenThousandths := 2050 + awpCents * 5
    [charge .excise s!"West Virginia motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x => x * rateTenThousandths / 10000)
       (level := .state) (statute := s!"W. Va. Code § 11-14C-5; {g.year}")]

-- snippet 609d5873
-- USC-ND-609d5873 | N.D.C.C. § 57-02-27.2; § 57-02-27(1)(b); § 57-02-01(3)
-- Official source: https://ndlegis.gov/cencode/t57c02.pdf (2025/2026 NDCC)
-- "True and full value" of agricultural lands is the "capitalized average annual gross return"
-- (30% cropland, 20% sugar beets/potatoes, 25% grazing; 50% irrigated cropland additional expense;
-- divided by prices-paid index ratio and capitalized by 10-yr trimmed Agribank rate).
-- Assessed valuation = 50% of true and full value (§ 57-02-01(3)); taxable = 10% of assessed (§ 57-02-27(1)(b)).
def r_609d5873 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndAgLandProductivity» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let acres := pos (TaxKernel.K.«acres».int o)
    let trueFull :=
      if TaxKernel.K.«isInundated».bool o && acres >= 10 then
        pos (TaxKernel.K.«inundatedValuePerAcre».int o) * acres
      else
        let cropKind := (o.getObjValAs? String "cropKind").toOption.getD ""
        let rawReturn :=
          if pos (TaxKernel.K.«avgAnnualGrossReturnPerAcre».int o) > 0 then
            pos (TaxKernel.K.«avgAnnualGrossReturnPerAcre».int o)
          else
            let inc := pos (TaxKernel.K.«annualGrossIncomePerAcre».int o)
            let netInc := if TaxKernel.K.«isIrrigated».bool o then divR .halfUp (inc * 5000) 10000 else inc
            let shareBp :=
              if cropKind == "sugarBeetsPotatoes" then 2000
              else if cropKind == "grazing" then 2500
              else 3000
            divR .halfUp (netInc * shareBp) 10000
        let idxBp := let v := TaxKernel.K.«pricesPaidIndexRatioBp».int o; if v > 0 then v else 10000
        let adjReturn := divR .halfUp (rawReturn * 10000) idxBp
        let capBp := pos (TaxKernel.K.«capRateBp».int o)
        let valPerAcre := if capBp > 0 then divR .halfUp (adjReturn * 10000) capBp else 0
        valPerAcre * acres
    let assessed := divR .halfUp (trueFull * 5000) 10000
    let taxable := divR .halfUp (assessed * 1000) 10000
    let localMills := pos (TaxKernel.K.«localMills».int o)
    let localRateBp := pos (TaxKernel.K.«localRateBp».int o)
    [charge .propertyRecurrent s!"North Dakota agricultural land productivity property tax" taxable id
       (fun x => if localMills > 0 then divR .halfUp (x * localMills) 1000 else bpOf x localRateBp)
       (level := .local) (statute := s!"N.D.C.C. § 57-02-27.2; § 57-02-27(1)(b); {g.year}")]

-- snippet f05d77d0
-- USC-ND-f05d77d0 | N.D.C.C. §§ 57-15-01.2, 57-15-06, 57-15-08, 57-15-14, 57-15-14.2
-- Official source: https://ndlegis.gov/cencode/t57c15.pdf (2025/2026 NDCC)
-- § 57-15-01.2(1),(6)(b): 3% allowable percentage limit on district property tax dollars without voter
-- approval (greater of base year levy or adjusted year levy, plus 5-yr excess % carryforward).
-- General fund mill caps: county 60 mills (§ 57-15-06), city 105 mills + up to 10 voted (§ 57-15-08),
-- school district 60+10 = 70 mills general fund (§ 57-15-14.2(1)-(2)) plus voter-approved excess (§ 57-15-14).
def r_f05d77d0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndPropertyLevyLimitation» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let taxable :=
      let tv := pos (TaxKernel.K.«taxableValue».int o)
      if tv > 0 then tv
      else
        let pctBp := if TaxKernel.K.«isResidential».bool o then 900 else 1000
        divR .halfUp (pos (TaxKernel.K.«assessedValue».int o) * pctBp) 10000
    let dt := (o.getObjValAs? String "districtType").toOption.getD ""
    let mills := pos (TaxKernel.K.«localMills».int o)
    let extraVoted := pos (TaxKernel.K.«voterApprovedExtraMills».int o)
    let cappedMills :=
      if dt == "county" then min mills (60 + extraVoted)
      else if dt == "city" then min mills (105 + min extraVoted 10)
      else if dt == "school" then min mills (70 + extraVoted)
      else mills
    let millTax := divR .halfUp (taxable * cappedMills) 1000
    let refLevy := max (pos (TaxKernel.K.«baseYearLevy».int o)) (pos (TaxKernel.K.«adjustedYearLevy».int o))
    let distTv := pos (TaxKernel.K.«districtTaxableValue».int o)
    let dollarCappedTax :=
      if !TaxKernel.K.«voterApprovedCapOverride».bool o && distTv > 0 && refLevy > 0 then
        let maxDistLevy := divR .halfUp (refLevy * (10000 + 300 + pos (TaxKernel.K.«carryforwardBp».int o))) 10000
        min millTax (divR .halfUp (taxable * maxDistLevy) distTv)
      else millTax
    let exemptTax := divR .halfUp (taxable * pos (TaxKernel.K.«exemptMills».int o)) 1000
    [charge .propertyRecurrent s!"North Dakota property tax under levy limitation" taxable id
       (fun _ => dollarCappedTax + exemptTax)
       (level := .local) (statute := s!"N.D.C.C. §§ 57-15-01.2, 57-15-06, 57-15-08, 57-15-14.2; {g.year}")]

-- snippet cce461c8
-- USC-ND-cce461c8 | N.D.C.C. §§ 57-55-04, 57-55-05, 57-55-10
-- Official source: https://ndlegis.gov/cencode/t57c55.pdf (2025/2026 NDCC)
-- Mobile home tax in lieu of property tax: taxable valuation = assessed value (50% true & full)
-- times § 57-02-27 percentage (9% residential / 10% commercial), taxed at preceding year's local
-- total mill levies, prorated by remaining months/12; exemptions under § 57-55-10.
def r_cce461c8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndMobileHomeTax» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let exempt :=
      TaxKernel.K.«isPermanentFoundation».bool o ||
      TaxKernel.K.«isNonresidentMilitary».bool o ||
      TaxKernel.K.«isWelfareRecipient».bool o ||
      TaxKernel.K.«isDisabledVeteranExempt».bool o ||
      TaxKernel.K.«isDisabledOrBlindExempt».bool o ||
      TaxKernel.K.«isRecreationalTrailer».bool o ||
      TaxKernel.K.«isHomesteadExempt».bool o
    let assessed := divR .halfUp (pos (TaxKernel.K.«mobileHomeValue».int o) * 5000) 10000
    let pctBp := if TaxKernel.K.«isCommercial».bool o then 1000 else 900
    let taxable := pos (divR .halfUp (assessed * pctBp) 10000 - pos (TaxKernel.K.«homesteadTaxableReduction».int o))
    let fullYear := divR .halfUp (taxable * pos (TaxKernel.K.«priorYearMills».int o)) 1000
    let months := let m := TaxKernel.K.«monthsRemaining».int o; if m <= 0 then 12 else min m 12
    let due := if exempt then 0 else divR .halfUp (fullYear * months) 12
    [charge .propertyRecurrent s!"North Dakota mobile home tax" taxable id
       (fun _ => due)
       (level := .local) (statute := s!"N.D.C.C. §§ 57-55-04, 57-55-05, 57-55-10; {g.year}")]

-- snippet 86a3e24d
-- USC-US-CITY-86a3e24d | City of Hartford FY 2025-26 & FY 2026-27 Tax Levy Ordinances (Adopted Substitutes 139628 & 158986)
-- Held official copies ct_hartford_council_agenda_26.1.body (SHA256 090854d6...): Columbia St SSD 3.07 mills,
-- Park St SSD 3.5 mills, Hartford BID 1.6648 mills, Parkville SSD 2.0 mills (contingent on referendum);
-- ct_hartford_council_agenda_27.1.body (SHA256 665ab362...): Columbia St SSD 2.30 mills, Park St SSD 3.5 mills,
-- Hartford BID 1.7294 mills, Parkville SSD omitted. Guarded to TY 2026 and explicit Hartford SSD input.
def hartfordHasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

def hartfordSsdRate10k (fy district : String) (referendumApproved : Bool) : Int :=
  let d := district.toLower
  let f := fy.toLower
  let is2627 := f == "" || f == "2026-27" || f == "2027" || f == "fy27" || f == "fy2026-27"
  if hartfordHasSub d "columbia" then
    if is2627 then 23000 else 30700
  else if hartfordHasSub d "park st" || d == "park" then
    35000
  else if hartfordHasSub d "bid" || hartfordHasSub d "business improvement" then
    if is2627 then 17294 else 16648
  else if hartfordHasSub d "parkville" then
    if is2627 then 0 else if referendumApproved then 20000 else 0
  else 0

def r_86a3e24d (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let direct : Option Json :=
    if (TaxKernel.K.«usState».str g.household.raw).toUpper == "CT" &&
       (TaxKernel.K.«city».str g.household.raw).toLower == "hartford" &&
       TaxKernel.K.«district».str g.household.raw != "" then
      some g.household.raw
    else none
  match (input g TaxKernel.K.«ctHartfordSsd»).orElse (fun _ => direct) with
  | none => []
  | some o =>
    let district := TaxKernel.K.«district».str o
    let fy := TaxKernel.K.«fy».str o
    let b1 := pos (TaxKernel.K.«assessedValue».int o)
    let b := if b1 > 0 then b1 else pos (TaxKernel.K.«assessed».int o)
    let r10k := hartfordSsdRate10k fy district (TaxKernel.K.«referendumApproved».bool o)
    if b == 0 || r10k == 0 then [] else
    [charge .propertyRecurrent s!"Hartford Special Services District levy ({district})" b id
       (fun x => divR .halfUp (x * r10k) 10000000)
       (level := .local) (statute := s!"City of Hartford Tax Levy Ordinance (Adopted Substitutes 139628/158986); {if fy == "" then "FY 2026-27" else fy}; {district}; {g.year}")]

def family : Family :=
  { name := "1200 usb3g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_014768f0 g ++ r_02e28704 g ++ r_033b9d5a g ++ r_03a4d20a g ++ r_03bbb193 g ++ r_03cbfead g ++ r_04842ac9 g ++ r_04dad652 g ++ r_0611cd4f g ++ r_06366b28 g ++ r_06aea0c0 g ++ r_06c9c727 g ++ r_08302dd1 g ++ r_08981f73 g ++ r_0a23841f g ++ r_0b2f5ff1 g ++ r_0de9a86d g ++ r_108f2769 g ++ r_1202a976 g ++ r_12fe14fa g ++ r_1393e6da g ++ r_143c0ec1 g ++ r_179b9ead g ++ r_18f214fc g ++ r_19506a39 g ++ r_197adeb5 g ++ r_19f86792 g ++ r_1b1a8ff8 g ++ r_1ba5d40a g ++ r_1d8bd019 g ++ r_1dc46b73 g ++ r_1e7cde26 g ++ r_20324099 g ++ r_22f9b533 g ++ r_230f23eb g ++ r_24333ff5 g ++ r_260cd238 g ++ r_29f98643 g ++ r_2a2d53cb g ++ r_2b1d065d g ++ r_2c0680e1 g ++ r_2c288824 g ++ r_2c40e45c g ++ r_2cc5fa30 g ++ r_2cf564ac g ++ r_2f7de211 g ++ r_2fe87839 g ++ r_30497270 g ++ r_3134f796 g ++ r_31d2789e g ++ r_339d170d g ++ r_35f154f3 g ++ r_37db4d43 g ++ r_387a5399 g ++ r_39079f2b g ++ r_3a25f896 g ++ r_3a7f31d3 g ++ r_3c4db687 g ++ r_3ca537fa g ++ r_3e2d6145 g ++ r_3f54e13d g ++ r_406aac44 g ++ r_41400058 g ++ r_41cb83f6 g ++ r_45ef5b33 g ++ r_478b92cc g ++ r_4960acca g ++ r_4afe850f g ++ r_4c672a4c g ++ r_4d147ba2 g ++ r_4f5c91f8 g ++ r_4fa07d9b g ++ r_4fcb64c1 g ++ r_4ff2b69b g ++ r_513633e9 g ++ r_52d24cd2 g ++ r_540f072a g ++ r_546fcde0 g ++ r_54a03e94 g ++ r_54d2b25b g ++ r_55a51ef7 g ++ r_563b8730 g ++ r_56625a42 g ++ r_56f4cdf1 g ++ r_57b31b4f g ++ r_581fadc9 g ++ r_590a8211 g ++ r_5a1f6a56 g ++ r_5c833bed g ++ r_5e066147 g ++ r_634a4bcc g ++ r_654c4422 g ++ r_66740b7b g ++ r_6c7092b1 g ++ r_6c9e2fef g ++ r_6cf230b9 g ++ r_6e7fa276 g ++ r_6f6f7ee7 g ++ r_70287530 g ++ r_735adc7b g ++ r_739ed285 g ++ r_7553a9c5 g ++ r_75acfb65 g ++ r_7690602f g ++ r_7b764bdc g ++ r_7c217ad1 g ++ r_7c32c3cf g ++ r_7d345b9d g ++ r_7d6cf984 g ++ r_7e3dba9c g ++ r_80634db8 g ++ r_8284cbec g ++ r_82dd282b g ++ r_834a2088 g ++ r_84fad157 g ++ r_86665f97 g ++ r_87054fc3 g ++ r_87659a12 g ++ r_888cd4d1 g ++ r_88d7cec0 g ++ r_88ee2948 g ++ r_8abf477a g ++ r_8b270b1d g ++ r_8bf2061c g ++ r_8c318a79 g ++ r_8cf5f7f0 g ++ r_8d402464 g ++ r_8e03b941 g ++ r_8e6a51de g ++ r_8f065dfc g ++ r_9108a43a g ++ r_910ad5e4 g ++ r_9166cca6 g ++ r_9226880f g ++ r_93477c27 g ++ r_9414ac45 g ++ r_943cacc0 g ++ r_951899f9 g ++ r_96578aed g ++ r_98231b2c g ++ r_98458458 g ++ r_99f06e43 g ++ r_9b31fefb g ++ r_9cfd76da g ++ r_9ee483fa g ++ r_9f325b1c g ++ r_9fa224a5 g ++ r_9fe66c72 g ++ r_a040888c g ++ r_a06aef64 g ++ r_a2fd4b50 g ++ r_a5f9042e g ++ r_a72b48bd g ++ r_a73e7298 g ++ r_a88f44ee g ++ r_a9b03d7d g ++ r_ab08e66e g ++ r_ab1f1e34 g ++ r_ab78cd24 g ++ r_ad6bb789 g ++ r_ae670279 g ++ r_aef14d11 g ++ r_aefba536 g ++ r_aeff330e g ++ r_afd5c8f5 g ++ r_b07012a9 g ++ r_b0eca14e g ++ r_b295bef2 g ++ r_b708b1c1 g ++ r_b88e4198 g ++ r_b96b5898 g ++ r_bb168413 g ++ r_bdde4895 g ++ r_bea0a5a8 g ++ r_bf5a5b88 g ++ r_bfca038d g ++ r_bfe73749 g ++ r_c094d7f9 g ++ r_c2138360 g ++ r_c3b42e4b g ++ r_c3cdda5b g ++ r_c428163a g ++ r_c8f51bae g ++ r_c910a2f7 g ++ r_c97298a9 g ++ r_c9b6e790 g ++ r_c9bb3631 g ++ r_ca404fe3 g ++ r_cc16c188 g ++ r_cc3a179b g ++ r_cf2a31da g ++ r_cfc2cd5f g ++ r_d3939f0e g ++ r_d5000071 g ++ r_d66970d5 g ++ r_d72bfce9 g ++ r_d7e2df73 g ++ r_d862e401 g ++ r_d99885dc g ++ r_dc46ba4a g ++ r_dd7501e1 g ++ r_ddf109ae g ++ r_de09112a g ++ r_de457282 g ++ r_de6e8eb0 g ++ r_df252ec2 g ++ r_e020b50a g ++ r_e0fcf674 g ++ r_e1142a6a g ++ r_e2ad7f33 g ++ r_e3102302 g ++ r_e7afc537 g ++ r_ebc11fde g ++ r_ed76e9bb g ++ r_edc0a7e0 g ++ r_eeec4701 g ++ r_eef3a987 g ++ r_efb4728a g ++ r_f157a940 g ++ r_f2728384 g ++ r_f305e858 g ++ r_f330b1fe g ++ r_f390d207 g ++ r_f9cc89ba g ++ r_fa900e3e g ++ r_fb5f297b g ++ r_fe0e9812 g ++ r_fe433630 g ++ r_feee1383 g ++ r_ff3feb7e g ++ r_fff27108 g ++ r_09ff3249 g ++ r_14028b4f g ++ r_1e3c062e g ++ r_22d5e0c5 g ++ r_260f04e8 g ++ r_4c7176d2 g ++ r_4f21362e g ++ r_6092c98e g ++ r_62783a63 g ++ r_79535fc2 g ++ r_92b41ead g ++ r_9d91b6e1 g ++ r_9e2bd5ca g ++ r_a06bab16 g ++ r_a7722c18 g ++ r_b9ce5333 g ++ r_d155fbaa g ++ r_e5ff1913 g ++ r_eb236722 g ++ r_f29b01ba g ++ r_f939e84a g ++ r_609d5873 g ++ r_f05d77d0 g ++ r_cce461c8 g ++ r_86a3e24d g }

def families : List Family := [family]

end UsGlobal.Usb3gTaxes

import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# GA, VA, MI, AZ, IN: rules added by builder usb2g (30 Nov 2026)

Rows from uscov/TODO.tsv. Every rule here charges only when its input key is present on the household, the
line or the company, so lines without the key are unchanged. Quote each provision in a comment above its rule.

| Key | Provision |
|---|---|
-/
namespace UsGlobal.Usb2gTaxes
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

/-! ## Rules: assembled by uscov/assemble.py; snippets in rowtasks/usb2g/ -/

-- snippet 00320039
-- USC-VA-00320039 | Va. Code Ann. § 58.1-3706(A)-(B)
def r_00320039 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaBpolLicense» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Virginia local BPOL license tax" (pos (TaxKernel.K.«grossReceipts».int o)) id
       (fun x =>
         let rate := if TaxKernel.K.«contracting».bool o then 16
           else if TaxKernel.K.«financialProf».bool o then 58
           else if TaxKernel.K.«repair».bool o then 36
           else 20
         x * rate / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-3706(A)-(B); {g.year}")]

-- snippet 01934b2c
-- USC-GA-01934b2c | O.C.G.A. § 48-8-3(57)
def r_01934b2c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaSalesFoodExempt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia state sales tax food exemption" (pos (TaxKernel.K.«retailSales».int o - TaxKernel.K.«exemptGroceries».int o)) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-3(57): 4% state sales tax with home food exemption; {g.year}")]

-- snippet 07426512
-- USC-AZ-07426512 | A.R.S. § 43-1111
def r_07426512 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azCorporateMinimum» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arizona corporate minimum tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => max (x * 490 / 10000) 50)
       (level := .state) (statute := s!"A.R.S. § 43-1111: $50 corporate minimum tax; {g.year}")]

-- snippet 07bb53a0
-- USC-AZ-07bb53a0 | A.R.S. § 28-5801(C)-(E)
def r_07bb53a0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azFlatVlt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona flat trailer and ATV license tax" (pos (TaxKernel.K.«weightLbs».int o)) id (fun x =>
      if TaxKernel.K.«isAtv».bool o then (if x <= 2500 then 3 else 0)
      else if x <= 10000 then (if TaxKernel.K.«initialRegistration».bool o then 105 else 70)
      else if TaxKernel.K.«initialRegistration».bool o then 555
      else if TaxKernel.K.«ageYears».int o < 6 then 355 else 100)
       (level := .state) (statute := s!"A.R.S. § 28-5801(C)-(E): flat VLT for noncommercial trailers and ATVs; {g.year}")]

-- snippet 0894acd2
-- USC-IN-0894acd2 | DOR Rates, Fees & Penalties (UST & HazChem)
def r_0894acd2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inUstFees» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    (if TaxKernel.K.«undergroundStorageTanks».int o > 0 then
      [charge .excise s!"Indiana underground storage tank fee" (pos (TaxKernel.K.«undergroundStorageTanks».int o)) id (fun x => x * 200)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else []) ++
    (if TaxKernel.K.«petroleumTanks».int o > 0 then
      [charge .excise s!"Indiana petroleum storage tank fee" (pos (TaxKernel.K.«petroleumTanks».int o)) id (fun x => x * 90)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else []) ++
    (if TaxKernel.K.«otherRegulatedTanks».int o > 0 then
      [charge .excise s!"Indiana regulated-substance tank fee" (pos (TaxKernel.K.«otherRegulatedTanks».int o)) id (fun x => x * 45)
         (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties (UST); {g.year}")]
     else [])

-- snippet 0adf8649
-- USC-SD-0adf8649 | S.D. Codified Laws ch. 10-52A
def r_0adf8649 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdMunicipalGrossReceiptsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota municipal gross receipts tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"S.D. Codified Laws ch. 10-52A; {g.year}")]

-- snippet 0d335b5b
-- USC-SD-0d335b5b | S.D. Codified Laws § 32-5B-1
def r_0d335b5b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdMotorVehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota motor vehicle excise tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 32-5B-1; {g.year}")]

-- USC-AZ-f9aaf12f | A.R.S. §§ 43-1111(5), 43-1139(A)(7), 43-1139(B), 43-1168(A)-(B) (TY 2026)
-- A.R.S. § 43-1111(5): "greater of fifty dollars or: ... 4.9 per cent of net income"
-- A.R.S. § 43-1139(A)(7): election between (a) (property + payroll + 2*sales)/4 or (b) 100% single sales factor;
--   (B): air commerce (>= 50% gross income from air commerce) apportions by Arizona revenue miles / total revenue miles.
-- A.R.S. § 43-1168(A)(1)(b)-(c), (B): R&D credit for TY beginning before Dec 31, 2030 = 24% of first $2,500,000 of
--   qualified research excess + basic research payments, plus 15% over $2,500,000 ($600,000 + 15% of excess); nonrefundable.
private def azRatioE8 (num den : Int) : Int :=
  if den <= 0 then 0 else divR .halfUp (pos num * 100000000) den

def r_az_f9aaf12f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azCorporateApportionment» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let bizInc := pos (TaxKernel.K.«businessIncome».int o)
    let nonBizAz := pos (TaxKernel.K.«nonbusinessAzIncome».int o)
    let appE8 :=
      if TaxKernel.K.«isAirCommerce».bool o then
        azRatioE8 (TaxKernel.K.«azRevenueMiles».int o) (TaxKernel.K.«totalRevenueMiles».int o)
      else if TaxKernel.K.«singleSalesElection».bool o then
        azRatioE8 (TaxKernel.K.«azSales».int o) (TaxKernel.K.«totalSales».int o)
      else
        let tp := TaxKernel.K.«totalProperty».int o
        let tpay := TaxKernel.K.«totalPayroll».int o
        let ts := TaxKernel.K.«totalSales».int o
        let w := (if tp > 0 then 1 else 0) + (if tpay > 0 then 1 else 0) + (if ts > 0 then 2 else 0)
        if w <= 0 then 0
        else divR .halfUp
          (azRatioE8 (TaxKernel.K.«azProperty».int o) tp + azRatioE8 (TaxKernel.K.«azPayroll».int o) tpay + 2 * azRatioE8 (TaxKernel.K.«azSales».int o) ts) w
    let azInc := divR .halfUp (bizInc * appE8) 100000000 + nonBizAz
    let grossTax := max 50 (divR .halfUp (azInc * 49) 1000)
    let rdBase := pos (TaxKernel.K.«qualifiedResearchExcess».int o) + pos (TaxKernel.K.«basicResearchPayments».int o)
    let rdCredit :=
      if rdBase <= 2500000 then divR .halfUp (rdBase * 24) 100
      else 600000 + divR .halfUp ((rdBase - 2500000) * 15) 100
    let netTax := max 50 (pos (grossTax - rdCredit))
    [charge .cit "Arizona corporate income tax (apportioned)" azInc id (fun _ => netTax)
       (level := .state)
       (statute := s!"A.R.S. §§ 43-1111(5), 43-1139(A)(7)/(B), 43-1168(A)-(B): 4.9% ($50 min), apportionment & R&D credit; {g.year}")]

-- USC-AZ-a5154526 | A.R.S. §§ 23-622(A), (B)(1)(b), (B)(2)-(16), (C), (D), 23-728, 23-729 (TY 2026)
-- A.R.S. § 23-622(B)(1)(b): excludes remuneration in excess of "$8,000 paid in the 2023 calendar year or in a calendar year thereafter".
-- A.R.S. § 23-622(B)(9)(b): includes reported tips; excludes unreported tips; (B)(3)-(16), (D): excludes IRC § 3306(b) FUTA exclusions.
-- A.R.S. § 23-622(C)(1)-(3): includes 401(k) elective deferrals, IRC § 414(h)(2) pick-up deferrals, and nonqualified deferred compensation.
-- A.R.S. § 23-729: new-employer reduced rate "two per cent" (200 bp); § 23-728 standard rate 5.4% (540 bp); experienced rate via rateBp.
def r_az_a5154526 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azUiWages» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let gross := pos (pos (TaxKernel.K.«baseWages».int o) + pos (TaxKernel.K.«reportedTips».int o)
      + pos (TaxKernel.K.«defer401k».int o) + pos (TaxKernel.K.«defer414h».int o)
      + pos (TaxKernel.K.«nonqualDeferred».int o) - pos (TaxKernel.K.«futaExcluded».int o))
    let capRem := pos (8000 - pos (TaxKernel.K.«priorStateUiWages».int o))
    let taxable := min gross capRem
    let rateBp := if TaxKernel.K.«rateBp».has o then pos (TaxKernel.K.«rateBp».int o) else 200
    let due := divR .halfUp (taxable * rateBp) 10000
    [charge .sscEmployer "Arizona unemployment insurance (UI wage base)" taxable id (fun _ => due)
       (level := .state)
       (statute := s!"A.R.S. §§ 23-622(A)-(D), 23-729: $8,000 UI wage cap, tips/401(k)/414(h) included, FUTA § 3306(b) excluded; {g.year}")]

-- USC-AZ-2adc5706 | A.R.S. §§ 42-15003, 15-972(B),(D),(E), 42-11111(C)-(J),(N); Ariz. Const. Art. 9 § 18 (TY 2026)
-- A.R.S. § 42-15003: Class 3 residential assessed valuation = 10% of limited property value. State rate = $0 (Laws 1996 / Laws 2022 Ch. 317).
-- A.R.S. § 42-11111(C),(F): 100% service-connected disabled veteran / TDIU (or surviving spouse) primary residence fully exempt.
-- A.R.S. § 42-11111(D),(G): <100% service-connected or nonservice-connected disabled veteran exemption = base ($4,188 statutory, indexed under (H)(1)) * disability%.
-- A.R.S. § 42-11111(E),(J): widow/widower or totally disabled exemption = base ($4,188) if totalAssessment <= $28,459 (indexed under (H)(2)) and income <= $34,901 ($41,870 with minor/disabled child).
-- A.R.S. § 15-972(B),(D): homeowner rebate = min(50% of QTR, 50% of primary school rate) * NAV, capped at $600 per parcel.
-- A.R.S. § 15-972(E) & Ariz. Const. Art. 9 § 18: total primary property tax on residential property capped at 1% of corresponding LPV.
def r_az_2adc5706 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azResidentialProperty» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let lpv := pos (TaxKernel.K.«limitedPropertyValue».int o)
    let assessed := divR .halfUp (lpv * 10) 100
    let exBase := if TaxKernel.K.«exemptionBase».has o then pos (TaxKernel.K.«exemptionBase».int o) else 4188
    let assessLim := if TaxKernel.K.«assessmentLimit».has o then pos (TaxKernel.K.«assessmentLimit».int o) else 28459
    let incLim :=
      if TaxKernel.K.«incomeLimit».has o then pos (TaxKernel.K.«incomeLimit».int o)
      else if TaxKernel.K.«hasMinorOrDisabledChild».bool o then 41870 else 34901
    let exemption :=
      if TaxKernel.K.«disabledVet100».bool o then assessed
      else if TaxKernel.K.«veteranDisabilityPct».int o > 0 then
        let pct := min 100 (pos (TaxKernel.K.«veteranDisabilityPct».int o))
        divR .halfUp (exBase * pct) 100
      else if TaxKernel.K.«widowOrDisabled».bool o then
        let totAss := if TaxKernel.K.«totalAssessment».has o then pos (TaxKernel.K.«totalAssessment».int o) else assessed
        if totAss <= assessLim && pos (TaxKernel.K.«householdIncome».int o) <= incLim then exBase else 0
      else 0
    let nav := pos (assessed - exemption)
    let priSchoolRate := pos (TaxKernel.K.«primarySchoolRatePer100Cents».int o)
    let qtrRate := if TaxKernel.K.«qtrPer100Cents».has o then pos (TaxKernel.K.«qtrPer100Cents».int o) else priSchoolRate
    let otherPriRate := pos (TaxKernel.K.«otherPrimaryRatePer100Cents».int o)
    let secRate := pos (TaxKernel.K.«secondaryRatePer100Cents».int o)
    let grossPriSchool := divR .halfUp (nav * priSchoolRate) 10000
    let rebateRate := min (divR .halfUp qtrRate 2) (divR .halfUp priSchoolRate 2)
    let rebate := min 600 (divR .halfUp (nav * rebateRate) 10000)
    let otherPri := divR .halfUp (nav * otherPriRate) 10000
    let priBeforeCap := pos (grossPriSchool - rebate) + otherPri
    let cap1Pct := divR .halfUp (nav * 10) 100
    let priTax := min priBeforeCap cap1Pct
    let secTax := divR .halfUp (nav * secRate) 10000
    let totalTax := priTax + secTax
    [charge .propertyRecurrent "Arizona Class 3 residential property tax" nav id (fun _ => totalTax)
       (level := .local)
       (statute := s!"A.R.S. §§ 42-15003, 15-972(B)/(D)/(E), 42-11111(C)-(J); Ariz. Const. Art. 9 § 18; {g.year}")]

-- snippet 12a66952
-- USC-AZ-12a66952 | A.R.S. § 43-1111(5)
def r_12a66952 (g : CanonGlobal) : List Charge :=
  (match input g TaxKernel.K.«azCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Arizona corporate income tax" (pos (TaxKernel.K.«netIncome».int o)) id (fun x => x * 490 / 10000)
       (level := .state) (statute := s!"A.R.S. § 43-1111: 4.9% corporate income tax; {g.year}")])
  ++ r_az_f9aaf12f g ++ r_az_a5154526 g ++ r_az_2adc5706 g

-- snippet 1659ce54
-- USC-WY-1659ce54 | W.S. 39-15-105(a)(v)(E)
def r_1659ce54 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyAlternativeFuelSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming alternative fuel sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if g.year >= 2026 && !TaxKernel.K.«beforeJuly2026».bool o then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(v)(E); {g.year}")]

-- snippet 16e42f2f
-- USC-AL-16e42f2f | Ala. Code § 40-23-61(a)
def r_16e42f2f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alGeneralUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama general state use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(a); {g.year}")]

-- snippet 172e917b
-- USC-US-CNTY-172e917b | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_172e917b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoCountyLevy2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS FY2025-26 general ad valorem levy" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 3425 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 1b0b0099
-- USC-AL-1b0b0099 | Ala. Code § 40-23-2(6) (HB386)
def r_1b0b0099 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alGroceryFoodSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama grocery food sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let rate := if g.year == 2025 && TaxKernel.K.«month».int o < 9 then 300 else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(6); {g.year}")]

-- snippet 1c1cf914
-- USC-WI-1c1cf914 | Wis. Stat. § 139.76
def r_1c1cf914 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiTobaccoTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin tobacco products tax" (pos (TaxKernel.K.«tobaccoWholesaleDollars».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«moistSnuff».bool o then 10000 else 7100))
       (level := .state) (statute := s!"Wis. Stat. § 139.76(1); {g.year}")]

-- snippet 1cb7d160
-- USC-AZ-1cb7d160 | A.R.S. § 42-3052(4)
def r_1cb7d160 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azMaltLiquorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona malt liquor luxury tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 16 / 100)
       (level := .state) (statute := s!"A.R.S. § 42-3052(4): $0.16/gal malt liquor or cider; {g.year}")]

-- snippet 1d1ce27b
-- USC-IN-1d1ce27b | IN BMV Excise Tax Information (Military Vehicles)
def r_1d1ce27b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inMilitaryVehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana military vehicle excise tax" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x => x * 8)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $8.00 military vehicle flat annual excise tax; {g.year}")]

-- snippet 22361f17
-- USC-RI-22361f17 | R.I. Gen. Laws § 44-18-18
def r_22361f17 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«riSalesUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Rhode Island sales and use tax" (pos (TaxKernel.K.«taxablePurchases».int o)) id (fun x => bpOf x 700)
       (level := .state) (statute := s!"R.I. Gen. Laws § 44-18-18: 7% sales and use tax; {g.year}")]

-- snippet 23c506e9
-- USC-IN-23c506e9 | DOR Rates, Fees & Penalties (Prepaid Wireless)
def r_23c506e9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inPrepaidWireless» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana prepaid wireless charge" (pos (TaxKernel.K.«transactions».int o)) id (fun x => x * 1)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $1.00 per prepaid wireless retail transaction; {g.year}")]

-- snippet 23c70b55
-- USC-GA-23c70b55 | O.C.G.A. § 48-9-3
def r_23c70b55 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaMotorFuel» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gasRate := if g.year == 2025 then 331 else 333
    let dieselRate := if g.year == 2025 then 371 else 373
    [charge .excise s!"Georgia gasoline excise tax" (pos (TaxKernel.K.«gasolineGallons».int o)) id (fun x => x * gasRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{gasRate}/gal; {g.year}"),
     charge .excise s!"Georgia diesel excise tax" (pos (TaxKernel.K.«dieselGallons».int o)) id (fun x => x * dieselRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{dieselRate}/gal; {g.year}"),
     charge .excise s!"Georgia aviation gasoline excise tax" (pos (TaxKernel.K.«aviationGallons».int o)) id (fun x => x / 100)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.010/gal; {g.year}"),
     charge .excise s!"Georgia LPG excise tax" (pos (TaxKernel.K.«lpgGallons».int o)) id (fun x => x * gasRate / 1000)
       (level := .state) (statute := s!"O.C.G.A. § 48-9-3: $0.{gasRate}/gal; {g.year}")]

-- snippet 24b28815 (updated for USC-DE-ebb7f273: 30 Del. C. § 3001(5) trade-in / 60-day private-sale credit)
-- USC-DE-24b28815 | 30 Del. C. § 3002(b)-(c)
-- USC-DE-ebb7f273 | 30 Del. C. § 3001(5): purchase price = gross purchase price less trade-in/allowance;
--   if no trade-in, credit allowed for 1 privately sold previously owned vehicle sold within 60 days prior
--   to or subsequent to Delaware title issuance (subsequent-sale credit application within 30 calendar days
--   after the sale; statutory text verified in held 30 Del. C. Ch. 30 copy).
def r_24b28815 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehicleDocFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let grossPrice := pos (TaxKernel.K.«price».int o)
    let tradeIn := pos (TaxKernel.K.«tradeIn».int o (TaxKernel.K.«tradeInAllowance».int o))
    let privSale := pos (TaxKernel.K.«privateSalePrice».int o (TaxKernel.K.«privateSaleCredit».int o))
    let daysBefore := TaxKernel.K.«daysBeforeTitling».int o 0
    let daysAfter := TaxKernel.K.«daysAfterTitling».int o 0
    let daysFrom := TaxKernel.K.«daysFromTitling».int o 0
    let isSubseq := daysAfter > 0 || TaxKernel.K.«subsequentSale».bool o
    let claimDays := TaxKernel.K.«claimDaysAfterSale».int o 0
    let privOk := tradeIn == 0 && privSale > 0
      && daysBefore <= 60 && daysAfter <= 60 && daysFrom >= -60 && daysFrom <= 60
      && (!isSubseq || claimDays <= 30)
    let creditAmt := if tradeIn > 0 then tradeIn else if privOk then privSale else 0
    let netPrice := pos (grossPrice - creditAmt)
    [charge .transactions s!"Delaware motor vehicle document fee" netPrice id
       (fun x =>
         if x < 400 then 8
         else if x <= 500 then 14
         else
           let rateCents := if TaxKernel.K.«mobileHome».bool o then 375 else 525
           (1375 + ((x - 500 + 99) / 100) * rateCents + 50) / 100)
       (level := .state) (statute := s!"30 Del. C. §§ 3001(5), 3002(c); {g.year}")]

-- snippet 257647af
-- USC-AZ-257647af | A.R.S. § 42-5010(A)(4)
def r_257647af (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTptCommercialLease» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona commercial lease TPT" (pos (TaxKernel.K.«grossIncome».int o)) id (fun _ => 0)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(4): 0% commercial lease TPT; {g.year}")]

-- snippet 259e150a
-- USC-SD-259e150a | S.D. Codified Laws § 10-46E-1
def r_259e150a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdFarmMachineryExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota farm machinery excise tax"
       (pos (TaxKernel.K.«price».int o - max (TaxKernel.K.«tradeInValue».int o) 0)) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-46E-1; {g.year}")]

-- snippet 28725cfa
-- USC-AL-28725cfa | Ala. Code § 40-23-62
def r_28725cfa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alUseTaxExemptions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«salesTaxPaid@flag».bool o || TaxKernel.K.«nonresidentTempUse».bool o || TaxKernel.K.«religiousPublication».bool o || TaxKernel.K.«exemptStatute».bool o
    [charge .salesTax s!"Alabama use tax with exemptions" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if exempt then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-62; {g.year}")]

-- snippet 30516870
-- USC-WY-30516870 | W.S. 39-15-203(a)(i), 39-15-204(a)(i)
def r_30516870 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyCountyGeneralSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming county general purpose sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(i), 39-15-204(a)(i); {g.year}")]

-- snippet 341c22ea
-- USC-AZ-341c22ea | A.R.S. § 28-5801(B)(2)
def r_341c22ea (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azVltSubsequent» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona vehicle license tax renewal" (pos (TaxKernel.K.«msrp».int o)) id (fun x =>
      let k := min (max (TaxKernel.K.«vehicleYear».int o - 1) 1) 15
      let v0 := x * 60 / 100
      let v1 := if k >= 8 then (((((((v0 * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000 else v0
      let k1 := if k >= 8 then k - 8 else k
      let v2 := if k1 >= 4 then (((v1 * 8375 / 10000) * 8375 / 10000) * 8375 / 10000) * 8375 / 10000 else v1
      let k2 := if k1 >= 4 then k1 - 4 else k1
      let v3 := if k2 >= 2 then (v2 * 8375 / 10000) * 8375 / 10000 else v2
      let k3 := if k2 >= 2 then k2 - 2 else k2
      let v4 := if k3 >= 1 then v3 * 8375 / 10000 else v3
      max (v4 * 289 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(2): 16.25% annual reduction at $2.89 per $100; {g.year}")]

-- snippet 35048821
-- USC-AL-35048821 | Ala. Code § 40-23-61(c)
def r_35048821 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alVehicleUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama automotive vehicle use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(c); {g.year}")]

-- snippet 35453454
-- USC-AL-35453454 | Ala. Code § 40-23-61(b)
def r_35453454 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alMachineryUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama manufacturing machinery use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 150 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(b); {g.year}")]

-- snippet 38d87882
-- USC-SD-38d87882 | S.D. Codified Laws § 10-43-4(6)
def r_38d87882 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier6» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 6" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 500000000) 0) 100000000) * 100 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(6); {g.year}")]

-- snippet 3a7f49aa
-- USC-AZ-3a7f49aa | A.R.S. § 42-6001(A); Phoenix Ord. G-7369
def r_3a7f49aa (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azPhoenixTpt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona Phoenix municipal TPT" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 280)
       (level := .local) (statute := s!"A.R.S. § 42-6001(A); Phoenix Ord. G-7369 (2.8% general rate); {g.year}")]

-- USC-WI-3d0521be | Wis. Stat. §§ 78.01, 78.015, 78.017, 78.40, 78.405, 78.407
-- Official texts: 2023-24 Wis. Stats. updated through 2025 Wis. Act 103 (effective Apr 3, 2026) and
-- WI DOR 2026 FAQs (revenue.wi.gov/Pages/FAQS/ise-mofuel.aspx, ise-altfuel.aspx, ise-pifee.aspx).
-- Wis. Stat. § 78.01(1): "An excise tax at the rate determined under ss. 78.015 and 78.017 is imposed on
-- all motor vehicle fuel received by a supplier for sale in this state..." (30.9 cents/gal; CPI indexing
-- under § 78.015(1) frozen after April 1, 2006; § 78.017 adds 1 cent effective Nov 1, 1997).
-- Wis. Stat. § 78.40(1): "An excise tax at the rate determined under ss. 78.405 and 78.407 is imposed on
-- the use of alternate fuels." 2026 DOR BTU-ratio rates: CNG 24.7 cents/gal, LPG 22.6 cents/gal,
-- LNG 19.7 cents/gal. Petroleum inspection fee (§ 168.12(1), 2.0 cents/gal) applies optionally to
-- petroleum motor vehicle fuels only, not CNG/LPG/LNG (§ 168.01(3)).
-- Conditions: motor vehicle fuel exemptions § 78.01(2),(2m) (export, US gov, urban mass transit,
-- off-highway mobile machinery, aviation dealer >=100 gal, heating oil, rail, dyed diesel) and
-- § 78.01(2n) (first 1,000 gal/yr personal renewable fuel) modelled via flags/fields;
-- alternate fuel exemptions § 78.40(2) (US gov, urban mass transit, off-highway) modelled via flags.
def r_3d0521be (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMotorFuel» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let commonExempt := TaxKernel.K.«exemptUsGov».bool o || TaxKernel.K.«exemptMassTransit».bool o || TaxKernel.K.«exemptOffHighway».bool o
    let gasExempt := commonExempt || TaxKernel.K.«exemptExport».bool o || TaxKernel.K.«exemptAviationDealer».bool o
    let dieselExempt := commonExempt || TaxKernel.K.«exemptExport».bool o || TaxKernel.K.«exemptHeatingOil».bool o
      || TaxKernel.K.«exemptRail».bool o || TaxKernel.K.«exemptDyedDiesel».bool o
    let gasGal := pos (TaxKernel.K.«gasolineGallons».int o) + pos (TaxKernel.K.«motorFuelGallons».int o)
    let dieselGal := pos (TaxKernel.K.«dieselGallons».int o)
    let renewRaw := pos (TaxKernel.K.«personalRenewableGallons».int o)
    let renewTaxable := if commonExempt then 0 else pos (renewRaw - 1000)
    let mvfTaxable := (if gasExempt then 0 else gasGal) + (if dieselExempt then 0 else dieselGal) + renewTaxable
    let mvfRaw := gasGal + dieselGal + renewRaw
    let mvfCharges :=
      if mvfRaw > 0 then
        [charge .excise "Wisconsin motor vehicle fuel excise tax" mvfTaxable id
          (fun x => divR .halfUp (x * 309) 1000)
          (level := .state)
          (statute := "Wis. Stat. §§ 78.01(1), 78.015, 78.017: 30.9 cents/gal motor vehicle fuel excise; 2026")]
      else []
    let pifCharges :=
      if TaxKernel.K.«includeInspectionFee».bool o && (gasGal + dieselGal > 0) then
        let pifGal := (if TaxKernel.K.«exemptExport».bool o then 0 else gasGal + dieselGal)
        [charge .excise "Wisconsin petroleum inspection fee" pifGal id
          (fun x => divR .halfUp (x * 20) 1000)
          (level := .state)
          (statute := "Wis. Stat. § 168.12(1): 2.0 cents/gal petroleum inspection fee (excludes CNG/LPG/LNG); 2026")]
      else []
    let cngGal := pos (TaxKernel.K.«cngGallons».int o)
    let lpgGal := pos (TaxKernel.K.«lpgGallons».int o)
    let lngGal := pos (TaxKernel.K.«lngGallons».int o)
    let cngCharges :=
      if cngGal > 0 then
        [charge .excise "Wisconsin alternate fuel excise tax (CNG)" (if commonExempt then 0 else cngGal) id
          (fun x => divR .halfUp (x * 247) 1000)
          (level := .state)
          (statute := "Wis. Stat. §§ 78.40(1), 78.405, 78.407: 24.7 cents/gal CNG excise; 2026")]
      else []
    let lpgCharges :=
      if lpgGal > 0 then
        [charge .excise "Wisconsin alternate fuel excise tax (LPG)" (if commonExempt then 0 else lpgGal) id
          (fun x => divR .halfUp (x * 226) 1000)
          (level := .state)
          (statute := "Wis. Stat. §§ 78.40(1), 78.405, 78.407: 22.6 cents/gal LPG excise; 2026")]
      else []
    let lngCharges :=
      if lngGal > 0 then
        [charge .excise "Wisconsin alternate fuel excise tax (LNG)" (if commonExempt then 0 else lngGal) id
          (fun x => divR .halfUp (x * 197) 1000)
          (level := .state)
          (statute := "Wis. Stat. §§ 78.40(1), 78.405, 78.407: 19.7 cents/gal LNG excise; 2026")]
      else []
    mvfCharges ++ pifCharges ++ cngCharges ++ lpgCharges ++ lngCharges

-- snippet 3c60ed83
-- USC-WI-3c60ed83 | Wis. Stat. § 77.9972
def r_3c60ed83 (g : CanonGlobal) : List Charge :=
  r_3d0521be g ++
  match input g TaxKernel.K.«wiEvChargingExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin EV charging tax" (pos (TaxKernel.K.«evChargingKwh».int o)) id
       (fun x => if TaxKernel.K.«isResidential».bool o then 0 else x * 3 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9972(1): 3 cents/kWh; {g.year}")]

-- snippet 401c9328
-- USC-US-CNTY-401c9328 | Md. Code, Tax-Prop. § 9-105(n)(1)-(2)
def r_401c9328 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mdHomesteadCreditRecapture» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Maryland county homestead credit recapture and penalty" (pos (TaxKernel.K.«creditAmount».int o)) id
       (fun x => x + if TaxKernel.K.«willful».bool o then bpOf x 2500 else 0)
       (level := .local) (statute := s!"Md. Code, Tax-Prop. § 9-105(n)(1)-(2): 100% recapture plus 25% willful penalty; {g.year}")]

-- snippet 40e158c1
-- USC-SD-40e158c1 | S.D. Codified Laws § 10-43-4
def r_40e158c1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseMinimum» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise minimum tax" (pos (TaxKernel.K.«returns».int o)) id
       (fun x => if x <= 0 then 0 else max (x * 200) ((pos (TaxKernel.K.«netIncome».int o)) * 600 / 10000))
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4; {g.year}")]

-- snippet 4131d3f7
-- USC-OR-4131d3f7 | ORS 317.061; ORS 318.020
def r_4131d3f7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Oregon corporate excise and income tax" (pos (TaxKernel.K.«corpTaxableIncome».int o)) id
       (fun x => bpOf (min x 1000000) 660 + bpOf (max (x - 1000000) 0) 760)
       (level := .state) (statute := s!"ORS 317.061; ORS 318.020; {g.year}")]

-- snippet 4134eca2
-- USC-DE-4134eca2 | 8 Del. C. §§ 501(a)-(b), 503(a), (c)
def r_4134eca2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deCorpFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    if g.year == 2026 && (TaxKernel.K.«exemptNonprofit».bool o || TaxKernel.K.«bank».bool o || TaxKernel.K.«captiveInsurer».bool o || TaxKernel.K.«exemptCorporation».bool o) then
      [charge .cit s!"Delaware corporate franchise tax" 0 id (fun _ => 0)
         (level := .state) (statute := s!"8 Del. C. § 501(a)-(b): exempt corporation, banking corporation, or Title 18 ch. 69 captive insurer exempt from franchise tax; {g.year}")]
    else
      [charge .cit s!"Delaware corporate franchise tax" (pos (TaxKernel.K.«authorizedShares».int o)) id
         (fun x =>
           let authTax := if x <= 5000 then 175 else if x <= 10000 then 250 else min 200000 (250 + ((x - 1) / 10000) * 85)
           if TaxKernel.K.«assumedParCapital».has o then
             let cap := max (TaxKernel.K.«assumedParCapital».int o) 0
             let parTax := min 200000 (max 400 (((cap + 999999) / 1000000) * 400))
             min authTax parTax
           else authTax)
         (level := .state) (statute := s!"8 Del. C. § 503(a), (c); {g.year}")]

-- snippet 41e65a78
-- USC-GA-41e65a78 | O.C.G.A. § 48-5C-1(d)
def r_41e65a78 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaNewResidentTavt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia new resident title ad valorem tax" (pos (TaxKernel.K.«vehicleFMV».int o)) id (fun x => if TaxKernel.K.«newGaResident».bool o then x * 300 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 3.0% new resident TAVT; {g.year}")]

-- snippet 453c432e
-- USC-OR-453c432e | ORS 323.030, 323.031
def r_453c432e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orCigaretteExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Oregon cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 333 / 100)
       (level := .state) (statute := s!"ORS 323.030, 323.031: $3.33 per pack; {g.year}")]

-- snippet 47a5dad7
-- USC-WY-47a5dad7 | W.S. 39-15-203(a)(vi), 39-15-204(a)(vii)
def r_47a5dad7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyMunicipalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let req := if TaxKernel.K.«rateBp».int o > 0 then (TaxKernel.K.«rateBp».int o / 25) * 25 else 100
    let r := min req 100
    [charge .salesTax s!"Wyoming municipal sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(vi), 39-15-204(a)(vii); {g.year}")]

-- snippet 48d1c2d0
-- USC-GA-48d1c2d0 | O.C.G.A. § 48-7-21
def r_48d1c2d0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Georgia corporate income tax" (pos (TaxKernel.K.«gaTaxableNetIncome».int o)) id (fun x => x * 499 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-7-21: 4.99% corporate income tax; {g.year}")]

-- snippet 4972e175
-- USC-US-CNTY-4972e175 | Wake County, NC FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 40
def r_4972e175 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeArt40SalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wake County, NC Article 40 local sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 50)
       (level := .local) (statute := s!"Wake County, NC FY2027 Budget Ord. § 2(B); N.C. Gen. Stat. ch. 105, art. 40; {g.year}")]

-- snippet 4c7a91a6
-- USC-US-CNTY-4c7a91a6 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_4c7a91a6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoEduLevy2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS FY2025-26 education mills levy" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 4649 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 4d0b1f5d
-- USC-SD-4d0b1f5d | S.D. Codified Laws §§ 10-46-69, 10-46-69.1, 10-46-69.2
def r_4d0b1f5d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdTelecomUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota telecom use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«exempt».bool o then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws §§ 10-46-69, 10-46-69.1, 10-46-69.2; {g.year}")]

-- snippet 4e4a563b
-- USC-IN-4e4a563b | DOR Rates, Fees & Penalties (Waste Tire Fee)
def r_4e4a563b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inWasteTireFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana waste tire management fee" (pos (TaxKernel.K.«newTires».int o)) id (fun x => x * 25 / 100)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $0.25 per new tire waste tire management fee; {g.year}")]

-- snippet 4e548cad
-- USC-AL-4e548cad | Ala. Code § 40-23-2(5)
def r_4e548cad (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alVendingFoodSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama vending machine food sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 300 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(5); {g.year}")]

-- snippet 4ee4a41c
-- USC-VA-4ee4a41c | Va. Code Ann. § 58.1-803(A), (F)
def r_4ee4a41c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaMortgageRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia mortgage recordation tax" (pos (TaxKernel.K.«principal».int o)) id
       (fun x =>
         let t1 := min x 10000000
         let t2 := min (max (x - 10000000) 0) 10000000
         let t3 := min (max (x - 20000000) 0) 10000000
         let t4 := min (max (x - 30000000) 0) 10000000
         let t5 := max (x - 40000000) 0
         (t1 * 25 + t2 * 22 + t3 * 19 + t4 * 16 + t5 * 13) / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-803(A), (F); {g.year}")]

-- snippet 4fa45807
-- USC-GA-4fa45807 | O.C.G.A. § 48-6-60 et seq.
def r_4fa45807 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaIntangibleRecording» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let term := TaxKernel.K.«termYears».int o
    let amt := if term > 0 then if term <= 3 then 0 else pos (TaxKernel.K.«noteAmount».int o) else pos (TaxKernel.K.«noteAmount».int o)
    [charge .transactions s!"Georgia intangible recording tax" amt id
       (fun x => if x > 0 then min (((x + 499) / 500) * 3 / 2) 25000 else 0)
       (level := .state) (statute := s!"O.C.G.A. § 48-6-60 et seq.: $1.50 per $500, $25,000 max; {g.year}")]

-- snippet 534df339
-- USC-WY-534df339 | W.S. 39-15-107(b)(xi)
def r_534df339 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyVendorSalesRemittance» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let paidDay := TaxKernel.K.«paidByDay».int o
    let timely := (paidDay > 0 && paidDay <= 15) || TaxKernel.K.«timelyRemitted».bool o
    [charge .salesTax s!"Wyoming vendor sales tax remittance" (pos (TaxKernel.K.«taxDue».int o)) id
       (fun x =>
         let cred := if timely then min 500 (x * 195 / 10000) else 0
         max (x - cred) 0)
       (level := .state) (statute := s!"W.S. 39-15-107(b)(xi); {g.year}")]

-- snippet 586edd4f
-- USC-IN-586edd4f | DOR Rates, Fees & Penalties (Est. & Info Return Penalties)
def r_586edd4f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inEstAndInfoPenalty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana estimated and information return penalty"
       (pos (TaxKernel.K.«estimatedTaxUnderpaid».int o) + pos (TaxKernel.K.«infoReturnsLate».int o) + pos (TaxKernel.K.«zeroLiabilityDaysLate».int o) + pos (TaxKernel.K.«lateK1Count».int o)) id (fun b =>
      if b <= 0 then 0
      else
        pos (TaxKernel.K.«estimatedTaxUnderpaid».int o) * 1000 / 10000 +
        min (pos (TaxKernel.K.«infoReturnsLate».int o) * 10) 25000 +
        min (pos (TaxKernel.K.«zeroLiabilityDaysLate».int o) * 10) 250 +
        pos (TaxKernel.K.«lateK1Count».int o) * 10)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: 10% estimated underpayment, $10/form info return, pass-through late penalties; {g.year}")]

-- snippet 59b3cd7e
-- USC-US-CNTY-59b3cd7e | Wake County, NC FY2027 Solid Waste Operating Fund Ord. § 1
def r_59b3cd7e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeWasteFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Wake County, NC Residential Waste Reduction fee" (pos (TaxKernel.K.«households».int o)) id (fun x => x * 20)
       (level := .local) (statute := s!"Wake County, NC FY2027 Solid Waste Operating Fund Ord. § 1; {g.year}")]

-- snippet 5a2201b0
-- USC-ND-5a2201b0 | N.D.C.C. Ch. 57-38.1
def r_5a2201b0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndApportionedCorpIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota apportioned corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x =>
         let factorBp := if TaxKernel.K.«singleSalesElection».bool o then TaxKernel.K.«salesBp».int o
           else (TaxKernel.K.«propertyBp».int o + TaxKernel.K.«payrollBp».int o + TaxKernel.K.«salesBp».int o) / 3
         let ndInc := bpOf x (max factorBp 0)
         ((min ndInc 25000) * 141 + (max ((min ndInc 50000) - 25000) 0) * 355 + (max (ndInc - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38.1-09(1), (4), 57-38-30; {g.year}")]

-- snippet 5b7441d8
-- USC-SD-5b7441d8 | S.D. Codified Laws § 10-43-4(3)
def r_5b7441d8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier3» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 3" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 425000000) 0) 25000000) * 400 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(3); {g.year}")]

-- snippet 5beab348
-- USC-AL-5beab348 | Ala. Code §§ 40-23-1(a)(20), 40-23-60 (HB479)
def r_5beab348 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alSnapFoodGroceryTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama SNAP-eligible food grocery tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let suspended := g.year == 2026 && (TaxKernel.K.«month».int o == 5 || TaxKernel.K.«month».int o == 6)
         let rate :=
           if !TaxKernel.K.«snapEligible».bool o then 400
           else if suspended then 0
           else if g.year == 2025 && TaxKernel.K.«month».int o < 9 then 300
           else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code §§ 40-23-1(a)(20), 40-23-60; {g.year}")]

-- snippet 5d8aec68
-- USC-RI-5d8aec68 | R.I. Gen. Laws § 44-11-2
def r_5d8aec68 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«riBusinessCorpTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Rhode Island business corporation tax" (pos (TaxKernel.K.«corporateIncome».int o)) id (fun x => max 400 (bpOf x 700))
       (level := .state) (statute := s!"R.I. Gen. Laws § 44-11-2(a), (e): 7% net income, $400 min; {g.year}")]

-- snippet 5f2bda7f
-- USC-ND-5f2bda7f | N.D.C.C. Ch. 57-34
def r_5f2bda7f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndTelecomTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota telecommunications carrier tax" (pos (TaxKernel.K.«adjustedGrossReceipts».int o)) id (fun x => bpOf x 250)
       (level := .state) (statute := s!"N.D.C.C. § 57-34-03(1): 2.5% of adjusted gross receipts; {g.year}")]

-- snippet 5f8247c2
-- USC-VA-5f8247c2 | Va. Code Ann. Title 58.1, Ch. 10 & Ch. 22
def r_5f8247c2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let gasExcise := if g.year == 2025 then 317 else 326
    let gasWholesale := if g.year == 2025 then 93 else 96
    [charge .excise s!"Virginia cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 60 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1001: $0.60/pack; {g.year}"),
     charge .excise s!"Virginia heated tobacco excise tax" (pos (TaxKernel.K.«heatedPacks».int o)) id (fun x => x * 45 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1001: $0.45/pack; {g.year}"),
     charge .excise s!"Virginia moist snuff excise tax" (pos (TaxKernel.K.«snuffOunces».int o)) id (fun x => x * 36 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: $0.36/oz; {g.year}"),
     charge .excise s!"Virginia other tobacco products excise tax" (pos (TaxKernel.K.«otpWholesale».int o)) id (fun x => bpOf x 2000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: 20% wholesale; {g.year}"),
     charge .excise s!"Virginia liquid nicotine excise tax" (pos (TaxKernel.K.«vapeMl».int o)) id (fun x => x * 11 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-1021.02: $0.11/mL; {g.year}"),
     charge .excise s!"Virginia motor fuel excise tax" (pos (TaxKernel.K.«gasGallons».int o)) id (fun x => x * (gasExcise + gasWholesale) / 1000)
       (level := .state) (statute := s!"Va. Code Ann. §§ 58.1-2217, 58.1-2295; {g.year}")]

-- snippet 61ba9b27
-- USC-KS-61ba9b27 | K.S.A. 79-3310; 79-3408; 79-4101; 79-4217
def r_61ba9b27 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ksExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Kansas cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 129 / 100)
       (level := .state) (statute := s!"K.S.A. 79-3310: $1.29 per 20-pack; {g.year}"),
     charge .excise s!"Kansas liquor enforcement tax" (pos (TaxKernel.K.«liquorReceipts».int o)) id (fun x => bpOf x 800)
       (level := .state) (statute := s!"K.S.A. 79-4101: 8% gross receipts; {g.year}"),
     charge .excise s!"Kansas oil and gas severance tax" (pos (TaxKernel.K.«oilGasValue».int o)) id (fun x => bpOf x 800)
       (level := .state) (statute := s!"K.S.A. 79-4217: 8% gross value; {g.year}"),
     charge .excise s!"Kansas coal severance tax" (pos (TaxKernel.K.«coalTons».int o)) id (fun x => x)
       (level := .state) (statute := s!"K.S.A. 79-4217: $1 per ton; {g.year}")]

-- snippet 61dffcc9
-- USC-AL-61dffcc9 | Ala. Code § 40-23-61(d) (HB386)
def r_61dffcc9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alGroceryFoodUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama grocery food use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let rate := if g.year == 2025 && TaxKernel.K.«month».int o < 9 then 300 else 200
         x * rate / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(d); {g.year}")]

-- snippet 61f17057
-- USC-WY-61f17057 | W.S. 39-15-203(a)(v), 39-15-204(a)(iv), (vi)
def r_61f17057 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyCountyEconDevTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let avail := max (300 - max (TaxKernel.K.«otherCountyRateBp».int o) 0) 0
    let req := if TaxKernel.K.«rateBp».int o > 0 then (TaxKernel.K.«rateBp».int o / 25) * 25 else 100
    let r := min (min req 100) avail
    [charge .salesTax s!"Wyoming county economic development sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(v), 39-15-204(a)(iv), (vi); {g.year}")]

-- snippet 6204c465
-- USC-ND-6204c465 | N.D.C.C. § 57-38-01.4
def r_6204c465 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndScorpEntityTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota S-corporation entity-level income tax" (pos (TaxKernel.K.«federallyTaxedIncome».int o)) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38-01.4(1)-(2), 57-38-30; {g.year}")]

-- snippet 66a0c4f8
-- USC-WY-66a0c4f8 | W.S. 39-15-103(a)(i)(A), (K)
def r_66a0c4f8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyWellSiteServices» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming well-site services sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-103(a)(i)(A), (K); {g.year}")]

-- snippet 67338eb9
-- USC-SD-67338eb9 | S.D. Codified Laws § 10-43-4(1)
def r_67338eb9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier1» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 1" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min x 400000000) * 600 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(1); {g.year}")]

-- snippet 68312f20
-- USC-AZ-68312f20 | A.R.S. § 42-5155
def r_68312f20 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona state use tax" (pos (TaxKernel.K.«outOfStatePurchases».int o)) id (fun x => bpOf x 560)
       (level := .state) (statute := s!"A.R.S. § 42-5155: 5.6% use tax; {g.year}")]

-- snippet 684b69fb
-- USC-WI-684b69fb | Wis. Stat. §§ 77.9961(1m), 77.9962
def r_684b69fb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiDryCleaningFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin dry cleaning facility license fee" (pos (TaxKernel.K.«dryCleaningSales».int o)) id (fun x => bpOf x 280)
       (level := .state) (statute := s!"Wis. Stat. § 77.9961(1m): 2.8% gross receipts; {g.year}"),
     charge .excise s!"Wisconsin perchloroethylene dry cleaning fee" (pos (TaxKernel.K.«percGallons».int o)) id (fun x => x * 5)
       (level := .state) (statute := s!"Wis. Stat. § 77.9962(1): $5 per gal; {g.year}"),
     charge .excise s!"Wisconsin dry cleaning solvent fee" (pos (TaxKernel.K.«otherSolventGallons».int o)) id (fun x => x * 75 / 100)
       (level := .state) (statute := s!"Wis. Stat. § 77.9962(2): $0.75 per gal; {g.year}")]

-- snippet 68d51045
-- USC-AZ-68d51045 | A.R.S. § 42-5010(A)(1)(a)-(k)
def r_68d51045 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTptGeneralClass» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona general classification TPT" (pos (TaxKernel.K.«grossIncome».int o)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(a)-(k): 5.0% base TPT; {g.year}")]

-- snippet 69e419e2
-- USC-AZ-69e419e2 | A.R.S. § 42-5010.01(A)
def r_69e419e2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azEducationTpt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona education TPT increment" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x 60)
       (level := .state) (statute := s!"A.R.S. § 42-5010.01(A): 0.6% education TPT; {g.year}")]

-- snippet 6aa05ce0
-- USC-AL-6aa05ce0 | Ala. Code § 40-23-2(3)
def r_6aa05ce0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alMachinerySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama manufacturing machinery sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 150 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(3); {g.year}")]

-- snippet 6b33e3ca
-- USC-WY-6b33e3ca | W.S. 39-15-103(a)(i)(A), (P), (c)(ii)
def r_6b33e3ca (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyDigitalProductSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming specified digital products sales tax" (pos (TaxKernel.K.«price».int o)) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-103(a)(i)(A), (P), (c)(ii); {g.year}")]

-- snippet 6b8962f8
-- USC-AL-6b8962f8 | Ala. Code § 40-23-2(6); HB527 § 2
def r_6b8962f8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alFoodSalesHoliday2026» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama state food sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let suspended := g.year == 2026 && (TaxKernel.K.«month».int o == 5 || TaxKernel.K.«month».int o == 6 || TaxKernel.K.«mayJuneSuspension».bool o)
         if suspended then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(6); HB527 § 2; {g.year}")]

-- snippet 6e3a95fb
-- USC-IN-6e3a95fb | IN BMV Excise Tax Information (Mini-Truck)
def r_6e3a95fb (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inMiniTruckExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana mini-truck vehicle excise tax" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x => x * 30)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $30.00 mini-truck flat annual vehicle excise tax; {g.year}")]

-- snippet 6e724e1f
-- USC-SD-6e724e1f | S.D. Codified Laws § 10-43-4(5)
def r_6e724e1f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier5» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 5" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 475000000) 0) 25000000) * 200 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(5); {g.year}")]

-- snippet 719aa5d7
-- USC-WY-719aa5d7 | W.S. 39-17-307(b)(iii)
def r_719aa5d7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyBulkAltFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming bulk alternative fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id
       (fun x =>
         let netGal := if x >= 35 && TaxKernel.K.«hasBulkPlant».bool o then x * 99 / 100 else x
         netGal * 24 / 100)
       (level := .state) (statute := s!"W.S. 39-17-307(b)(iii); {g.year}")]

-- snippet 72f8e7c4
-- USC-GA-72f8e7c4 | O.C.G.A. §§ 48-6-1 to 48-6-10
def r_72f8e7c4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia real estate transfer tax" (pos (TaxKernel.K.«realEstateSalePrice».int o)) id (fun x =>
      if x <= 100 then 0
      else if x <= 1000 then 1
      else (100 + ((x - 1000 + 99) / 100) * 10) / 100)
       (level := .state) (statute := s!"O.C.G.A. §§ 48-6-1 to 48-6-10: $1 first $1,000 plus $0.10 per $100; {g.year}")]

-- snippet 78928401
-- USC-WY-78928401 | W.S. 39-17-304(a), 39-17-301(a)(xxv)
def r_78928401 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyAlternativeFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming alternative motor vehicle fuel tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 24 / 100)
       (level := .state) (statute := s!"W.S. 39-17-304(a), 39-17-301(a)(xxv); {g.year}")]

-- snippet 7a8e0f68
-- USC-AL-7a8e0f68 | Ala. Code § 40-23-2(4)
def r_7a8e0f68 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alVehicleSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama automotive vehicle sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«exemptExport».bool o then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(4); {g.year}")]

-- snippet 7aa0d0a1
-- USC-SD-7aa0d0a1 | S.D. Codified Laws § 10-43-4(2)
def r_7aa0d0a1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier2» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 2" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 400000000) 0) 25000000) * 500 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(2); {g.year}")]

-- snippet 7b2dfc33
-- USC-VA-7b2dfc33 | Va. Code Ann. § 58.1-2402(A)(1)-(2)
def r_7b2dfc33 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaMopedAtvSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia ATV and moped sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let rate := if TaxKernel.K.«historicTriangle».bool o then 700 else if TaxKernel.K.«regional».bool o then 600 else 530
         x * rate / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-2402(A)(1)-(2); {g.year}")]

-- snippet 7bef53ec
-- USC-WI-7bef53ec | Wis. Stat. § 77.22
def r_7bef53ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiRealEstateTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Wisconsin real estate transfer fee" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if x <= 1000 then 0 else ((x + 99) / 100) * 30 / 100)
       (level := .state) (statute := s!"Wis. Stat. §§ 77.22(1), 77.25: $0.30 per $100; {g.year}")]

-- snippet 7c286cbf
-- USC-GA-7c286cbf | O.C.G.A. § 48-5C-1(d)
def r_7c286cbf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaFamilyTransferTavt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia family transfer title ad valorem tax" (pos (TaxKernel.K.«vehicleFMV».int o)) id (fun x => if TaxKernel.K.«familyTransfer».bool o then x * 50 / 10000 else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): 0.5% family transfer or inheritance TAVT; {g.year}")]

-- snippet 7cd945b7
-- USC-ND-7cd945b7 | N.D.C.C. § 57-38-01.3
def r_7cd945b7 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCorpModifiedIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota modified corporate income tax"
       (pos (TaxKernel.K.«federalTaxableIncome».int o + TaxKernel.K.«addbacks».int o - TaxKernel.K.«subtractions».int o)) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-38-01.3(1), 57-38-30; {g.year}")]

-- snippet 8105a514
-- USC-IN-8105a514 | DOR Rates, Fees & Penalties (Bad Check & Dealer Fees)
def r_8105a514 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inBadCheckDealerFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana bad check penalty and dealer registration fee"
       (pos (TaxKernel.K.«badChecks».int o + TaxKernel.K.«dealerRegistrations».int o)) id
       (fun x => if x <= 0 then 0 else (max (TaxKernel.K.«badChecks».int o) 0) * 35 + (max (TaxKernel.K.«dealerRegistrations».int o) 0) * 25)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties; {g.year}")]

-- snippet 828b4d05
-- USC-WY-828b4d05 | W.S. 39-15-203(a)(ii), 39-15-204(a)(ii)
def r_828b4d05 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyLocalLodgingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let r := min (if TaxKernel.K.«rateBp».int o > 0 then (TaxKernel.K.«rateBp».int o / 100) * 100 else 200) 200
    [charge .excise s!"Wyoming local lodging excise tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-203(a)(ii), 39-15-204(a)(ii); {g.year}")]

-- snippet 845f17d8
-- USC-US-CNTY-845f17d8 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_845f17d8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoFireLevy2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS fire district ad valorem levy" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 275 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 867e4967
-- USC-AZ-867e4967 | A.R.S. § 42-3052(5)
def r_867e4967 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azCigaretteBaseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona cigarette base luxury tax" (pos (TaxKernel.K.«cigarettes».int o)) id (fun x => x * 9 / 1000)
       (level := .state) (statute := s!"A.R.S. § 42-3052(5): $0.009 per cigarette; {g.year}")]

-- snippet 8701a4b5
-- USC-VA-8701a4b5 | Va. Code Ann. § 58.1-400
def r_8701a4b5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaCorporateIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Virginia corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x => x * 600 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-400; {g.year}")]

-- snippet 8703eccf
-- USC-VA-8703eccf | Va. Code Ann. § 58.1-802(A)-(B)
def r_8703eccf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaGrantorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia grantor realty transfer tax" (pos (TaxKernel.K.«consideration».int o)) id
       (fun x => if x <= 100 then 0 else ((x + 499) / 500) * 50 / 100)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-802(A)-(B); {g.year}")]

-- snippet 873ce667
-- USC-GA-873ce667 | O.C.G.A. § 48-8-2(8); § 48-8-3
def r_873ce667 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaRemoteSellerSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia remote seller sales tax" (pos (TaxKernel.K.«sales@amount».int o - TaxKernel.K.«exemptPrescriptionDrugs».int o - TaxKernel.K.«exemptManufacturingEnergy».int o)) id (fun x => if TaxKernel.K.«remoteSellerSales».int o > 100000 || TaxKernel.K.«remoteTransactions».int o >= 200 then x * 400 / 10000 else 0)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-2(8), § 48-8-3: 4% remote seller nexus and exemptions; {g.year}")]

-- snippet 89602a8a
-- USC-SD-89602a8a | S.D. Codified Laws §§ 32-5B-19(1), 10-45-5
def r_89602a8a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdVehicleLease» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«leaseDays».int o > 28
    [charge .excise s!"South Dakota leased vehicle tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if exempt then 0 else bpOf x 840)
       (level := .state) (statute := s!"S.D. Codified Laws §§ 32-5B-19(1), 32-5B-20, 10-45-5; {g.year}")]

-- snippet 8999e2f4
-- USC-ND-8999e2f4 | N.D.C.C. § 57-38-30
def r_8999e2f4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndCorpIncome» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"North Dakota corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x => ((min x 25000) * 141 + (max ((min x 50000) - 25000) 0) * 355 + (max (x - 50000) 0) * 431) / 10000)
       (level := .state) (statute := s!"N.D.C.C. § 57-38-30(1)-(3); {g.year}")]

-- snippet 8a8440e8
-- USC-WY-8a8440e8 | W.S. 39-15-202(a), 39-15-204(a)(iii)-(v)
def r_8a8440e8 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wySpecificResortSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyAvail := max (300 - max (TaxKernel.K.«otherCountyRateBp».int o) 0) 0
    let specReq := if TaxKernel.K.«specificPurposeRateBp».int o > 0 then TaxKernel.K.«specificPurposeRateBp».int o else if TaxKernel.K.«resortRateBp».int o > 0 then 0 else 100
    let specRate := min (max specReq 0) (min 200 countyAvail)
    let resortRate := min ((max (TaxKernel.K.«resortRateBp».int o) 0 / 50) * 50) 300
    let r := specRate + resortRate
    [charge .salesTax s!"Wyoming specific purpose and resort district sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * r / 10000)
       (level := .local) (statute := s!"W.S. 39-15-202(a), 39-15-204(a)(iii)-(v); {g.year}")]

-- snippet 8c025e99
-- USC-WY-8c025e99 | W.S. 39-17-303(a)(iii), 39-17-304(a)(iv)
def r_8c025e99 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyEvFastChargeExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wyoming DC fast charging electricity excise tax" (pos (TaxKernel.K.«kwh».int o)) id
       (fun x => if g.year < 2026 || TaxKernel.K.«beforeJuly2026».bool o then 0 else x * 35 / 1000)
       (level := .state) (statute := s!"W.S. 39-17-303(a)(iii), 39-17-304(a)(iv); {g.year}")]

-- snippet 8d69262c
-- USC-IN-8d69262c | IN BMV Excise Tax Information (Motor Driven Cycle)
def r_8d69262c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inMdcExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana motor driven cycle excise tax" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x => x * 10)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $10.00 motor driven cycle annual excise tax; {g.year}")]

-- snippet 8e430fc2
-- USC-KY-8e430fc2 | KRS 141.0401
def r_8e430fc2 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«kyLlet» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Kentucky limited liability entity tax" (pos (TaxKernel.K.«kyGrossReceipts».int o)) id
       (fun x =>
         let rTax := if x <= 3000000 then 0 else if x < 6000000 then (x - 3000000) * 190 / 100000 else x * 95 / 100000
         if TaxKernel.K.«kyGrossProfits».has o then
           let p := max (TaxKernel.K.«kyGrossProfits».int o) 0
           let pTax := if p <= 3000000 then 0 else if p < 6000000 then (p - 3000000) * 150 / 10000 else bpOf p 75
           max 175 (min rTax pTax)
         else max 175 rTax)
       (level := .state) (statute := s!"KRS 141.0401; {g.year}")]

-- snippet 93cf6a4c
-- USC-AZ-93cf6a4c | A.R.S. § 42-3052(2)-(3)
def r_93cf6a4c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azWineLuxuryTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona wine luxury tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => if TaxKernel.K.«abvPercent».int o > 24 then x * 4 else x * 84 / 100)
       (level := .state) (statute := s!"A.R.S. § 42-3052(2)-(3): $0.84/gal <=24% ABV, $0.25/8oz >24% ABV; {g.year}")]

-- snippet 96046175
-- USC-WI-96046175 | Wis. Stat. § 139.02
def r_96046175 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMaltBeverageExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin fermented malt beverage tax" (pos (TaxKernel.K.«maltBeverageBarrels».int o)) id
       (fun x => if TaxKernel.K.«smallProducer».bool o then (min x 50000) + (max (x - 50000) 0) * 2 else x * 2)
       (level := .state) (statute := s!"Wis. Stat. § 139.02(1)-(2); {g.year}")]

-- snippet 966dba00
-- USC-US-CNTY-966dba00 | DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b
def r_966dba00 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoCombinedLevy2025» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS combined county-wide ad valorem tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 8074 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 2, 2025 Item G.1.b; {g.year}")]

-- snippet 9b935761
-- USC-IN-9b935761 | IN BMV Excise Tax Information (Flat Rate $12)
def r_9b935761 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inFlat12VehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana flat rate vehicle excise tax" (pos (TaxKernel.K.«vehicles@count».int o)) id (fun x =>
      if (TaxKernel.K.«modelYear».int o > 0 && TaxKernel.K.«modelYear».int o <= 1980) || TaxKernel.K.«truckLe11000».bool o || TaxKernel.K.«motorcycle».bool o then x * 12
      else 0)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $12.00 flat excise for <=1980 passenger, trucks <=11,000 lbs, motorcycles; {g.year}")]

-- snippet 9bb28c04
-- USC-WY-9bb28c04 | W.S. 31-3-102(a)(xxiv)
def r_9bb28c04 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyPhevDecalFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wyoming plug-in hybrid vehicle decal fee" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun x => if g.year < 2026 || TaxKernel.K.«beforeJuly2026».bool o then 0 else x * 50)
       (level := .state) (statute := s!"W.S. 31-3-102(a)(xxiv); {g.year}")]

-- snippet 9c48b2a6
-- USC-WY-9c48b2a6 | W.S. 31-3-102(a)(xxiii)
def r_9c48b2a6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyEvDecalFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wyoming all-electric vehicle decal fee" (pos (TaxKernel.K.«vehicles@count».int o)) id
       (fun x => x * (if g.year == 2025 || TaxKernel.K.«beforeJuly2026».bool o then 200 else 100))
       (level := .state) (statute := s!"W.S. 31-3-102(a)(xxiii); {g.year}")]

-- snippet a40a199e
-- USC-VA-a40a199e | Va. Code Ann. § 58.1-2402(A)(1)-(2)
def r_a40a199e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaMotorVehicleSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia motor vehicle sales and use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         if TaxKernel.K.«grossWeightLbs».int o >= 26001 then 0
         else if TaxKernel.K.«manufacturedHome».bool o then x * 300 / 10000
         else if TaxKernel.K.«mobileOffice».bool o then x * 200 / 10000
         else x * 415 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-2402(A)(1)-(2); {g.year}")]

-- snippet a6ae318c
-- USC-WI-a6ae318c | Wis. Stat. § 77.995
def r_a6ae318c (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiRentalVehicleFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin state rental vehicle fee" (pos (TaxKernel.K.«vehicleRental».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"Wis. Stat. § 77.995: 5% rental vehicle fee; {g.year}")]

-- snippet a7fea2ec
-- USC-WI-a7fea2ec | Wis. Stat. §§ 77.981, 77.99
def r_a7fea2ec (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiLocalExpoFoodBev» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin local exposition food and beverage tax" (pos (TaxKernel.K.«restaurantSales».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«higherDistrictRate».bool o then 50 else 25))
       (level := .local) (statute := s!"Wis. Stat. § 77.981; {g.year}")]

-- snippet a8715716
-- USC-AR-a8715716 | Ark. Code §§ 3-7-104, 26-57-208, 26-57-801 et seq.
def r_a8715716 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«arAlcoholTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arkansas cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 115 / 100)
       (level := .state) (statute := s!"Ark. Code §§ 26-57-208, 26-57-801 et seq.: $1.15 per pack; {g.year}"),
     charge .excise s!"Arkansas beer excise tax" (pos (TaxKernel.K.«beerGallons».int o)) id (fun x => x * 242188 / 1000000)
       (level := .state) (statute := s!"Ark. Code § 3-7-104: $0.242188 per gal; {g.year}"),
     charge .excise s!"Arkansas wine excise tax" (pos (TaxKernel.K.«wineGallons».int o)) id (fun x => x * 75 / 100)
       (level := .state) (statute := s!"Ark. Code § 3-7-104: $0.75 per gal; {g.year}"),
     charge .excise s!"Arkansas tobacco products excise tax" (pos (TaxKernel.K.«otpWholesale».int o)) id (fun x => bpOf x 6800)
       (level := .state) (statute := s!"Ark. Code § 26-57-208: 68% wholesale; {g.year}")]

-- snippet a9129306
-- USC-AZ-a9129306 | A.R.S. § 42-5010(A)(1)(l)
def r_a9129306 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTptRetail» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona retail TPT" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => x * 500 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(1)(l): 5.0% base retail TPT; {g.year}")]

-- snippet a9445f38
-- USC-WI-a9445f38 | Wis. Stat. § 71.27
def r_a9445f38 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiCorpIncomeFranchise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Wisconsin corporate income and franchise tax" (pos (TaxKernel.K.«corpNetIncome».int o)) id (fun x => bpOf x 790)
       (level := .state) (statute := s!"Wis. Stat. § 71.27(1)-(2): 7.9%; {g.year}")]

-- snippet aa8b7e82
-- USC-WI-aa8b7e82 | Wis. Stat. § 139.03
def r_aa8b7e82 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiIntoxicatingLiquor» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin intoxicating liquor tax" (pos (TaxKernel.K.«liquorLiters».int o)) id (fun x => x * 8586 / 10000)
       (level := .state) (statute := s!"Wis. Stat. § 139.03(2m): 85.86 cents/L; {g.year}")]

-- snippet ababad05
-- USC-IN-ababad05 | DOR Rates, Fees & Penalties (Aircraft Reg/Transfer)
def r_ababad05 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inAircraftRegFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Indiana aircraft registration or transfer fee" (pos (TaxKernel.K.«registrations».int o)) id (fun x => x * 10)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $10.00 aircraft registration or transfer fee (Form AE-7); {g.year}")]

-- snippet ad17a58e
-- USC-AZ-ad17a58e | A.R.S. § 42-3052(1)
def r_ad17a58e (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azSpirituousLiquorTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona spirituous liquor luxury tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * 3)
       (level := .state) (statute := s!"A.R.S. § 42-3052(1): $3.00/gal spirituous liquor; {g.year}")]

-- snippet b1ecc655
-- USC-AZ-b1ecc655 | A.R.S. § 42-5010(A)(2)(a)-(b)
def r_b1ecc655 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTptTransientLodging» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona transient lodging TPT" (pos (TaxKernel.K.«grossIncome».int o)) id (fun x => x * 550 / 10000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(2)(a)-(b): 5.5% transient lodging TPT; {g.year}")]

-- snippet b328cea5
-- USC-ND-b328cea5 | N.D.C.C. Ch. 57-36
def r_b328cea5 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota cigarette excise tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id (fun x => x * 44 / 100)
       (level := .state) (statute := s!"N.D.C.C. §§ 57-36-06, 57-36-32: 22 mills per cigarette; {g.year}"),
     charge .excise s!"North Dakota tobacco products excise tax" (pos (TaxKernel.K.«tobaccoWholesale».int o)) id (fun x => bpOf x 2800)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: 28% wholesale; {g.year}"),
     charge .excise s!"North Dakota snuff excise tax" (pos (TaxKernel.K.«snuffOunces».int o)) id (fun x => x * 60 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: $0.60 per oz; {g.year}"),
     charge .excise s!"North Dakota chewing tobacco excise tax" (pos (TaxKernel.K.«chewOunces».int o)) id (fun x => x * 16 / 100)
       (level := .state) (statute := s!"N.D.C.C. § 57-36-25: $0.16 per oz; {g.year}")]

-- snippet b56a1def
-- USC-AZ-b56a1def | A.R.S. § 28-5801(B)(1)
def r_b56a1def (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azVltYear1» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona vehicle license tax year 1" (pos (TaxKernel.K.«msrp».int o)) id (fun x => max ((x * 60 / 100) * 280 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(1): 60% MSRP at $2.80 per $100; {g.year}")]

-- snippet b9f259df
-- USC-SD-b9f259df | S.D. Codified Laws § 10-43-4(4)
def r_b9f259df (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier4» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 4" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 450000000) 0) 25000000) * 300 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(4); {g.year}")]

-- snippet bd4cd222
-- USC-GA-bd4cd222 | O.C.G.A. § 48-5C-1
def r_bd4cd222 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaVehicleTavt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia title ad valorem tax" (pos (TaxKernel.K.«vehicleFMV».int o - (if TaxKernel.K.«dealerSale».bool o then pos (TaxKernel.K.«tradeInValue».int o) + pos (TaxKernel.K.«dealerRebate».int o) else 0))) id (fun x => x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1: 7.0% TAVT less dealer trade-in and rebates; {g.year}")]

-- snippet c0dac692
-- USC-AZ-c0dac692 | A.R.S. § 42-3052(6)-(9)
def r_c0dac692 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTobaccoBaseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Arizona tobacco base luxury tax" (pos (TaxKernel.K.«largeCigars».int o)) id (fun x => (x * 20 + pos (TaxKernel.K.«smokingOz».int o) * 20 + pos (TaxKernel.K.«plugOz».int o) * 5 + pos (TaxKernel.K.«smallCigars».int o) * 2) / 1000)
       (level := .state) (statute := s!"A.R.S. § 42-3052(6)-(9): base tobacco luxury taxes; {g.year}")]

-- snippet c14ea034
-- USC-DE-c14ea034 | 6 Del. C. §§ 18-1107, 17-1109, 15-1208
def r_c14ea034 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dePassThroughAnnualTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Delaware LLC and LP annual tax" (pos (TaxKernel.K.«entities».int o)) id (fun x => x * 400)
       (level := .state) (statute := s!"6 Del. C. §§ 18-1107, 17-1109: $400 annual tax; {g.year}")]

-- snippet c3788936
-- USC-SD-c3788936 | S.D. Codified Laws ch. 10-52
def r_c3788936 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdMunicipalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota municipal sales and use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let r := min (if TaxKernel.K.«localRateBp».int o > 0 then TaxKernel.K.«localRateBp».int o else 200) 200
         x * r / 10000)
       (level := .local) (statute := s!"S.D. Codified Laws ch. 10-52; {g.year}")]

-- snippet c4b39fad
-- USC-GA-c4b39fad | O.C.G.A. § 48-5C-1(d)
def r_c4b39fad (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaTavtExemption» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Georgia TAVT veteran military and first responder exemption" (pos (TaxKernel.K.«vehicleFMV».int o)) id (fun x =>
      if TaxKernel.K.«disabledVeteran100».bool o || TaxKernel.K.«powPurpleHeartMedal».bool o || TaxKernel.K.«nonresidentMilitary».bool o then 0
      else if TaxKernel.K.«firstResponderIndemnified».bool o then max (x - max (50000 - pos (TaxKernel.K.«prior3YrExemptFMV».int o)) 0) 0 * 700 / 10000
      else x * 700 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-5C-1(d): TAVT veteran, military, and $50,000 first responder exemptions; {g.year}")]

-- snippet c93e0e12
-- USC-WI-c93e0e12 | Wis. Stat. § 139.31
def r_c93e0e12 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiCigaretteOccTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Wisconsin cigarette occupational tax" (pos (TaxKernel.K.«cigarettePacks».int o)) id
       (fun x => x * (if TaxKernel.K.«overThreeLbsPerThousand».bool o then 504 else 252) / 100)
       (level := .state) (statute := s!"Wis. Stat. § 139.31(1)(a)-(b); {g.year}")]

-- snippet cbcb6622
-- USC-AZ-cbcb6622 | A.R.S. § 42-5010(A)(3)
def r_cbcb6622 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azTptMining» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Arizona mining TPT" (pos (TaxKernel.K.«grossIncome».int o)) id (fun x => x * 3125 / 100000)
       (level := .state) (statute := s!"A.R.S. § 42-5010(A)(3): 3.125% mining TPT; {g.year}")]

-- snippet ccb58704
-- USC-IN-ccb58704 | DOR Rates, Fees & Penalties (Solid Waste)
def r_ccb58704 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inSolidWasteFee» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana solid waste disposal fee" (pos (TaxKernel.K.«tons».int o)) id (fun x =>
      let centsPerTon := if TaxKernel.K.«outOfState».bool o then max (pos (TaxKernel.K.«outOfStateFeeCentsPerTon».int o)) 50 else 50
      x * centsPerTon / 100)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: $0.50/ton solid waste disposal fee; {g.year}")]

-- snippet cfdaa5e0
-- USC-VA-cfdaa5e0 | Va. Code Ann. § 58.1-803(E)(1)
def r_cfdaa5e0 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaRefinanceMortgageRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia refinance mortgage recordation tax" (pos (TaxKernel.K.«principal».int o)) id
       (fun x =>
         let t1 := min x 10000000
         let t2 := min (max (x - 10000000) 0) 10000000
         let t3 := min (max (x - 20000000) 0) 10000000
         let t4 := min (max (x - 30000000) 0) 10000000
         let t5 := max (x - 40000000) 0
         (t1 * 18 + t2 * 16 + t3 * 14 + t4 * 12 + t5 * 10) / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-803(E)(1); {g.year}")]

-- snippet d0a7a071
-- USC-US-CNTY-d0a7a071 | DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1
def r_d0a7a071 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoEduLevy2026» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS education ad valorem tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 4649 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1; {g.year}")]

-- snippet d27db66d
-- USC-WI-d27db66d | Wis. Stat. ch. 341
def r_d27db66d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Wisconsin automobile registration fee" (pos (TaxKernel.K.«autos».int o)) id
       (fun x => x * (85 + (if TaxKernel.K.«isEv».bool o then 175 else if TaxKernel.K.«isHybrid».bool o then 75 else 0)))
       (level := .state) (statute := s!"Wis. Stat. § 341.25(1)(a), (L); {g.year}")]

-- snippet d3111154
-- USC-ND-d3111154 | N.D.C.C. Ch. 57-40.3
def r_d3111154 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ndMotorVehicleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"North Dakota motor vehicle excise tax" (pos (TaxKernel.K.«purchasePrice».int o)) id (fun x => bpOf x 500)
       (level := .state) (statute := s!"N.D.C.C. § 57-40.3-02: 5% of purchase price; {g.year}")]

-- snippet d40ee7bc
-- USC-AL-d40ee7bc | Ala. Code § 40-23-2(2)
def r_d40ee7bc (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alAmusementSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama amusement gross receipts tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-2(2); {g.year}")]

-- snippet d7464bdf
-- USC-VA-d7464bdf | Va. Code Ann. § 58.1-3706(A)
def r_d7464bdf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaBpolThreshold» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let pop := TaxKernel.K.«population».int o
    let gr := pos (TaxKernel.K.«grossReceipts».int o)
    let exempt := (pop > 50000 && gr < 100000) || (pop >= 25000 && pop <= 50000 && gr < 50000)
    let rate := if TaxKernel.K.«contracting».bool o then 16
      else if TaxKernel.K.«retail».bool o then 20
      else if TaxKernel.K.«financialProf».bool o then 58
      else 36
    [charge .other s!"Virginia BPOL gross receipts threshold tax" gr id
       (fun x => if exempt then 0 else x * rate / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-3706(A); {g.year}")]

-- snippet d8e1feef
-- USC-SD-d8e1feef | S.D. Codified Laws § 10-43-4(8)
def r_d8e1feef (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier8» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 8" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (max (x - 1200000000) 0) * 25 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(8); {g.year}")]

-- snippet dd891282
-- USC-VA-dd891282 | Va. Code Ann. § 58.1-611.1
def r_dd891282 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaGroceryHygieneSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Virginia local grocery and hygiene sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => x * 100 / 10000)
       (level := .local) (statute := s!"Va. Code Ann. § 58.1-611.1; {g.year}")]

-- snippet e111c22b
-- USC-AL-e111c22b | Ala. Code § 40-23-61(d); HB527 § 2
def r_e111c22b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alFoodUseHoliday2026» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Alabama state food use tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let suspended := g.year == 2026 && (TaxKernel.K.«month».int o == 5 || TaxKernel.K.«month».int o == 6 || TaxKernel.K.«mayJuneSuspension».bool o)
         if suspended then 0 else x * 200 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-61(d); HB527 § 2; {g.year}")]

-- snippet e49f1208
-- USC-IN-e49f1208 | IN BMV Excise Tax Information (Trailers <=9,000 lbs)
def r_e49f1208 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inLightTrailerExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Indiana light trailer vehicle excise tax" (pos (TaxKernel.K.«trailers».int o)) id (fun x =>
      if TaxKernel.K.«grossWeightLbs».int o > 9000 then 0 else x * 8)
       (level := .state) (statute := s!"IN BMV Excise Tax Information: $8.00 flat excise for trailers <=9,000 lbs; {g.year}")]

-- snippet e4db53b9
-- USC-WY-e4db53b9 | W.S. 39-15-107(b)(i), 39-15-103(b)(ii)-(iii)
def r_e4db53b9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyVehicleSalesUse» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let base := max (pos (TaxKernel.K.«price».int o)) (pos (TaxKernel.K.«fmv».int o))
    [charge .salesTax s!"Wyoming motor vehicle sales and use tax" base id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-107(b)(i), 39-15-103(b)(ii)-(iii); {g.year}")]

-- snippet e4ee5dce
-- USC-WI-e4ee5dce | Wis. Stat. § 77.994
def r_e4ee5dce (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiPremierResortTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wisconsin premier resort area tax" (pos (TaxKernel.K.«retailSales».int o)) id
       (fun x => bpOf x (if TaxKernel.K.«rate125Bp».bool o then 125 else if TaxKernel.K.«rate100Bp».bool o then 100 else 50))
       (level := .local) (statute := s!"Wis. Stat. § 77.994(1),(3); {g.year}")]

-- snippet e6031356
-- USC-AZ-e6031356 | A.R.S. § 28-5801(B)(3)
def r_e6031356 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azVltMinimum» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Arizona minimum vehicle license tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => max (x * 289 / 10000) 10)
       (level := .state) (statute := s!"A.R.S. § 28-5801(B)(3): $10 minimum annual VLT; {g.year}")]

-- snippet e7b133c6
-- USC-WY-e7b133c6 | W.S. 39-15-501(a), 39-15-502(a)(i)
def r_e7b133c6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyRemoteSellerSales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxable := if TaxKernel.K.«wyTaxableSales».int o > 0 then TaxKernel.K.«wyTaxableSales».int o else TaxKernel.K.«wyGrossSales».int o
    let nexus := TaxKernel.K.«marketplaceFacilitator».bool o || TaxKernel.K.«wyGrossSales».int o > 100000 || TaxKernel.K.«priorWyGrossSales».int o > 100000
    let rateBp := 400 + max (TaxKernel.K.«localRateBp».int o) 0
    [charge .salesTax s!"Wyoming remote seller sales tax" (pos taxable) id
       (fun x => if nexus then x * rateBp / 10000 else 0)
       (level := .state) (statute := s!"W.S. 39-15-501(a), 39-15-502(a)(i): >$100,000 WY gross sales or marketplace facilitator; {g.year}")]

-- snippet e9af0d3b
-- USC-NE-e9af0d3b | Neb. Rev. Stat. § 77-2734.02(1)(f)-(h)
def r_e9af0d3b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neCorpIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Nebraska corporate income tax" (pos (TaxKernel.K.«corporateIncome».int o)) id
       (fun x => if TaxKernel.K.«isSCorp».bool o then 0 else bpOf x (if g.year == 2025 then 520 else 455))
       (level := .state) (statute := s!"Neb. Rev. Stat. § 77-2734.02(1)(f)-(h); {g.year}")]

-- snippet e9f6dd70
-- USC-VA-e9f6dd70 | Va. Code Ann. § 58.1-801(A)
def r_e9f6dd70 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaDeedRecordation» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .transactions s!"Virginia deed recordation tax" (pos (TaxKernel.K.«consideration».int o)) id
       (fun x => x * 25 / 10000)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-801(A); {g.year}")]

-- snippet ea7926f4
-- USC-WY-ea7926f4 | W.S. 39-15-105(a)(vi)(F)
def r_ea7926f4 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wyResaleDeliverySales» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Wyoming delivered tangible property sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«signedResaleCert».bool o then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"W.S. 39-15-105(a)(vi)(F); {g.year}")]

-- snippet ee60bfae
-- USC-SD-ee60bfae | S.D. Dep't of Revenue, Municipal Tax
def r_ee60bfae (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdTribalSpecialJurisdictionTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"South Dakota special jurisdiction tribal sales tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x =>
         let r := min (if TaxKernel.K.«localRateBp».int o > 0 then TaxKernel.K.«localRateBp».int o else 200) 200
         x * r / 10000)
       (level := .local) (statute := s!"S.D. DOR Municipal Tax (Special Jurisdiction); {g.year}")]

-- snippet efe8fe8a
-- USC-SD-efe8fe8a | S.D. Codified Laws § 10-58-1
def r_efe8fe8a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdAmusementDeviceExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota amusement device excise tax" (pos (TaxKernel.K.«grossReceipts».int o)) id
       (fun x => x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-58-1; {g.year}")]

-- snippet f0692e51
-- USC-VA-f0692e51 | Va. Code Ann. § 58.1-612(C)
def r_f0692e51 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«vaRemoteSellerSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let nexus := TaxKernel.K.«vaGrossSales».int o > 100000 || TaxKernel.K.«transactions».int o >= 200 || TaxKernel.K.«priorYearNexus».bool o
    let amt := if TaxKernel.K.«taxableSales».int o > 0 then TaxKernel.K.«taxableSales».int o else TaxKernel.K.«vaGrossSales».int o
    [charge .salesTax s!"Virginia remote seller sales tax" (pos amt) id
       (fun x => if nexus then bpOf x 530 else 0)
       (level := .state) (statute := s!"Va. Code Ann. § 58.1-612(C): 5.3% over $100k or 200 tx; {g.year}")]

-- USC-IN-3da4f90f | IC 6-8.1-6-1(c), IC 6-8.1-10-2.1(b); IN DOR Individual Income Tax Overview
-- Official texts: in.gov/dor/individual-income-taxes/individual-income-tax-overview/ (fetched 2026-12-04)
-- and IN DOR Income Tax Information Bulletin #15 (ib15.pdf, References: IC 6-8.1-6-1; IC 6-8.1-10-2.1).
-- DOR Overview: "Interest will be added to any amount owed after the original tax due date, but the
-- penalty will be waived if both of these conditions are met: You pay at least 90% of the tax expected
-- to be owed by the original due date. The remaining balance due (including interest) is paid in full
-- no later than November 16, 2026."
-- IB #15: "A 10% penalty will be assessed against a taxpayer who files its Indiana ... return past the
-- due date of the return and does not attach a valid extension of time to file or has not prepaid at
-- least 90% of the tax reasonably expected to be due by the original due date. ... The penalty is
-- imposed under IC 6-8.1-10-2.1." ($5 minimum penalty under IC 6-8.1-10-2.1(b)).
-- Conditions: valid extension flag (extended), >=90% paid by original due date (paidByDueDate*10 >= taxDue*9),
-- remaining balance paid by extended due date (paidByExtensionDate, default true when extended) all modelled;
-- statutory interest (IC 6-8.1-10-1) and reasonable-cause abatement not modelled.
def r_3da4f90f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inExtensionPenalty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let taxDue := pos (TaxKernel.K.«taxDue».int o)
    let paid := pos (TaxKernel.K.«paidByDueDate».int o)
    let unpaidAtDue := pos (taxDue - paid)
    let extended := TaxKernel.K.«extended».bool o
    let paidByExt := if TaxKernel.K.«paidByExtensionDate».has o then TaxKernel.K.«paidByExtensionDate».bool o else true
    let met90 := paid * 10 >= taxDue * 9
    let penBase :=
      if unpaidAtDue <= 0 then 0
      else if extended && met90 && paidByExt then 0
      else if extended && met90 && !paidByExt then
        if TaxKernel.K.«unpaidAfterExtension».has o then pos (TaxKernel.K.«unpaidAfterExtension».int o) else unpaidAtDue
      else unpaidAtDue
    let penAmt :=
      if penBase <= 0 then 0
      else max (bpOf penBase 1000) 5
    [charge .other "Indiana extension failure-to-pay penalty" penBase id (fun _ => penAmt)
      (level := .state)
      (statute := s!"IC 6-8.1-6-1(c), IC 6-8.1-10-2.1(b): 10% failure-to-pay penalty ($5 min), waived if valid extension + >=90% paid by due date + balance paid by extended due date; {g.year}")]

-- USC-IN-4aceb651 | IC 6-3-2.1; IN DOR Income Tax Information Bulletin #72B (Nov 2026)
-- Official texts: in.gov/dor/files/reference/ib72b.pdf (Publication Date: November 2026; References:
-- IC 6-3-2.1) and in.gov/dor/tax-forms/other-forms/ptet/ (fetched 2026-12-04).
-- IB #72B p. 6 (Tax Computation-General Rule): "To determine the tax, determine the total shares of
-- adjusted gross income for each owner and multiply the total share by the state individual adjusted
-- gross income tax rate in effect on the last day of the taxable year. The following rates shall be
-- used: ... 2025: 3.00%, 2026: 2.95%, 2027 and later: 2.90%."
-- IB #72B p. 5: Nonresident owners taxed after apportionment and after removal of qualifying investment
-- partnership income; resident owners taxed either pre-apportionment or post-apportionment; negative
-- owner AGI treated as zero.
-- IB #72B p. 11 (2025+): Allowable credits against PTET include passed-through PTET from another entity,
-- other-state tax credit for resident owners (pre-apportionment) / reverse-credit states, and eligible
-- pass-through Indiana credits.
-- Conditions: ptetElection flag (default true when key present), ineligibleEntity flag (trust/estate/
-- C corp/PTP), residentPreApportionment election, apportionmentBp (default 10000 = 100%),
-- qualifyingInvPartnershipIncome removal for nonresidents, and 2025+ entity-level credits modelled;
-- tiered PTE excess-PTET ordering rules and owner-level refundable credit modelled via input credits/separate return.
def r_4aceb651 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inPtet» with
  | none => []
  | some o =>
    if g.year != 2026 then [] else
    let elected := if TaxKernel.K.«ptetElection».has o then TaxKernel.K.«ptetElection».bool o else true
    if !elected || TaxKernel.K.«ineligibleEntity».bool o then
      [charge .cit "Indiana pass-through entity tax (PTET)" 0 id (fun _ => 0)
        (level := .state)
        (statute := "IC 6-3-2.1, IN DOR IB #72B (Nov 2026): no PTET without valid election by eligible partnership/S corp; 2026")]
    else
      let appBp := if TaxKernel.K.«apportionmentBp».has o then min 10000 (pos (TaxKernel.K.«apportionmentBp».int o)) else 10000
      let directInc := pos (TaxKernel.K.«passThroughIncome».int o)
      let resRaw := pos (TaxKernel.K.«residentIncome».int o)
      let resBase := if TaxKernel.K.«residentPreApportionment».bool o then resRaw else bpOf resRaw appBp
      let nonresRaw := pos (pos (TaxKernel.K.«nonresidentIncome».int o) - pos (TaxKernel.K.«qualifyingInvPartnershipIncome».int o))
      let nonresBase := bpOf nonresRaw appBp
      let base := directInc + resBase + nonresBase
      let grossTax := bpOf base 295
      let credits := pos (TaxKernel.K.«priorEntityPtetCredit».int o) + pos (TaxKernel.K.«otherStateCredit».int o) + pos (TaxKernel.K.«passThroughCredits».int o)
      let netTax := pos (grossTax - credits)
      [charge .cit "Indiana pass-through entity tax (PTET)" base id (fun _ => netTax)
        (level := .state)
        (statute := "IC 6-3-2.1, IC 6-3-2-1, IN DOR IB #72B (Nov 2026): elective PTET at 2.95% state individual AGI rate less allowable entity credits; 2026")]

-- snippet f06fc7bc
-- USC-IN-f06fc7bc | DOR Rates, Fees & Penalties (Late Payment Penalty)
def r_f06fc7bc (g : CanonGlobal) : List Charge :=
  r_3da4f90f g ++ r_4aceb651 g ++
  match input g TaxKernel.K.«inLatePaymentPenalty» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .other s!"Indiana late payment penalty" (pos (TaxKernel.K.«taxUnderpaid».int o)) id (fun x =>
      if x <= 0 then 0
      else if TaxKernel.K.«fraud».bool o then x
      else if TaxKernel.K.«dorPreparedLateFiling».bool o then max (x * 2000 / 10000) 5
      else max (x * 1000 / 10000) 5)
       (level := .state) (statute := s!"IN DOR Rates, Fees & Penalties: 10% late payment penalty ($5 min), 20% DOR-prepared, 100% fraud; {g.year}")]

-- snippet f137c2a1
-- USC-US-CNTY-f137c2a1 | DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1
def r_f137c2a1 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«msDesotoCountyLevy2026» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"DeSoto County, MS county-wide ad valorem levy" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 3425 / 100000)
       (level := .local) (statute := s!"DeSoto County, MS Board Minutes Sep. 8, 2026 Item G.1; {g.year}")]

-- snippet f2b4162a
-- USC-SD-f2b4162a | S.D. Codified Laws § 32-5B-20
def r_f2b4162a (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdRentalVehicleTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"South Dakota rental vehicle gross receipts tax" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if TaxKernel.K.«rentalDays».int o > 28 && !TaxKernel.K.«heavyTrailerUnder6Mo».bool o then 0 else x * 420 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 32-5B-20; {g.year}")]

-- snippet f340030d
-- USC-US-CNTY-f340030d | Wake County, NC FY2027 Fire Tax District Budget Ord. § 1
def r_f340030d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«ncWakeFireTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"Wake County, NC Special Fire Tax District property tax" (pos (TaxKernel.K.«assessedValue».int o)) id (fun x => x * 1225 / 1000000)
       (level := .local) (statute := s!"Wake County, NC FY2027 Fire Tax District Budget Ord. § 1; {g.year}")]

-- snippet f49b3836
-- USC-GA-f49b3836 | O.C.G.A. § 48-8-3(95)
def r_f49b3836 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«gaSalesMotorVehicleExempt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .salesTax s!"Georgia sales and use tax motor vehicle exemption" (pos (TaxKernel.K.«purchases@amount».int o - TaxKernel.K.«exemptTitledMotorVehicle».int o)) id (fun x => x * 400 / 10000)
       (level := .state) (statute := s!"O.C.G.A. § 48-8-3(95): titled motor vehicles exempt from 4% sales and use tax; {g.year}")]

-- snippet f7454539
-- USC-SD-f7454539 | S.D. Codified Laws § 10-43-4(7)
def r_f7454539 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdBankFranchiseTier7» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"South Dakota bank franchise tax tier 7" (pos (TaxKernel.K.«netIncome».int o)) id
       (fun x => (min (max (x - 600000000) 0) 600000000) * 50 / 10000)
       (level := .state) (statute := s!"S.D. Codified Laws § 10-43-4(7); {g.year}")]

-- snippet fabd73c3
-- USC-AL-fabd73c3 | Ala. Code § 40-23-4
def r_fabd73c3 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«alSalesTaxExemptions» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«prescriptionDrugs».bool o || TaxKernel.K.«gasolineMotorOil».bool o || TaxKernel.K.«agInput».bool o || TaxKernel.K.«governmentSale».bool o || TaxKernel.K.«snapPurchase».bool o
    [charge .salesTax s!"Alabama sales tax with exemptions" (pos (TaxKernel.K.«price».int o)) id
       (fun x => if exempt then 0 else x * 400 / 10000)
       (level := .state) (statute := s!"Ala. Code § 40-23-4; {g.year}")]

-- snippet ffaae218
-- USC-WI-ffaae218 | Wis. Stat. §§ 77.93(1),(4), 77.94
def r_ffaae218 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiEconomicDevSurcharge» with
  | none => []
  | some o =>
    if !yearOk g || TaxKernel.K.«grossReceipts».int o < 4000000 then [] else
    [charge .cit s!"Wisconsin economic development surcharge" (pos (TaxKernel.K.«corpNetIncome».int o)) id
       (fun x => min (max (if TaxKernel.K.«isSCorp».bool o then bpOf x 20 else bpOf (bpOf x 790) 300) 25) 9800)
       (level := .state) (statute := s!"Wis. Stat. §§ 77.93(1),(4), 77.94; {g.year}")]

-- snippet 05f40463
-- USC-SD-05f40463 | SDCL ch. 10-33A (centrally assessed utility property in lieu)
def r_05f40463 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«sdWirelessInLieuTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .propertyRecurrent s!"South Dakota wireless gross receipts tax in lieu of property tax" (pos (TaxKernel.K.«grossReceipts».int o)) id (fun x => bpOf x 400)
       (level := .state) (statute := s!"SDCL ch. 10-33A: 4% wireless gross receipts tax in lieu of property tax (other centrally assessed utilities taxed at local rates under SDCL chs. 10-28, 10-29, 10-33, 10-35, 10-36, 10-37); {g.year}")]

-- snippet 108f5017
-- USC-AZ-108f5017 | A.R.S. § 42-6001; Phoenix City Code Ch. 14; Ord. G-7369
def r_108f5017 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«azPhoenixTpt» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if g.year == 2025 then 230 else 280
    [charge .salesTax s!"Arizona Phoenix municipal transaction privilege tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"A.R.S. § 42-6001; Phoenix City Code §§ 14-410 to 14-610; Ord. G-7369 (2.80% eff. July 1, 2025; Level 1 threshold $14,338 in 2026); {g.year}")]

-- snippet 1649eedd
-- USC-DE-1649eedd | 4 Del. C. §§ 581(d), 1382(b)-(c)
def r_1649eedd (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deAlcoholMarijuanaExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let beer := pos (TaxKernel.K.«beerBarrels».int o)
    let cider := pos (TaxKernel.K.«ciderGallons».int o)
    let wine := pos (TaxKernel.K.«wineGallons».int o)
    let spiritsLow := pos (TaxKernel.K.«spiritsLowGallons».int o)
    let spiritsHigh := pos (TaxKernel.K.«spiritsHighGallons».int o)
    let ethyl := pos (TaxKernel.K.«ethylGallons».int o)
    let mj := pos (TaxKernel.K.«marijuanaRetailSales».int o)
    let tax := beer * 815 / 100 + cider * 27 / 100 + wine * 163 / 100 + spiritsLow * 3 + spiritsHigh * 450 / 100 + ethyl * 815 / 100 + bpOf mj 1500
    [charge .excise s!"Delaware alcohol and marijuana excise tax" (beer + cider + wine + spiritsLow + spiritsHigh + ethyl + mj) id (fun _ => tax)
       (level := .state) (statute := s!"4 Del. C. §§ 581(d), 1382(b)-(c): alcohol gallonage and 15% retail marijuana excise; {g.year}")]

-- snippet 2d0c6115
-- USC-DE-2d0c6115 | 30 Del. C. §§ 2301(d), 2502(c), 2702(b), 2901(2),(8), 2902(c), 2905(b), 2906(c), 2908(c)
def r_2d0c6115 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deGrossReceiptsTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let monthlyExcl :=
      if TaxKernel.K.«manufacturer».bool o then 1250000
      else if TaxKernel.K.«transientRetailer».bool o then 3000
      else 100000
    let isQtr := g.year == 2026 && TaxKernel.K.«quarterly».bool o
    let excl := if isQtr then monthlyExcl * 3 else monthlyExcl
    let rawReceipts :=
      if isQtr && TaxKernel.K.«quarterlyGrossReceipts».has o then pos (TaxKernel.K.«quarterlyGrossReceipts».int o)
      else pos (TaxKernel.K.«monthlyGrossReceipts».int o)
    -- 30 Del. C. § 2901(2), (8)a., b.1., b.6.: exclude out-of-state shipments and wholesale DE pickup with Form 373
    let exemptReceipts :=
      if g.year == 2026 then
        pos (TaxKernel.K.«outOfStateReceipts».int o)
        + (if TaxKernel.K.«form373».bool o then pos (TaxKernel.K.«wholesaleDePickup».int o) else 0)
      else 0
    let netReceipts := pos (rawReceipts - exemptReceipts)
    let ratePpm :=
      if TaxKernel.K.«contractor».bool o then 6472
      else if TaxKernel.K.«manufacturer».bool o then 1260
      else if g.year == 2026 && TaxKernel.K.«restaurant».bool o then 6472
      else if g.year == 2026 && TaxKernel.K.«grocery».bool o then 3267
      else if TaxKernel.K.«retailer».bool o || TaxKernel.K.«transientRetailer».bool o then 7468
      else 3983
    [charge .salesTax s!"Delaware gross receipts business license tax" (pos (netReceipts - excl)) id (fun x => x * ratePpm / 1000000)
       (level := .state) (statute := s!"30 Del. C. §§ 2301(d), 2502(c), 2702(b), 2901(2),(8), 2902(c), 2905(b), 2906(c), 2908(c); {g.year}")]

-- snippet 3e1cd374
-- USC-DE-3e1cd374 | 21 Del. C. § 2151(1)-(3)
def r_3e1cd374 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deVehicleRegistration» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let fee :=
      if TaxKernel.K.«motorcycle».bool o then 15
      else if TaxKernel.K.«commercial».bool o then
        let w := pos (TaxKernel.K.«grossWeightLbs».int o)
        if w <= 5000 then 40 else 40 + ((w - 5000 + 999) / 1000) * 18
      else 40
    [charge .other s!"Delaware motor vehicle registration fee" (pos (TaxKernel.K.«grossWeightLbs».int o)) id (fun _ => fee)
       (level := .state) (statute := s!"21 Del. C. § 2151(1)-(3): $15 motorcycle, $40 passenger, $40 + $18/1000lb over 5000lb commercial; {g.year}")]

-- snippet 4664fb02
-- USC-MI-4664fb02 | Mich. Comp. Laws §§ 205.52, 205.54n; PA 2025 motor fuel sales tax repeal
def r_4664fb02 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«miGeneralSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate :=
      if TaxKernel.K.«motorFuel».bool o then (if g.year >= 2026 then 0 else 600)
      else if TaxKernel.K.«residentialUtility».bool o then 400
      else 600
    [charge .salesTax s!"Michigan general sales tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Mich. Comp. Laws §§ 205.52, 205.54n; {g.year}")]

-- snippet 5201cb84
-- USC-DE-5201cb84 | 30 Del. C. §§ 5502(a)-(b), 5506(d)-(e)
def r_5201cb84 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«dePublicUtilitiesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«government».bool o || (TaxKernel.K.«residential».bool o && !TaxKernel.K.«mobileTelecom».bool o)
    let rate :=
      if exempt then 0
      else if TaxKernel.K.«telecom».bool o || TaxKernel.K.«mobileTelecom».bool o then 500
      else if TaxKernel.K.«qualifyingManufacturing».bool o then 200
      else 425
    [charge .excise s!"Delaware public utilities tax" (pos (TaxKernel.K.«utilityBill».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"30 Del. C. §§ 5502(a)-(b), 5506(d)-(e): 5% telecom, 4.25% other utilities, 2% mfg; {g.year}")]

-- snippet 56a07160
-- USC-MI-56a07160 | Mich. Comp. Laws §§ 205.93, 205.95a
def r_56a07160 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«miUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let credit := pos (TaxKernel.K.«otherStateTaxPaid».int o)
    [charge .salesTax s!"Michigan state use tax" (pos (TaxKernel.K.«outOfStatePurchases».int o)) id (fun x => max (bpOf x 600 - credit) 0)
       (level := .state) (statute := s!"Mich. Comp. Laws §§ 205.93, 205.95a: 6% use tax less credit; {g.year}")]

-- snippet 5e1c8bfe
-- USC-OR-5e1c8bfe | ORS 320.415
def r_5e1c8bfe (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«orBicycleExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let cnt := if TaxKernel.K.«count».int o > 0 then TaxKernel.K.«count».int o else 1
    [charge .excise s!"Oregon bicycle excise tax" (pos (TaxKernel.K.«bicyclePrice».int o)) id (fun x => if x >= 200 then cnt * 15 else 0)
       (level := .state) (statute := s!"ORS 320.415: $15 per new taxable bicycle with retail price >= $200; {g.year}")]

-- snippet 5ee94f4d
-- USC-DE-5ee94f4d | 30 Del. C. §§ 5110(c), 5132(a)-(b)
def r_5ee94f4d (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deMotorFuelExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let centsPerGal := if TaxKernel.K.«diesel».bool o then 22 else 23
    [charge .excise s!"Delaware motor fuel excise tax" (pos (TaxKernel.K.«gallons».int o)) id (fun x => x * centsPerGal / 100)
       (level := .state) (statute := s!"30 Del. C. §§ 5110(c), 5132(a)-(b): 23c/gal gasoline, 22c/gal diesel; {g.year}")]

-- snippet 5f9b494b
-- USC-MI-5f9b494b | Mich. Comp. Laws § 207.525
def r_5f9b494b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«miStateRealtyTransfer» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    -- MCL 207.525(1): "$3.75 for each $500.00 or fraction of $500.00 of the total value": the value is rounded up to
    -- the next $500 before the 0.75 % rate (A21, 12 Dec 2026; was 0.75 % of the exact value)
    [charge .transactions s!"Michigan state real estate transfer tax" (pos (TaxKernel.K.«propertyValue».int o)) id (fun x => bpOf ((x + 499) / 500 * 500) 75)
       (level := .state) (statute := s!"Mich. Comp. Laws § 207.525(1): $3.75 for each $500 or fraction of $500 (0.75 %) SRETT; {g.year}")]

-- snippet 72206059
-- USC-MI-72206059 | Mich. Comp. Laws §§ 206.635, 206.651-206.657
def r_72206059 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«miFinancialInsuranceTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let isIns := TaxKernel.K.«isInsurer».bool o
    let base := if isIns then pos (TaxKernel.K.«grossDirectPremiums».int o) else pos (TaxKernel.K.«financialNetCapital».int o)
    let rate := if isIns then 125 else 29
    [charge .cit s!"Michigan financial institutions and insurance tax" base id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Mich. Comp. Laws §§ 206.635, 206.651-206.657: 0.29% financial net capital / 1.25% insurance premiums; {g.year}")]

-- snippet 76d13a8b
-- USC-DE-76d13a8b | 30 Del. C. § 6102(a)
def r_76d13a8b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deLodgingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .excise s!"Delaware state public accommodations tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => bpOf x 800)
       (level := .state) (statute := s!"30 Del. C. § 6102(a): 8% state lodging excise tax; {g.year}")]

-- snippet 8ae36edf
-- USC-NE-8ae36edf | Neb. Rev. Stat. §§ 9-239, 9-344, 9-402, 9-429, 9-648 (LB 1204, 2024)
def r_8ae36edf (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neCharitableGaming» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let bingo := pos (TaxKernel.K.«bingoGrossReceipts».int o)
    let keno := pos (TaxKernel.K.«kenoGrossProceeds».int o)
    let raffle := pos (TaxKernel.K.«raffleGrossProceeds».int o)
    let pickle := pos (TaxKernel.K.«pickleCardProfit».int o)
    let raffleTax := if raffle > 15000 then bpOf raffle 200 else 0
    let tax := bpOf bingo 300 + bpOf keno 200 + raffleTax + bpOf pickle 1000
    [charge .excise s!"Nebraska charitable gaming tax" (bingo + keno + raffle + pickle) id (fun _ => tax)
       (level := .state) (statute := s!"Neb. Rev. Stat. §§ 9-239, 9-344, 9-402, 9-429, 9-648: 3% bingo, 2% keno, 2% raffle >$15k, 10% pickle card profit; {g.year}")]

-- snippet 943922c9
-- USC-MO-943922c9 | RSMo §§ 66.600, 67.505, 94.510
def r_943922c9 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«moLocalSalesTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let countyBp :=
      if TaxKernel.K.«stLouisCounty».bool o then 100
      else if TaxKernel.K.«countyRateBp».has o then min (pos (TaxKernel.K.«countyRateBp».int o)) 50
      else 0
    let cityBp :=
      if TaxKernel.K.«cityRateBp».has o then min (pos (TaxKernel.K.«cityRateBp».int o)) 100
      else 0
    let rate := if countyBp + cityBp > 0 then countyBp + cityBp else 100
    [charge .salesTax s!"Missouri local sales tax" (pos (TaxKernel.K.«retailPurchase».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"RSMo §§ 66.600, 67.505, 94.510: St. Louis County 1%, county up to 0.5%, city up to 1%; {g.year}")]

-- snippet 99e1d344
-- USC-NE-99e1d344 | Neb. Rev. Stat. (Remittance Transfer Excise Tax, Form 838, eff. July 1, 2026)
def r_99e1d344 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«neRemittanceExcise» with
  | none => []
  | some o =>
    if !yearOk g || g.year < 2026 then [] else
    let rate := if TaxKernel.K.«activeDutyMilitary».bool o then 0 else 2500
    [charge .excise s!"Nebraska remittance transfer excise tax" (pos (TaxKernel.K.«remittanceAmount».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Neb. Rev. Stat. (Remittance Transfer Excise Tax, Form 838, eff. July 1, 2026): 25%; {g.year}")]

-- snippet 9c7d8009
-- USC-DE-9c7d8009 | 5 Del. C. §§ 1101, 1105(a)
def r_9c7d8009 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deBankFranchiseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    [charge .cit s!"Delaware bank franchise tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x =>
         let b1 := min x 20000000
         let b2 := min (max (x - 20000000) 0) 5000000
         let b3 := min (max (x - 25000000) 0) 5000000
         let b4 := min (max (x - 30000000) 0) 620000000
         let b5 := max (x - 650000000) 0
         bpOf b1 870 + bpOf b2 670 + bpOf b3 470 + bpOf b4 270 + bpOf b5 170)
       (level := .state) (statute := s!"5 Del. C. §§ 1101, 1105(a): 8.7%/6.7%/4.7%/2.7%/1.7% bank franchise tax; {g.year}")]

-- snippet 9e57b86b
-- USC-MI-9e57b86b | Mich. Comp. Laws §§ 206.621, 206.623, 206.661, 206.671, 206.685
def r_9e57b86b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«miCorporateIncomeTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exemptGr := TaxKernel.K.«grossReceipts».has o && TaxKernel.K.«grossReceipts».int o < 350000
    let rate := if TaxKernel.K.«smallBusinessAlt».bool o then 180 else 600
    [charge .cit s!"Michigan corporate income tax" (pos (TaxKernel.K.«taxableIncome».int o)) id
       (fun x =>
         let raw := if exemptGr then 0 else bpOf x rate
         if raw <= 100 then 0 else raw)
       (level := .state) (statute := s!"Mich. Comp. Laws §§ 206.623, 206.671, 206.685: 6% CIT (1.8% small business alt; <$350k receipts or <=$100 liability exempt); {g.year}")]

-- snippet b435fe2b
-- USC-MN-b435fe2b | Minn. Stat. §§ 297F.05, 297G.03, 297G.04
def r_b435fe2b (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«mnExciseTaxes» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let otp := pos (TaxKernel.K.«otpWholesale».int o)
    let spirits := pos (TaxKernel.K.«spiritsGallons».int o)
    let wineLow := pos (TaxKernel.K.«wineLowGallons».int o)
    let wineMid := pos (TaxKernel.K.«wineMidGallons».int o)
    let wineHigh := pos (TaxKernel.K.«wineHighGallons».int o)
    let wineOver := pos (TaxKernel.K.«wineOverGallons».int o)
    let beerLow := pos (TaxKernel.K.«beerLowBarrels».int o)
    let beerHigh := pos (TaxKernel.K.«beerHighBarrels».int o)
    let tax :=
      packs * 304 / 100 + bpOf otp 9500 + spirits * 503 / 100 +
      wineLow * 30 / 100 + wineMid * 95 / 100 + wineHigh * 182 / 100 + wineOver * 352 / 100 +
      beerLow * 240 / 100 + beerHigh * 460 / 100
    [charge .excise s!"Minnesota tobacco and alcohol excise tax" (packs + otp + spirits + wineLow + wineMid + wineHigh + wineOver + beerLow + beerHigh) id (fun _ => tax)
       (level := .state) (statute := s!"Minn. Stat. §§ 297F.05, 297G.03, 297G.04: $3.04/pack cigs, 95% OTP, alcohol gallonage/barrel rates; {g.year}")]

-- snippet bde8b7f6
-- USC-DE-bde8b7f6 | 30 Del. C. § 5305(a)-(c)
def r_bde8b7f6 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deTobaccoExcise» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let packs := pos (TaxKernel.K.«cigarettePacks».int o)
    let otp := pos (TaxKernel.K.«otpWholesale».int o)
    let snuff := pos (TaxKernel.K.«snuffOunces».int o)
    let vapor := pos (TaxKernel.K.«vaporMl».int o)
    let tax := packs * 210 / 100 + bpOf otp 3000 + snuff * 92 / 100 + vapor * 5 / 100
    [charge .excise s!"Delaware tobacco and vapor excise tax" (packs + otp + snuff + vapor) id (fun _ => tax)
       (level := .state) (statute := s!"30 Del. C. § 5305(a)-(c): $2.10/pack cigarettes, 30% OTP, $0.92/oz snuff, $0.05/ml vapor; {g.year}")]

-- snippet c32c8a7f
-- USC-WI-c32c8a7f | Wis. Stat. § 66.0615(1m)(a), (am), (dm)
def r_c32c8a7f (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«wiMunicipalRoomTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«federalGovt».bool o || TaxKernel.K.«exemptEntity».bool o
    let rate :=
      if exempt then 0
      else if TaxKernel.K.«rateBp».has o then min (pos (TaxKernel.K.«rateBp».int o)) 800
      else 800
    [charge .excise s!"Wisconsin municipal room tax" (pos (TaxKernel.K.«lodgingSales».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"Wis. Stat. § 66.0615(1m): municipal room tax capped at 8%; {g.year}")]

-- snippet d2341807
-- USC-DE-d2341807 | 9 Del. C. § 8112(a)-(d)
def r_d2341807 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«deCountyLodgingTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let exempt := TaxKernel.K.«kentCounty».bool o || TaxKernel.K.«dnrecExempt».bool o
    let rate :=
      if exempt then 0
      else if TaxKernel.K.«rateBp».has o then min (pos (TaxKernel.K.«rateBp».int o)) 300
      else 300
    [charge .excise s!"Delaware county local lodging tax" (pos (TaxKernel.K.«lodgingCharges».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"9 Del. C. § 8112(a)-(d): New Castle/Sussex county local lodging tax up to 3%; {g.year}")]

-- snippet f5774e20
-- USC-IN-f5774e20 | Ind. Code art. 6-9
def r_f5774e20 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inFoodBeverageTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate :=
      if TaxKernel.K.«nonAdopting».bool o then 0
      else if TaxKernel.K.«marionCounty».bool o || TaxKernel.K.«orangeCountyHistoricHotel».bool o || (TaxKernel.K.«shipshewana».bool o && g.year >= 2026) then 200
      else 100
    [charge .salesTax s!"Indiana local food and beverage tax" (pos (TaxKernel.K.«preparedFoodSales».int o)) id (fun x => bpOf x rate)
       (level := .local) (statute := s!"Ind. Code art. 6-9: 2% Marion County/Orange Co. Historic Hotel/Shipshewana (2026), 1% other adopting jurisdictions; {g.year}")]

-- snippet f93de897
-- USC-IN-f93de897 | Ind. Code art. 6-2.5
def r_f93de897 (g : CanonGlobal) : List Charge :=
  match input g TaxKernel.K.«inSalesUseTax» with
  | none => []
  | some o =>
    if !yearOk g then [] else
    let rate := if TaxKernel.K.«repairService».bool o then 0 else 700
    [charge .salesTax s!"Indiana state sales and use tax" (pos (TaxKernel.K.«taxableSales».int o)) id (fun x => bpOf x rate)
       (level := .state) (statute := s!"Ind. Code art. 6-2.5: 7% retail sales and use tax; {g.year}")]

def family : Family :=
  { name := "1200 usb2g rules (stated amounts)",
    covers := [],
    run := fun _ g _ => r_00320039 g ++ r_01934b2c g ++ r_07426512 g ++ r_07bb53a0 g ++ r_0894acd2 g ++ r_0adf8649 g ++ r_0d335b5b g ++ r_12a66952 g ++ r_1659ce54 g ++ r_16e42f2f g ++ r_172e917b g ++ r_1b0b0099 g ++ r_1c1cf914 g ++ r_1cb7d160 g ++ r_1d1ce27b g ++ r_22361f17 g ++ r_23c506e9 g ++ r_23c70b55 g ++ r_24b28815 g ++ r_257647af g ++ r_259e150a g ++ r_28725cfa g ++ r_30516870 g ++ r_341c22ea g ++ r_35048821 g ++ r_35453454 g ++ r_38d87882 g ++ r_3a7f49aa g ++ r_3c60ed83 g ++ r_401c9328 g ++ r_40e158c1 g ++ r_4131d3f7 g ++ r_4134eca2 g ++ r_41e65a78 g ++ r_453c432e g ++ r_47a5dad7 g ++ r_48d1c2d0 g ++ r_4972e175 g ++ r_4c7a91a6 g ++ r_4d0b1f5d g ++ r_4e4a563b g ++ r_4e548cad g ++ r_4ee4a41c g ++ r_4fa45807 g ++ r_534df339 g ++ r_586edd4f g ++ r_59b3cd7e g ++ r_5a2201b0 g ++ r_5b7441d8 g ++ r_5beab348 g ++ r_5d8aec68 g ++ r_5f2bda7f g ++ r_5f8247c2 g ++ r_61ba9b27 g ++ r_61dffcc9 g ++ r_61f17057 g ++ r_6204c465 g ++ r_66a0c4f8 g ++ r_67338eb9 g ++ r_68312f20 g ++ r_684b69fb g ++ r_68d51045 g ++ r_69e419e2 g ++ r_6aa05ce0 g ++ r_6b33e3ca g ++ r_6b8962f8 g ++ r_6e3a95fb g ++ r_6e724e1f g ++ r_719aa5d7 g ++ r_72f8e7c4 g ++ r_78928401 g ++ r_7a8e0f68 g ++ r_7aa0d0a1 g ++ r_7b2dfc33 g ++ r_7bef53ec g ++ r_7c286cbf g ++ r_7cd945b7 g ++ r_8105a514 g ++ r_828b4d05 g ++ r_845f17d8 g ++ r_867e4967 g ++ r_8701a4b5 g ++ r_8703eccf g ++ r_873ce667 g ++ r_89602a8a g ++ r_8999e2f4 g ++ r_8a8440e8 g ++ r_8c025e99 g ++ r_8d69262c g ++ r_8e430fc2 g ++ r_93cf6a4c g ++ r_96046175 g ++ r_966dba00 g ++ r_9b935761 g ++ r_9bb28c04 g ++ r_9c48b2a6 g ++ r_a40a199e g ++ r_a6ae318c g ++ r_a7fea2ec g ++ r_a8715716 g ++ r_a9129306 g ++ r_a9445f38 g ++ r_aa8b7e82 g ++ r_ababad05 g ++ r_ad17a58e g ++ r_b1ecc655 g ++ r_b328cea5 g ++ r_b56a1def g ++ r_b9f259df g ++ r_bd4cd222 g ++ r_c0dac692 g ++ r_c14ea034 g ++ r_c3788936 g ++ r_c4b39fad g ++ r_c93e0e12 g ++ r_cbcb6622 g ++ r_ccb58704 g ++ r_cfdaa5e0 g ++ r_d0a7a071 g ++ r_d27db66d g ++ r_d3111154 g ++ r_d40ee7bc g ++ r_d7464bdf g ++ r_d8e1feef g ++ r_dd891282 g ++ r_e111c22b g ++ r_e49f1208 g ++ r_e4db53b9 g ++ r_e4ee5dce g ++ r_e6031356 g ++ r_e7b133c6 g ++ r_e9af0d3b g ++ r_e9f6dd70 g ++ r_ea7926f4 g ++ r_ee60bfae g ++ r_efe8fe8a g ++ r_f0692e51 g ++ r_f06fc7bc g ++ r_f137c2a1 g ++ r_f2b4162a g ++ r_f340030d g ++ r_f49b3836 g ++ r_f7454539 g ++ r_fabd73c3 g ++ r_ffaae218 g ++ r_05f40463 g ++ r_108f5017 g ++ r_1649eedd g ++ r_2d0c6115 g ++ r_3e1cd374 g ++ r_4664fb02 g ++ r_5201cb84 g ++ r_56a07160 g ++ r_5e1c8bfe g ++ r_5ee94f4d g ++ r_5f9b494b g ++ r_72206059 g ++ r_76d13a8b g ++ r_8ae36edf g ++ r_943922c9 g ++ r_99e1d344 g ++ r_9c7d8009 g ++ r_9e57b86b g ++ r_b435fe2b g ++ r_bde8b7f6 g ++ r_c32c8a7f g ++ r_d2341807 g ++ r_f5774e20 g ++ r_f93de897 g }


namespace GeorgiaBpp
/-!
# Georgia: Business personal property ad valorem valuation and taxation (2025-2026)

Official texts read (uso49, fetched 2026-12-04, 
- Ga. Comp. R. & Regs. r. 560-11-10-.10 (O.C.G.A. §§ 48-2-12, 48-5-269, 48-5-269.1; adopted Dec. 16, 2024,
  eff. Jan. 5, 2025; law.cornell.edu/regulations/georgia/Ga-Comp-R-Regs-R-560-11-10-.10,
  sha256 68aadc81951b2ba666ba06878c451329b2284ade9d359292e309ebe6a139cf3e):
  "Commencing with the 2025 calendar year", county boards of tax assessors apply composite conversion
  factors by economic life group and age to original cost new:
  - Group I (5-7 yr): Y1=.84, Y2=.68, Y3=.60, Y4=.43, Y5=.22, Y6=.20, residual=.15
  - Group II (8-12 yr): Y1=.91, Y2=.82, Y3=.80, Y4=.78, Y5=.66, Y6=.54, Y7=.42, Y8=.29, Y9=.21, residual=.15
  - Group III (13+ yr): Y1=.95, Y2=.90, Y3=.89, Y4=.87, Y5=.86, Y6=.84, Y7=.83, Y8=.76, Y9=.67, Y10=.59,
    Y11=.51, Y12=.43, Y13=.36, Y14=.28, Y15=.23, residual=.15
  - Group IV (<=4 yr / computers, IRS Pub 946 Asset Class 00.12): Y1=.76, Y2=.51, Y3=.30, residual=.10
- Ga. Comp. R. & Regs. r. 560-11-10-.08(3)(f)4.(v) (law.cornell.edu/regulations/georgia/Ga-Comp-R-Regs-R-560-11-10-.08,
  sha256 b210dab812d0d7b46fe78b460f1b8e9bfd55cb314533ab19e2df51743eafed9c):
  salvage value (out of service at or after end of typical economic life) = 10% of original cost new;
  backup equipment withdrawn from active use = 50% of otherwise applicable basic cost approach value.
- O.C.G.A. § 48-5-7(a) & GA DOR Property Tax Valuation (dor.georgia.gov/property-tax-valuation,
  sha256 fbc60348be206a62890c38ffba824003973428e14fcd61f9bdee921e1a9049e8):
  "In Georgia property is required to be assessed at 40% of the fair market value unless otherwise
  specified by law. (O.C.G.A. 48-5-7)" / "Equipment, machinery, and fixtures are assessed at 40 percent
  of fair market value."
- O.C.G.A. § 48-5-8 & GA DOR Millage Rates (dor.georgia.gov/property-tax-millage-rates,
  sha256 d5ae055b16dea8b4adfc1b398161b468d18412460934b075d2a9ab7f91717c5f):
  no State levy for ad valorem taxation since Jan. 1, 2016 (state millage = 0). Local ad valorem taxes
  are levied at county, municipal, and school-district millage rates (1 mill = $1 per $1,000 assessed).
- O.C.G.A. § 48-5-311 & GA DOR Real and Personal Property FAQ
  (dor.georgia.gov/property-tax-real-and-personal-property-faq,
  sha256 86e373d1d13cb5dcec9078e07f2a59d1be01bf7228e885fe17c2c1875648992c):
  "Upon receipt of this Assessment Notice, the property owner desiring to appeal the assessment may do
  so within 45 days of the date the Assessment Notice was mailed."

Conditions:
- Tax years: 2025 and 2026 (modelled; Rule 560-11-10-.10 effective Jan. 5, 2025 "Commencing with the 2025 calendar year").
- Economic life group (1-4) and age in years: input flags (default group 1, age 1 when omitted).
- Salvage value / backup equipment reductions (Rule 560-11-10-.08): input flags (`salvage`, `backupEquipment`).
- 40% statutory assessment ratio (O.C.G.A. § 48-5-7(a)): modelled.
- State millage = 0 (O.C.G.A. § 48-5-8): modelled; local millage rate: input flag (`millage`, `millageThousandths`, `localRateBp`).
- 45-day assessment appeal window (O.C.G.A. § 48-5-311): modelled in `appealTimely`.
- Small-account tangible personal property exemption (O.C.G.A. § 48-5-42.1) and Freeport inventory
  exemptions (O.C.G.A. § 48-5-48.2): not modelled.
-/

def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def strFieldLocal (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

def bppYearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def isGaState (j : Json) : Bool :=
  let s := strFieldLocal j "usState"
  let s2 := strFieldLocal j "state"
  s == "GA" || s == "ga" || s2 == "GA" || s2 == "ga"

def isGeorgia (g : CanonGlobal) : Bool :=
  isGaState g.household.raw || isGaState g.raw || isGaState (g.raw.getObjValD TaxKernel.K.«company».name)

def bppInput (g : CanonGlobal) : Option Json :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«gaBusinessPersonalProperty».has g.household.raw then
    some (g.household.raw.getObjValD TaxKernel.K.«gaBusinessPersonalProperty».name)
  else if TaxKernel.K.«gaBusinessPersonalProperty».has g.raw then
    some (g.raw.getObjValD TaxKernel.K.«gaBusinessPersonalProperty».name)
  else if TaxKernel.K.«gaBusinessPersonalProperty».has co then
    some (co.getObjValD TaxKernel.K.«gaBusinessPersonalProperty».name)
  else if isGeorgia g then
    if TaxKernel.K.«businessPersonalPropertyCost».has g.household.raw then some g.household.raw
    else if TaxKernel.K.«businessPersonalPropertyCost».has g.raw then some g.raw
    else if TaxKernel.K.«businessPersonalPropertyCost».has co then some co
    else none
  else none

/-- Composite conversion factor in percent (0-100) under Ga. Comp. R. & Regs. r. 560-11-10-.10. -/
def factorPct (group age : Int) : Int :=
  let a := if age ≤ 1 then 1 else age
  match group with
  | 1 =>
    match a with
    | 1 => 84 | 2 => 68 | 3 => 60 | 4 => 43 | 5 => 22 | 6 => 20 | _ => 15
  | 2 =>
    match a with
    | 1 => 91 | 2 => 82 | 3 => 80 | 4 => 78 | 5 => 66 | 6 => 54 | 7 => 42 | 8 => 29 | 9 => 21 | _ => 15
  | 3 =>
    match a with
    | 1 => 95 | 2 => 90 | 3 => 89 | 4 => 87 | 5 => 86 | 6 => 84 | 7 => 83 | 8 => 76
    | 9 => 67 | 10 => 59 | 11 => 51 | 12 => 43 | 13 => 36 | 14 => 28 | 15 => 23 | _ => 15
  | 4 =>
    match a with
    | 1 => 76 | 2 => 51 | 3 => 30 | _ => 10
  | _ =>
    match a with
    | 1 => 84 | 2 => 68 | 3 => 60 | 4 => 43 | 5 => 22 | 6 => 20 | _ => 15

def bppFmv (cost group age : Int) (salvage backup : Bool) : Int :=
  if cost ≤ 0 then 0
  else if salvage then divR .halfUp (cost * 10) 100
  else
    let basic := divR .halfUp (cost * factorPct group age) 100
    if backup then divR .halfUp (basic * 50) 100 else basic

def bppAssessed (fmv : Int) : Int :=
  if fmv ≤ 0 then 0 else divR .halfUp (fmv * 40) 100

def bppLocalTax (assessed millage millageThousandths localRateBp : Int) : Int :=
  if assessed ≤ 0 then 0
  else if millageThousandths > 0 then divR .halfUp (assessed * millageThousandths) 1000000
  else if millage > 0 then divR .halfUp (assessed * millage) 1000
  else if localRateBp > 0 then divR .halfUp (assessed * localRateBp) BP
  else 0

def appealTimely (daysSinceNoticeMailed : Int) : Bool :=
  0 ≤ daysSinceNoticeMailed && daysSinceNoticeMailed ≤ 45

def bppCharges (g : CanonGlobal) : List Charge :=
  match bppInput g with
  | none => []
  | some o =>
    if !bppYearOk g then [] else
    let cost :=
      if TaxKernel.K.«businessPersonalPropertyCost».has o then pos (TaxKernel.K.«businessPersonalPropertyCost».int o)
      else pos (TaxKernel.K.«originalCost».int o)
    if cost ≤ 0 then [] else
    let grp := if TaxKernel.K.«economicLifeGroup».has o then TaxKernel.K.«economicLifeGroup».int o 1 else 1
    let age := if TaxKernel.K.«ageYears».has o then TaxKernel.K.«ageYears».int o 1 else 1
    let salvage := TaxKernel.K.«salvage».bool o false
    let backup := TaxKernel.K.«backupEquipment».bool o false
    let fmv := bppFmv cost grp age salvage backup
    let assessed := bppAssessed fmv
    let millage := pos (TaxKernel.K.«millage».int o)
    let millTh := pos (TaxKernel.K.«millageThousandths».int o)
    let locBp := pos (TaxKernel.K.«localRateBp».int o)
    let locTax := bppLocalTax assessed millage millTh locBp
    let stCharge :=
      charge .propertyRecurrent "Georgia state business personal property ad valorem tax" assessed id
        (fun _ => 0) (level := .state)
        (statute := s!"O.C.G.A. §§ 48-5-7(a), 48-5-8, 48-5-269, 48-5-269.1, 48-5-311; Ga. Comp. R. & Regs. r. 560-11-10-.08, -.10 ({g.year}): group {grp} age {age} FMV=${fmv}, 40% assessed=${assessed}, state millage=0 since 2016, 45-day appeal window")
    let locCharges :=
      if locTax > 0 then
        [charge .propertyRecurrent "Georgia local business personal property ad valorem tax" assessed id
          (fun _ => locTax) (level := .local)
          (statute := s!"O.C.G.A. §§ 48-5-7(a), 48-5-269, 48-5-269.1; Ga. Comp. R. & Regs. r. 560-11-10-.10 ({g.year}): 40% assessed=${assessed} (group {grp} age {age}, FMV=${fmv}) at supplied local millage")]
      else []
    stCharge :: locCharges

def family : Family :=
  { name := "1200 Georgia business personal property ad valorem tax (2025-2026, DOR composite conversion factors, 40% assessment)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => bppCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard factorPct 1 1 == 84 && factorPct 1 6 == 20 && factorPct 1 7 == 15
#guard factorPct 2 1 == 91 && factorPct 2 9 == 21 && factorPct 2 10 == 15
#guard factorPct 3 1 == 95 && factorPct 3 15 == 23 && factorPct 3 16 == 15
#guard factorPct 4 1 == 76 && factorPct 4 3 == 30 && factorPct 4 4 == 10
#guard bppFmv 100000 1 1 false false == 84000
#guard bppAssessed 84000 == 33600
#guard bppLocalTax 33600 30 0 0 == 1008
#guard bppLocalTax 33600 0 30500 0 == 1025
#guard bppLocalTax 33600 0 0 300 == 1008
#guard bppLocalTax (bppAssessed (bppFmv 100000 4 2 false false)) 30 0 0 == 612
#guard bppLocalTax (bppAssessed (bppFmv 200000 2 3 false true)) 25 0 0 == 800
#guard bppLocalTax (bppAssessed (bppFmv 100000 3 10 true false)) 30 0 0 == 120
#guard bppLocalTax (bppAssessed (bppFmv 100000 3 16 false false)) 30 0 0 == 180
#guard appealTimely 0 == true && appealTimely 45 == true && appealTimely 46 == false && appealTimely (-1) == false

end GeorgiaBpp

def families : List Family := [family, GeorgiaBpp.family]

end UsGlobal.Usb2gTaxes

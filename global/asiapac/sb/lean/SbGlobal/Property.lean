import SbGlobal.Place
import SbGlobal.Pit
import TaxKernel.Global2.Records
import TaxKernel.Global2.Assets
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Solomon Islands 2025: stamp duty on transfers (4400)

Source: Stamp Duties Act (Cap. 126), official **reprint "As in force at: 5 February 2024"** (authorised by the Attorney
General under the Legislation Act 2023), published on the Inland Revenue Division's legislation page
(`ird.gov.sb/wp-content/uploads/2025/10/STAMP-DUTY-ACT-CAP-126.pdf`, listed as the current Act in October 2025;
`sb/law/sb_stamp_duties_cap126_reprint20240205.pdf`). The PacLII 1996 Revised Edition (1.75 / 2.75 / 3.75 %, LN 38/1990) is
superseded.
* **s. 3 (1)**: duties on the documents in the Schedule.
* **Schedule item 11** (liable: "The transferee"): transfer of property or an interest on nonnominal consideration or,
  "when there is no or a nominal consideration", on the statutory value (s. 11). (i) above $10,000 to $25,000: **2 %**;
  (ii) above $25,000 to $50,000: **3 %**; (iii) above $50,000:
  **4 %** of the whole consideration (a rate by bracket, not marginal); $10,000 or less: no duty under item 11.
  The first threshold is $100 for an established item 11 transfer of shares in a limited liability company.
-/

namespace SbGlobal.Property
open TaxKernel TaxKernel.Global

/-- Stamp Duties Act (Cap. 126) Schedule item 11 (reprint as in force 5 Feb 2024): rate by bracket on the whole consideration. -/
def sbTransferRateBp (firstThreshold value : Int) : Int :=
  if value ≤ firstThreshold then 0 else if value ≤ 25000 then 200 else if value ≤ 50000 then 300 else 400
def sbDuty (firstThreshold value : Int) : Int := divR .down (sbTransferRateBp firstThreshold value * value) BP

def purchaseFacts (entity : CanonGlobal) (index : Nat) : Lean.Json :=
  ((TaxKernel.K.«purchases».arr entity.raw)[index]?).getD Lean.Json.null

def transferBase (purchase : Purchase) (needsValue : Bool) : Option Int :=
  if !needsValue then some purchase.price
  else if purchase.assessed < 0 then none else some purchase.assessed

def needsAssessedValue (purchase : Purchase) (facts : Lean.Json) : Bool :=
  purchase.price == 0 || TaxKernel.K.«sbNominalConsideration».bool facts

def item11LimitedLiabilityShareTransfer (purchase : Purchase) (facts : Lean.Json) : Bool :=
  purchase.kind.isShares && TaxKernel.K.«sbItem11LimitedLiabilityShareTransfer».bool facts

def hasStatedShareConsideration (facts : Lean.Json) : Bool := decide (0 ≤ TaxKernel.K.«price».int facts (-1))

def leaseRentRateBp (rent : Int) : Int :=
  if rent ≤ 200 then 0 else if rent ≤ 1000 then 175 else if rent ≤ 10000 then 225 else 275

def leasePremiumRateBp (premium : Int) : Int :=
  if premium ≤ 5000 then 0 else if premium ≤ 20000 then 225 else if premium ≤ 50000 then 325 else 425

def leaseCapacityMatches (instrumentClass capacity : String) : Bool :=
  match instrumentClass with
  | "estateGrant" => capacity == "grantee"
  | "leaseGrant" => capacity == "lessee"
  | "tenancy" => capacity == "tenant"
  | "leaseVariation" => capacity == "grantee" || capacity == "lessee"
  | _ => false

def assessableDocument (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String Bool := do
  match ({ list := .documents, tax := "Stamp duty on instruments" } : RecordLevy).dateRes entity document number with
  | .unknown why => throw why
  | .fails => return false
  | .holds => pure ()
  match TaxKernel.K.«transactionTaxExempt».readFlag document with
  | .flag true => return false
  | .bad _ => throw "transactionTaxExempt must be a boolean"
  | _ => return true

def leaseDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "lease" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "other" then return none
  if TaxKernel.K.«situs».str document != "SB" then throw "Solomon Islands situs not established"
  let instrumentClass := TaxKernel.K.«class».str document
  if !leaseCapacityMatches instrumentClass capacity then throw "item 8 instrument class and liable capacity required"
  let annualRent ← recNum .documents document number "annualRentalValue"
  let isVariation := instrumentClass == "leaseVariation"
  if isVariation then
    let previousRent ← recNum .documents document number "previousAnnualRentalValue"
    if annualRent ≤ previousRent then return none
  let premium ← if instrumentClass == "tenancy" then recNumOr .documents document number "leasePremium" 0
                else recNum .documents document number "leasePremium"
  if instrumentClass == "tenancy" && premium != 0 then throw "tenancy classification does not establish an item 8(2) premium"
  let priorDuty ← if isVariation then recNum .documents document number "priorStampDuty" else pure 0
  let perInstrument := annualRent * leaseRentRateBp annualRent + premium * leasePremiumRateBp premium
  if priorDuty * BP > perInstrument then throw "prior duty exceeds recomputed duty; refund not modelled"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  let citation := if isVariation then "Schedule item 8(3), applying items 8(1) and 8(2)"
    else if instrumentClass == "tenancy" then "Schedule item 8(1)" else "Schedule items 8(1) and 8(2)"
  return some (charge .transactions "Stamp duty on lease instruments (grantee, lessee or tenant)"
    ((annualRent + premium) * count) id (fun _ => divR .down perInstrument BP * count)
    (credit := priorDuty * count) (event := s!"document {number}")
    (statute := s!"Stamp Duties Act (Cap. 126) s. 3(1), {citation}, reprint 5 February 2024; per instrument annual rental value {annualRent}, premium {premium} SBD"))

def leaseAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  match readRecs entity.raw .documents with
  | .absent => []
  | .bad _ => [.error "documents must be an array"]
  | .list documents => documents.zipIdx.map fun (document, index) =>
    (leaseDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def securedInstrumentClasses : List String :=
  ["mortgageDischarge", "chargeDischarge", "bondDischarge", "debentureDischarge", "covenantDischarge",
   "charge", "mortgage", "bond", "debenture", "covenant", "registeredBillOfSale", "securityAssignment",
   "ancillarySecurity", "securityVariation"]

private def dischargeOn (document : Lean.Json) (number : Nat) (instrumentClass capacity : String) :
    Except String (Option Charge) := do
  let (label, capacities) ← match instrumentClass with
    | "chargeDischarge" => pure ("charge", ["chargee", "registrationLodger"])
    | "bondDischarge" => pure ("bond", ["obligor"])
    | "debentureDischarge" => pure ("debenture", ["debentureIssuer"])
    | "covenantDischarge" => pure ("covenant", ["covenantParty"])
    | _ => throw "this item 9 secured instrument class is not computed"
  if !capacities.contains capacity then throw s!"item 9 primary {label} capacity required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "discharge execution date required"
  if (isoYmd? (TaxKernel.K.«date».str document)).isNone then throw "valid discharge execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«situs».str document != "SB" then
    throw "Solomon Islands execution and discharge nexus not established"
  let count ← match TaxKernel.K.«count».propVal document with
    | none => pure 1
    | some (.num quantity) =>
      let units := (10 : Int) ^ quantity.exponent
      if quantity.mantissa < 0 || quantity.mantissa % units != 0 then
        throw "nonnegative whole instrument count required"
      pure (quantity.mantissa / units)
    | _ => throw "nonnegative whole instrument count required"
  if count == 0 then return none
  return some (flatCharge .transactions s!"Stamp duty on {label} discharge" (50 * count) (base := 0)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) ss. 3(1), 6(2), Schedule item 9(5), reprint 5 February 2024: SBD 50 per instrument"))

private def item9WholeNumber (value : Lean.Json) : Option Int := do
  let .num quantity := value | none
  let units := (10 : Int) ^ quantity.exponent
  if quantity.mantissa < 0 || quantity.mantissa % units != 0 then none else some (quantity.mantissa / units)

private def ancillaryMortgageOn (document : Lean.Json) (number : Nat) (capacity : String) :
    Except String (Option Charge) := do
  if TaxKernel.K.«sbSecurityType».str document != "mortgage" then throw "further mortgage classification required"
  if capacity != "mortgagee" && capacity != "registrationLodger" then
    throw "mortgagee or registration lodger capacity required"
  let some (year, month, day) := isoYmd? (TaxKernel.K.«date».str document)
    | throw "valid further mortgage execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«situs».str document != "SB" then
    throw "Solomon Islands execution and mortgage situs not established"
  let count ← match TaxKernel.K.«count».propVal document with
    | none => pure 1
    | some value =>
      match item9WholeNumber value with
      | some quantity => pure quantity
      | none => throw "record one further mortgage per document"
  if count == 0 then return none
  if count != 1 then throw "record one further mortgage per document"
  let some amount := (TaxKernel.K.«amount».propVal document).bind item9WholeNumber
    | throw "further mortgage secured amount in whole SBD required"
  if amount <= 0 then throw "positive further mortgage secured amount required"
  let primary := (TaxKernel.K.«sbPrimarySecurity».propVal document).getD Lean.Json.null
  if TaxKernel.K.«sameObligation».readFlag primary != .flag true ||
      TaxKernel.K.«alreadyStampedUnderItem9_1».readFlag primary != .flag true then
    throw "same obligation and prior stamping under item 9(1) must be established"
  let some (priorYear, priorMonth, priorDay) := isoYmd? (TaxKernel.K.«stampedDate».str primary)
    | throw "valid primary security stamp date required"
  if priorYear == 0 || dayOrd priorYear priorMonth priorDay > dayOrd year month day then
    throw "primary security not shown stamped before execution"
  let some primaryAmount := (TaxKernel.K.«amount».propVal primary).bind item9WholeNumber
    | throw "primary security secured amount in whole SBD required"
  if primaryAmount < amount then throw "primary security smaller than further mortgage; item 9(3) not established"
  if amount % 100 != 0 then throw "item 9(3) duty requires fractional SBD output"
  return some (charge .transactions "Stamp duty on further mortgage security" amount id (fun base => base / 100)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) ss. 3(1), 6(2), 9–10, Schedule item 9(3), reprint 5 February 2024: 1% of the further secured amount"))

private def principalMortgageOn (document : Lean.Json) (number : Nat) (capacity : String) : Except String (Option Charge) := do
  if !["only", "principal"].contains (TaxKernel.K.«securityRole».str document) || (TaxKernel.K.«sbPrimarySecurity».propVal document).isSome then
    throw "only or principal mortgage for repayment of the loan must be established separately from further security"
  if capacity != "mortgagee" && capacity != "registrationLodger" then throw "mortgagee or registration lodger capacity required"
  if (isoYmd? (TaxKernel.K.«date».str document)).isNone || TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«situs».str document != "SB" then
    throw "dated mortgage executed in Solomon Islands over Solomon Islands property required"
  if let some count := TaxKernel.K.«count».propVal document then
    if item9WholeNumber count == some 0 then return none
    if item9WholeNumber count != some 1 then throw "record the amount secured by each mortgage separately"
  let some amount := (TaxKernel.K.«amount».propVal document).bind item9WholeNumber
    | throw "nonnegative fixed loan amount secured by this mortgage in whole SBD required"
  -- Cap. 126, Schedule item 9(1): “All amounts exceeding $1,000.00” — “1%”.
  if amount > 1000 && amount % 100 != 0 then throw "principal mortgage duty requires fractional SBD output"
  return some (charge .transactions "Stamp duty on principal mortgage security" amount id
    (fun base => if base > 1000 then base / 100 else 0) (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) ss. 3(1), 6(2), Schedule item 9(1), L.N. 71/1998: 1% of the full secured amount exceeding SBD 1,000"))

def securedDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  let instrumentClass := TaxKernel.K.«class».str document
  if TaxKernel.K.«kind».str document != "loan" || !securedInstrumentClasses.contains instrumentClass then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "other" then return none
  if instrumentClass == "ancillarySecurity" then return ← ancillaryMortgageOn document number capacity
  if instrumentClass == "mortgage" then return ← principalMortgageOn document number capacity
  if instrumentClass != "mortgageDischarge" then return ← dischargeOn document number instrumentClass capacity
  if TaxKernel.K.«situs».str document != "SB" then throw "Solomon Islands mortgage situs not established"
  if capacity != "mortgagee" && capacity != "registrationLodger" then
    throw "mortgagee or registration lodger capacity required"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  return some (charge .transactions "Stamp duty on mortgage discharge" 0 id (fun _ => 50 * count)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 9(5), reprint 5 February 2024: SBD 50 per instrument"))

def securedAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (securedDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def powerOfAttorneyDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "powerOfAttorney" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "attorney" || capacity == "other" then return none
  if capacity != "donor" then throw "power-of-attorney donor capacity required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "power-of-attorney execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  return some (charge .transactions "Stamp duty on powers of attorney" 0 id (fun _ => 50 * count)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 10, reprint 5 February 2024: SBD 50 per instrument"))

def powerOfAttorneyAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (powerOfAttorneyDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def agreementDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  let instrumentClass := TaxKernel.K.«class».str document
  let isMemorandum := instrumentClass == "memorandumOfAssociation"
  let isIncrease := instrumentClass == "shareCapitalIncreaseNotice"
  let isOrdinary := instrumentClass == "agreement" || instrumentClass == "memorandumOfAgreement"
  if TaxKernel.K.«kind».str document != "contract" || !(isOrdinary || isMemorandum || isIncrease) then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "other" then return none
  if capacity != "party" then throw "party to the item 1 instrument required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "agreement execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  let capital ← if isMemorandum then recNum .documents document number "authorisedCapital"
                else if isIncrease then recNum .documents document number "increaseInAuthorisedCapital"
                else pure 0
  if isIncrease && capital == 0 then throw "a positive increase in authorised capital required"
  let capitalDutyCents := min capital (20000 * 100)
  let due := if isOrdinary then 50 * count else divR .down (capitalDutyCents * count) 100
  let basis := if isOrdinary then "SBD 50 per ordinary agreement"
    else if isMemorandum then "1% of authorised capital, maximum SBD 20,000 per instrument"
    else "1% of the increase in authorised capital, maximum SBD 20,000 per instrument"
  return some (charge .transactions "Stamp duty on agreements and memoranda" (capital * count) id (fun _ => due)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 1, reprint 5 February 2024: " ++ basis))

def agreementAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (agreementDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def insuranceDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "insurancePolicy" || TaxKernel.K.«class».str document == "termExtension" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "policyholder" || capacity == "other" then return none
  if capacity != "insurer" then throw "insurer capacity required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "insurance instrument execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution required under item 2"
  match TaxKernel.K.«class».readText document with
  | .absent => pure ()
  | .text instrument =>
    if !["policy", "insuranceAgreement", "insuranceEvidence", "coverageIncrease"].contains instrument then
      throw "insurance instrument class not covered"
  | _ => throw "insurance instrument class must be a string"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  return some (charge .transactions "Stamp duty on insurance instruments" 0 id (fun _ => 50 * count)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 2, reprint 5 February 2024: SBD 50 per instrument"))

def insuranceAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (insuranceDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def deedDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "other" || TaxKernel.K.«class».str document != "deed" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "other" then return none
  match TaxKernel.K.«sbOtherwiseChargeable».readFlag document with
  | .flag true => return none
  | .flag false => pure ()
  | _ => throw "whether another stamp duty provision applies to the deed must be stated"
  if capacity != "party" then throw "party to the deed required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "deed execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  return some (charge .transactions "Stamp duty on deeds not otherwise charged" 0 id (fun _ => 50 * count)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 6, reprint 5 February 2024: SBD 50 per instrument"))

def deedAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (deedDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def billOfSaleDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "other" || TaxKernel.K.«class».str document != "billOfSale" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "assignor" || capacity == "other" then return none
  match TaxKernel.K.«sbSecurityForMoney».readFlag document with
  | .flag true => throw "security bill of sale excluded from item 5; any item 9 duty is not computed here"
  | .flag false => pure ()
  | _ => throw "whether the bill of sale is a security for money must be stated"
  if capacity != "assignee" then throw "assignee of the bill of sale required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "bill of sale execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  return some (charge .transactions "Stamp duty on bills of sale" 0 id (fun _ => 50 * count)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 5, reprint 5 February 2024: SBD 50 per instrument"))

def billOfSaleAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (billOfSaleDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def promissoryNoteDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "bill" || TaxKernel.K.«class».str document != "promissoryNote" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "holder" || capacity == "other" then return none
  match TaxKernel.K.«sbBankGovernmentChiefAccountantNote».readFlag document with
  | .flag true => return none
  | .bad _ => throw "sbBankGovernmentChiefAccountantNote must be a boolean"
  | _ => pure ()
  if capacity != "drawer" && capacity != "acceptor" then throw "drawer or acceptor of the promissory note required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "promissory note execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  let faceAmount ← match TaxKernel.K.«amount».propVal document with
    | some (.num amount) => pure amount
    | _ => throw "positive face amount required in amount"
  let units := (10 : Int) ^ faceAmount.exponent
  if faceAmount.mantissa ≤ 0 then throw "positive face amount required in amount"
  if faceAmount.mantissa % (100 * units) != 0 then throw "fractional SBD 100 blocks are not computed"
  let base := faceAmount.mantissa / units * count
  return some (charge .transactions "Stamp duty on promissory notes" base id (fun value => value / 100)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 7, reprint 5 February 2024: 1% on the face amount for exact SBD 100 multiples"))

def promissoryNoteAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (promissoryNoteDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def billOfExchangeDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "bill" || TaxKernel.K.«class».str document != "billOfExchange" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "holder" || capacity == "other" then return none
  if capacity != "drawer" && capacity != "acceptor" then throw "drawer or acceptor of the bill of exchange required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "bill of exchange execution date required"
  let paymentTerm := TaxKernel.K.«paymentTerm».str document
  let fixedDuty := ["onDemand", "atSight", "onPresentation"].contains paymentTerm
  if !fixedDuty && paymentTerm != "otherThanDemandSightPresentation" then
    throw "whether payable on demand, at sight, on presentation or otherwise must be stated"
  if fixedDuty then
    if TaxKernel.K.«executionCountry».str document != "SB" then throw "Solomon Islands execution not established for item 4(1)"
  else if !["drawnCountry", "payableCountry", "paidCountry", "endorsementCountry", "negotiationCountry"].any
      (fun field => strField document field == "SB") then
    throw "Solomon Islands drawing, place of payment, actual payment, endorsement or negotiation required for item 4(2)"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  if fixedDuty then
    if count % 2 != 0 then throw "item 4(1) duty is not a whole SBD amount"
    return some (charge .transactions "Stamp duty on bills of exchange payable on demand, at sight or on presentation"
      0 id (fun _ => count / 2) (event := s!"document {number}")
      (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 4(1), reprint 5 February 2024: SBD 0.50 per bill"))
  let faceAmount ← match TaxKernel.K.«amount».propVal document with
    | some (.num amount) => pure amount
    | _ => throw "positive whole-SBD face amount required in amount"
  let units := (10 : Int) ^ faceAmount.exponent
  if faceAmount.mantissa ≤ 0 || faceAmount.mantissa % units != 0 then
    throw "positive whole-SBD face amount required in amount"
  let base := faceAmount.mantissa / units * count
  if base % 100 != 0 then throw "item 4(2) duty is not a whole SBD amount"
  return some (charge .transactions "Stamp duty on other bills of exchange" base id (fun value => value / 100)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 4(2), reprint 5 February 2024: 1% of the face amount"))

def billOfExchangeAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (billOfExchangeDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

private def foreignExchangePurchaseDutyOn (entity : CanonGlobal) (document : Lean.Json)
    (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "bill" || TaxKernel.K.«class».str document != "foreignExchangePurchase" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if capacity == "holder" || capacity == "other" then return none
  if capacity != "drawer" && capacity != "acceptor" then throw "drawer or acceptor required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "instrument execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«purchaseCountry».str document != "SB" then
    throw "Solomon Islands execution and purchase must both be established"
  match TaxKernel.K.«count».propVal document with
  | none => pure ()
  | some (.num count) =>
    if count.mantissa != (10 : Int) ^ count.exponent then throw "use one record per documented purchase"
  | _ => throw "use one record per documented purchase"
  let consideration ← match TaxKernel.K.«purchasePriceSbd».propVal document with
    | some (.num amount) => pure amount
    | _ => throw "documented positive SBD purchase amount required in purchasePriceSbd"
  let units := (10 : Int) ^ consideration.exponent
  if consideration.mantissa ≤ 0 || consideration.mantissa * 100 % units != 0 then
    throw "documented positive SBD purchase amount to exact cents required in purchasePriceSbd"
  if consideration.mantissa ≤ 300 * units then return none
  return some (charge .transactions "Stamp duty on purchases of foreign exchange" 0 id (fun _ => 3)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) ss. 3(1), 8 and 10(2), Schedule item 4(3), L.N. 71/1998 s. 2 and 5 February 2024 reprint: SBD 3 above SBD 300"))

private def foreignExchangePurchaseAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (foreignExchangePurchaseDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def exportDocumentDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  let kind := TaxKernel.K.«kind».str document
  let instrumentClass := TaxKernel.K.«class».str document
  let receipt := kind == "receipt" && instrumentClass == "exportGoodsReceipt"
  let lading := kind == "other" && ["billOfLading", "negotiableBillOfLading"].contains instrumentClass
  if !receipt && !lading then return none
  if !(← assessableDocument entity document number) then return none
  let destination := TaxKernel.K.«destinationCountry».str document
  if destination == "SB" then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if ["consignee", "carrier", "holder", "other"].contains capacity then return none
  if capacity != "consignor" then throw "the person consigning the goods must be identified"
  if (TaxKernel.K.«date».propVal document).isNone then throw "export document execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«dispatchCountry».str document != "SB" then
    throw "Solomon Islands execution and dispatch not established"
  if destination.length != 2 || !destination.toList.all Char.isUpper || ["XX", "ZZ"].contains destination then
    throw "foreign destination country code required"
  if lading then throw "bill-of-lading classification under the negotiable-copy tariff is not established"
  let count ← recNumOr .documents document number "count" 1
  if count == 0 then return none
  if count % 2 != 0 then throw "receipt and copy duty is not a whole SBD amount"
  return some (charge .transactions "Stamp duty on outgoing goods receipts and copies" 0 id (fun _ => count / 2)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), Schedule item 3, reprint 5 February 2024: SBD 0.50 per receipt and each copy"))

def exportDocumentAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (exportDocumentDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def copyrightAssignmentDutyOn (entity : CanonGlobal) (document : Lean.Json) (number : Nat) : Except String (Option Charge) := do
  if TaxKernel.K.«kind».str document != "other" || TaxKernel.K.«class».str document != "copyrightAssignment" then return none
  if !(← assessableDocument entity document number) then return none
  let capacity := TaxKernel.K.«sbCapacity».str document
  if ["assignor", "other"].contains capacity then return none
  if capacity != "transferee" then throw "transferee of the copyright required"
  if (TaxKernel.K.«date».propVal document).isNone then throw "copyright assignment execution date required"
  if TaxKernel.K.«executionCountry».str document != "SB" || TaxKernel.K.«situs».str document != "SB" then
    throw "Solomon Islands execution and copyright situs not established"
  if TaxKernel.K.«assignmentForm».str document != "standaloneGratuitous" ||
      TaxKernel.K.«assignmentScope».str document != "entireExistingRight" then
    throw "only a standalone gratuitous assignment of the entire existing right is computed"
  match TaxKernel.K.«sbOtherwiseChargeable».readFlag document with
  | .flag true => throw "instrument specifically charged outside item 11"
  | .bad _ => throw "sbOtherwiseChargeable must be a boolean"
  | _ => pure ()
  if TaxKernel.K.«assignorSigned».readFlag document != .flag true then
    throw "written instrument signed by or on behalf of the assignor required"
  match TaxKernel.K.«consideration».propVal document with
  | some (.num consideration) =>
    if consideration.mantissa != 0 then throw "only an assignment with no consideration is computed"
  | _ => throw "state zero consideration for a gratuitous assignment"
  match TaxKernel.K.«count».propVal document with
  | none => pure ()
  | some (.num count) =>
    if count.mantissa == 0 then return none
    if count.mantissa != (10 : Int) ^ count.exponent then
      throw "record each separately valued copyright assignment separately"
  | _ => throw "copyright assignment count must be numeric"
  let assessed ← match TaxKernel.K.«assessed».propVal document with
    | some (.num amount) => pure amount
    | _ => throw "certified statutory valuation in whole SBD required in assessed"
  let units := (10 : Int) ^ assessed.exponent
  if assessed.mantissa < 0 || assessed.mantissa % units != 0 then
    throw "certified statutory valuation in whole SBD required in assessed"
  let base := assessed.mantissa / units
  if sbTransferRateBp 10000 base * base % BP != 0 then
    throw "item 11 duty is not a whole SBD amount"
  return some (charge .transactions "Stamp duty on gratuitous assignments of copyright" base id (sbDuty 10000)
    (event := s!"document {number}")
    (statute := "Stamp Duties Act (Cap. 126) s. 3(1), s. 11 and Schedule item 11: 2% / 3% / 4% above SBD 10,000 / 25,000 / 50,000; Copyright Act (Cap. 138) s. 28 (reprints 5 February 2024)"))

def copyrightAssignmentAssessments (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  (TaxKernel.K.«documents».arr entity.raw).toList.zipIdx.map fun (document, index) =>
    (copyrightAssignmentDutyOn entity document (index + 1)).mapError fun why => s!"document {index + 1}: {why}"

def sbDutyF : Family :=
  { name := "4400 stamp duty on transfers", covers := [.transactions],
    run := fun _ entity _ => (leaseAssessments entity ++ securedAssessments entity ++
      powerOfAttorneyAssessments entity ++ agreementAssessments entity ++ insuranceAssessments entity ++
      deedAssessments entity ++ billOfSaleAssessments entity ++ promissoryNoteAssessments entity ++
      billOfExchangeAssessments entity ++ foreignExchangePurchaseAssessments entity ++ exportDocumentAssessments entity ++
      copyrightAssignmentAssessments entity).filterMap (fun result =>
      match result with | .ok duty => duty | .error _ => none) ++
      entity.purchases.zipIdx.filterMap fun (purchase, index) =>
      let facts := purchaseFacts entity index
      let shareTransfer := item11LimitedLiabilityShareTransfer purchase facts
      if !(purchase.kind.isRealEstate || (shareTransfer && hasStatedShareConsideration facts)) then none else
      let needsValue := needsAssessedValue purchase facts
      (transferBase purchase needsValue).map fun value =>
        let firstThreshold := if shareTransfer then 100 else 10000
        let firstThresholdText := if shareTransfer then "$100 for limited-liability company shares" else "$10,000"
        let basis := if needsValue && value > 0 then "; statutory value for no or nominal consideration (s. 11)" else ""
        charge .transactions "Stamp duty on transfers (Schedule item 11, the transferee)" value id (sbDuty firstThreshold)
          (event := s!"purchase {index + 1}")
          (statute := "Stamp Duties Act (Cap. 126) s. 3 (1), Schedule item 11 (reprint as in force 5 February 2024): 2 % / 3 % / 4 % above " ++ firstThresholdText ++ " / $25,000 / $50,000" ++ basis) }

private def honiaraParcel (asset : Asset) : Bool :=
  asset.kind.isRealEstate && SbGlobal.SbPlace.ofText asset.region == SbGlobal.SbPlace.honiara

def hasHoniaraParcels (entity : CanonGlobal) : Bool := entity.assets.any honiaraParcel

private def honiaraRateOn (statute event : String) (facts : Lean.Json) : Except String (Option Charge) := do
  match facts.getObjVal? TaxKernel.K.«sbHoniaraRatingStatus».name with
  | .ok (.str "exempt") | .ok (.str "notLiable") => return none
  | .ok (.str "partialRelief") => throw "partial relief is not computed"
  | .ok _ => throw "unrecognised statutory rating status"
  | .error _ => pure ()
  let rate ← match TaxKernel.K.«sbHoniaraRatingClass».str facts with
    | "commercial" | "industrial" => pure 50
    | "residential" => pure 37
    | "specialPurpose" => pure 150
    | _ => throw "statutory rating-roll land class required"
  let .ok (.num number) := facts.getObjVal? TaxKernel.K.«assessed».name |
    throw "official unimproved land value in whole SBD required"
  let scale := (10 : Int) ^ number.exponent
  if number.mantissa < 0 || number.mantissa % scale != 0 then
    throw "official unimproved land value in whole SBD required"
  let base := number.mantissa / scale
  let amount := base * rate
  if amount % BP != 0 then throw "assessed parcel charge is not representable in whole SBD"
  return some (charge .propertyRecurrent "Honiara City property rates" base id (fun _ => amount / BP)
    (event := event) (level := .local) (statute := statute))

private def honiaraAssessments (statute : String) (entity : CanonGlobal) : List (String × Except String (Option Charge)) :=
  entity.assets.zipIdx.filterMap fun (asset, index) =>
    if honiaraParcel asset then
      let event := s!"asset {index + 1}"
      some (event, honiaraRateOn statute event (assetJson entity index))
    else none

def withHoniaraRates (model : GlobalModel) : GlobalModel :=
  let statute := if model.year == 2026 then
    "Honiara City (2026 Fees, Rates and Charges) Ordinance 2025, L.N. 961/2025, ss. 2–3, Schedule 1 p. 981"
  else "Honiara City (2025 Fees, Rates and Charges) Ordinance 2024, L.N. 117/2024, ss. 2–3, Schedule 1 pp. 335–336"
  let family : Family :=
    { name := "4100 Honiara City property rates", covers := [.propertyRecurrent],
      run := fun _ entity _ => (honiaraAssessments statute entity).filterMap fun (_, result) =>
        match result with | .ok line => line | .error _ => none }
  { model.withFamily family with
    absent := model.absent.filter (·.oecd != .propertyRecurrent)
    unsupported := fun args entity => model.unsupported args entity ++
      (honiaraAssessments statute entity).filterMap fun (event, result) =>
        match result with
        | .ok _ => none
        | .error why => some s!"Honiara City property rates not modelled for {event}: {why} ({statute})" }

def withScopeNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity => model.unsupported args entity ++
      ((leaseAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on lease instruments not modelled: " ++ why ++ " (Cap. 126, Schedule item 8)")
        | .ok _ => none) ++
      ((securedAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on secured instruments not modelled: " ++ why ++ " (Cap. 126, Schedule item 9)")
        | .ok _ => none) ++
      ((powerOfAttorneyAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on powers of attorney not modelled: " ++ why ++ " (Cap. 126, Schedule item 10)")
        | .ok _ => none) ++
      ((agreementAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on agreements and memoranda not modelled: " ++ why ++ " (Cap. 126, Schedule item 1)")
        | .ok _ => none) ++
      ((insuranceAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on insurance instruments not modelled: " ++ why ++ " (Cap. 126, Schedule item 2)")
        | .ok _ => none) ++
      ((deedAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on deeds not modelled: " ++ why ++ " (Cap. 126, Schedule item 6)")
        | .ok _ => none) ++
      ((billOfSaleAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on bills of sale not modelled: " ++ why ++ " (Cap. 126, Schedule item 5)")
        | .ok _ => none) ++
      ((promissoryNoteAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on promissory notes not modelled: " ++ why ++ " (Cap. 126, Schedule item 7)")
        | .ok _ => none) ++
      ((billOfExchangeAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on bills of exchange not modelled: " ++ why ++ " (Cap. 126, Schedule item 4)")
        | .ok _ => none) ++
      ((foreignExchangePurchaseAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on foreign exchange purchases not modelled: " ++ why ++ " (Cap. 126, Schedule item 4(3))")
        | .ok _ => none) ++
      ((exportDocumentAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on outgoing goods documents not modelled: " ++ why ++ " (Cap. 126, Schedule item 3)")
        | .ok _ => none) ++
      ((copyrightAssignmentAssessments entity).filterMap fun result => match result with
        | .error why => some ("Stamp duty on copyright assignments not modelled: " ++ why ++ " (Cap. 126, Schedule item 11)")
        | .ok _ => none) ++
      (entity.purchases.zipIdx.filterMap fun (purchase, index) =>
        let facts := purchaseFacts entity index
        let noteStart := s!"Stamp duty on purchase {index + 1} not modelled: "
        if TaxKernel.K.«transactionTaxExempt».bool facts then none
        else if TaxKernel.K.«kind».str facts == "lease" then
          some (noteStart ++ "use an item 8 lease instrument in documents, not a purchase (Cap. 126, Schedule item 8)")
        else if purchase.kind.isShares && !item11LimitedLiabilityShareTransfer purchase facts then
          some (noteStart ++ "item 11 limited-liability share transfer not established (Cap. 126, Schedule item 11)")
        else if purchase.kind.isShares && !hasStatedShareConsideration facts then
          some (noteStart ++ "stated share consideration required; enter zero if none (Cap. 126, Schedule item 11)")
        else if (purchase.kind.isRealEstate || purchase.kind.isShares) &&
            needsAssessedValue purchase facts && purchase.assessed < 0 then
          some (noteStart ++ "statutory assessed value required for no or nominal consideration (Cap. 126 s. 11, Schedule item 11)")
        else none) }

def families : List Family := [sbDutyF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty then ["stamp duty on transfers booked on the purchaser (item 11: the transferee); other instruments outside the modelled provisions are not computed"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sbDuty 10000 60000 == 2400
#guard sbDuty 10000 20000 == 400
#guard sbDuty 10000 10000 == 0
#guard sbDuty 10000 50000 == 1500
#guard sbDuty 100 100 == 0
#guard sbDuty 100 150 == 3
#guard sbDuty 100 10000 == 200

end SbGlobal.Property

-- B7 statute tests: begin (Solomon Islands dollars; expected values by arithmetic from the anchored item 8 rates (SbGlobal/Anchors.lean) and the quoted Schedule; not the model's output)
section B7Lease
open Lean
private def b7e : TaxKernel.Global.CanonGlobal :=
  match TaxKernel.Global.parseGlobal (Json.mkObj [("id", "s"), ("year", (2026 : Nat)), ("household", Json.mkObj [("adults", Json.arr #[Json.mkObj [("age", (40 : Nat))]])])]) with
  | .ok g => g
  | .error _ => default
private def b7doc (cls : String) (rent premium : Int) (extra : List (String × Json) := []) : Json :=
  Json.mkObj (([("kind", Json.str "lease"), ("date", Json.str "2026-03-01"), ("sbCapacity", Json.str (if cls == "tenancy" then "tenant" else "lessee")),
    ("situs", Json.str "SB"), ("class", Json.str cls), ("annualRentalValue", toJson rent), ("leasePremium", toJson premium)] : List (String × Json)) ++ extra)
/-- the duty due on an instrument's result, -1 when none is charged, -2 when the model refuses the facts -/
private def b7res (r : Except String (Option TaxKernel.Global.Charge)) : Int :=
  match r with
  | .ok (some c) => c.due
  | .ok none => -1
  | .error _ => -2
/-- the same for a document -/
private def b7due (d : Json) : Int :=
  match SbGlobal.Property.leaseDutyOn b7e d 1 with
  | .ok (some c) => c.due
  | .ok none => -1
  | .error _ => -2
/- Stamp Duties Act (Cap. 126), Schedule item 8 (grantee, lessee or tenant): (1) annual rental exceeding $200 but not
   $1,000 1.75 %, exceeding $1,000 but not $10,000 2.25 %, over $10,000 2.75 %; (2) a premium exceeding $5,000 but not
   $20,000 2.25 %, exceeding $20,000 but not $50,000 3.25 %, exceeding $50,000 4.25 %, "in addition to any duty under
   paragraph (1)"; (3) on a variation increasing the rent: the total duty under (1) and (2) less the duty originally paid.
   Rent 200: 0; 400: 1.75 % = 7; 1 200: 2.25 % = 27; 10 000: 225; 10 400: 2.75 % = 286.
   Premium 5 000: 0; 20 000: 2.25 % = 450; 20 400: 3.25 % = 663; 50 000: 1 625; 50 400: 4.25 % = 2 142.
   Rent 10 400 with premium 50 400: 286 + 2 142 = 2 428.
   Variation from rent 8 000 (duty paid 2.25 % x 8 000 = 180) to 10 400: 286 - 180 = 106. -/
-- provenance: statute (Stamp Duties Act (Cap. 126) Schedule item 8 (1), via anchor anchor_SbGlobal_Property_leaseRentRateBp)
#guard [200, 400, 1200, 10000, 10400].map (fun r => b7res (SbGlobal.Property.leaseDutyOn b7e (b7doc "leaseGrant" r 0) 1)) == [0, 7, 27, 225, 286]
#guard b7res (SbGlobal.Property.leaseDutyOn b7e (b7doc "tenancy" 1200 0) 1) == 27
-- provenance: statute (Stamp Duties Act (Cap. 126) Schedule item 8 (2), via anchor anchor_SbGlobal_Property_leasePremiumRateBp)
#guard [5000, 20000, 20400, 50000, 50400].map (fun p => b7res (SbGlobal.Property.leaseDutyOn b7e (b7doc "leaseGrant" 0 p) 1)) == [0, 450, 663, 1625, 2142]
#guard b7res (SbGlobal.Property.leaseDutyOn b7e (b7doc "leaseGrant" 10400 50400) 1) == 2428
-- provenance: statute (Stamp Duties Act (Cap. 126) Schedule item 8 (3), via anchor anchor_SbGlobal_Property_leaseRentRateBp)
#guard b7res (SbGlobal.Property.leaseDutyOn b7e (b7doc "leaseVariation" 10400 0 [("previousAnnualRentalValue", toJson (8000 : Int)), ("priorStampDuty", toJson (180 : Int))]) 1) == 106
end B7Lease
-- B7 statute tests: end

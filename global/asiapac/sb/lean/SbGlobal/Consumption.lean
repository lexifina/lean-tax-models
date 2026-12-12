import SbGlobal.Pit
import TaxKernel.Global2.Property
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Solomon Islands 2025: sales tax on prescribed services and fuel (5112); goods tax and excise not modelled

Source: Sales Tax Act (Cap. 125), Reprint "As in force at: 5 February 2024 … STATUS: CURRENT" (Legislation Act 2023),
published by the Inland Revenue Division (`ird.gov.sb/wp-content/uploads/2025/10/SALE-TAX-ACT-CAP-125.pdf`, fetched
2026-11-21; `sb/law/sb_sales_tax_cap125_2024.pdf`, sha256 in `SHA256SUMS`).
* **s. 3 (1)**: "Every purchaser of prescribed goods or services shall be charged a tax (to be known as "sales tax") …
  computed in such amount or at such percentage of the value thereof as may be prescribed".
* **Schedule One** items 1 "Local and Overseas Telecommunications: 10 cents in the dollar", 2 "Restaurant Services:
  10 cents in the dollar", 12 "Sale of petroleum … 10 cents per litre", 13 "Sale of diesoline … 10 cents per litre".
  Item 3 covers overseas travel tickets purchased in Solomon Islands, excluding a child under two at travel commencement.
  Items 4 and 5 cover domestic air and sea travel tickets, excluding children under three and students under eighteen.
  Item 6 covers standalone hire of classified video tapes, at $2 per tape.
  Item 7 covers "Movie tickets", at "50 cents per ticket".
  Item 8 covers "Accounting, Legal and Security Services", at "10% of the cost of the service in the contract".
  Item 9 covers "Motor Vehicle Rental and Hire Services", at "10% of the daily hiring rate".
  Item 10 covers "Real Estate Agency Services", at "10% of the commission, dues, fees or charge receivable".
  Item 11 covers "Professional Services", at "10% of the cost of service as per contract".
  Item 14 covers video equipment hire, at 10% of the hiring charge.
  Item 15 covers "Computer hire (including component)", at "10% of the hire charge".
  Item 16 covers "Hiring or Leasing of vessel and aircraft", at "10% of the hiring or Leasing charge".
  Item 17 covers "Hiring or Leasing of plant, machinery and equipment", at "10% of the hiring or leasing charge".
  Item 18 covers "Electronic repairs and equipment", at "10% of the cost of service".
  Item 21 covers "Laundry Services", at "10%" of the value under s. 2.
  Item 22 covers "Tyre Services", at "10%" of the value under s. 2.
  Other prescribed goods and services are outside the ordinary basket calculation.
The tax is charged on the purchaser on top of the price (10 % of the value): the basket amount is taken tax-inclusive.
Goods tax (Cap. 122, Reprint as in force 5 February 2024; Second Schedule as substituted by L.N. 73 of 2019: imported
goods 15 %, prescribed locally manufactured goods 10 %, rice 5 %) is levied on the wholesale sale value (s. 69), which the
basket does not carry: not modelled.
-/

namespace SbGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Sales tax", standard := 1000,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .beer | .wine | .spirits | .cigarettes | .tobaccoOther | .clothing | .rent | .water | .electricity | .gas | .petrol | .diesel | .heatingOil | .medicines | .health | .transport | .recreation | .books | .newspapers | .education | .hotels | .financial | .insurance | .other => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Sales Tax Act (Cap. 125) s. 3 (1), Schedule One items 1-2 (10 cents in the dollar)"

def nonnegativeWhole (value : Lean.Json) : PropRead :=
  match value with
  | .num number =>
    let units := (10 : Int) ^ number.exponent
    if number.mantissa ≥ 0 && number.mantissa % units == 0 then .num (number.mantissa / units)
    else .bad value.compress
  | _ => .bad value.compress

def fuelPurchase (spend : Spend) (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  match TaxKernel.K.«sbFuelSalesTaxRelief».readText facts with
  | .text "bondedExport" | .text "exempt" => return none
  | .absent => pure ()
  | _ => throw "unrecognised fuel Sales Tax relief"
  match TaxKernel.K.«sbPetroleumPremisesLicensed».readFlag facts with
  | .flag true => pure ()
  | .flag false => throw "sale is outside the licensed premises items"
  | _ => throw "sale from premises licensed under the Petroleum Rules not established"
  match TaxKernel.K.«export».readFlag facts with
  | .flag true => throw "export or refund treatment not established"
  | .bad _ => throw "export must be a boolean"
  | _ => pure ()
  let .num quantity := readKey facts TaxKernel.K.«quantity».name nonnegativeWhole
    | throw "positive whole quantity in thousandths of a litre required"
  if quantity == 0 then throw "positive whole quantity in thousandths of a litre required"
  let prepaid ← match readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
    | .absent => pure 0
    | .num amount => pure amount
    | _ => throw "recorded prepayment must be a nonnegative whole SBD amount for this purchase"
  if quantity % 100 == 50 then throw "half-cent rounding under section 3(8) not modelled"
  let grossCents := (quantity + 50) / 100
  if grossCents % 100 != 0 then throw "purchase Sales Tax is not representable in whole SBD"
  let gross := grossCents / 100
  if prepaid > gross then throw "recorded prepayment exceeds the calculated tax; excess not computed"
  let (tax, item) := if spend.good == .petrol then ("Sales tax (petroleum)", 12) else ("Sales tax (diesoline)", 13)
  return some (charge .excise tax quantity id (fun _ => gross) (credit := prepaid) (event := event)
    (bearer := .consumer) (statute := s!"Sales Tax Act (Cap. 125) ss. 2A–2B, 3(1), 3(8), Schedule One item {item} (10 cents per litre from licensed premises); Schedule Two"))

def fuelPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  let facts := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.filterMap fun (spend, index) =>
    if spend.good == .petrol || spend.good == .diesel then
      let event := s!"consumption {index + 1} ({spend.good.name})"
      some ((fuelPurchase spend (facts[index]?.getD Lean.Json.null) event).mapError (event ++ ": " ++ ·))
    else none

private def taggedPurchase (spend : Spend) (facts : Lean.Json) (good : Good) (tag : String) : Bool :=
  spend.good == good && TaxKernel.K.«sub».str facts == tag

private def paidTicketFacts (facts : Lean.Json) : Except String Unit := do
  match readKey facts TaxKernel.K.«quantity».name nonnegativeWhole with
  | .absent | .num 0 => pure ()
  | _ => throw "report each individual ticket as a purchase, not a quantity"
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "paid ticket amount required"
  if price.mantissa <= 0 then throw "paid ticket amount required"
  match TaxKernel.K.«sbTicketSalesTaxRelief».readText facts, readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "ticket relief or prior tax not modelled"

private def paidTicketCharge (facts : Lean.Json) (event description : String) (item : Nat) : Except String (Option Charge) := do
  paidTicketFacts facts
  return some (flatCharge .salesTax s!"Sales tax ({description})" 10 (base := 1) (event := event)
    (bearer := .consumer) (statute := s!"Sales Tax Act (Cap. 125) ss. 3(1), 3(2), 3(8), Schedule One item {item} ($10 per ticket)"))

private def overseasTicketPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  let .text purchaseCountry := TaxKernel.K.«purchaseCountry».readText facts
    | throw "ISO country of ticket purchase required"
  if purchaseCountry.length != 2 || !purchaseCountry.toList.all (fun letter => letter >= 'A' && letter <= 'Z') then
    throw "ISO country of ticket purchase required"
  if purchaseCountry != "SB" then return none
  let .num age := readKey facts TaxKernel.K.«ageAtTravelStart».name nonnegativeWhole
    | throw "age in completed years at commencement of travel required"
  if age < 2 then return none
  paidTicketCharge facts event "overseas travel ticket" 3

private def domesticTicketExcluded (facts : Lean.Json) (age : Int) (studentKey : String) : Except String Bool := do
  if age < 3 then return true
  if age >= 18 then return false
  let .flag student := readKey facts studentKey readBoolVal
    | throw "student status at the relevant date required for a passenger aged 3 to 17"
  return student

private def domesticPassengerExcluded (facts : Lean.Json) : Except String Bool := do
  if TaxKernel.K.«travelCountry».str facts != "SB" then throw "travel wholly within Solomon Islands required"
  let .num purchaseAge := readKey facts TaxKernel.K.«ageAtPurchase».name nonnegativeWhole
    | throw "age in completed years at ticket purchase required"
  let .num travelAge := readKey facts TaxKernel.K.«ageAtTravelStart».name nonnegativeWhole
    | throw "age in completed years at commencement of travel required"
  if travelAge < purchaseAge then throw "age at travel cannot be lower than age at purchase"
  let excludedAtPurchase ← domesticTicketExcluded facts purchaseAge "studentAtPurchase"
  let excludedAtTravel ← domesticTicketExcluded facts travelAge "studentAtTravelStart"
  if excludedAtPurchase != excludedAtTravel then
    throw "child or student exclusion changes between purchase and travel"
  return excludedAtPurchase

private def domesticAirTicketPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  let excluded ← domesticPassengerExcluded facts
  if excluded then return none
  paidTicketCharge facts event "domestic air travel ticket" 4

private def domesticSeaTicketPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  let excluded ← domesticPassengerExcluded facts
  if excluded then return none
  paidTicketFacts facts
  let .num fareCents := readKey facts TaxKernel.K.«domesticSeaTaxableFareCents».name nonnegativeWhole
    | throw "separate positive taxable fare in SBD cents required"
  if fareCents == 0 then throw "separate positive taxable fare in SBD cents required"
  if fareCents % 100 != 0 then throw "taxable fare not representable in whole SBD"
  if fareCents % 1000 != 0 then throw "ticket Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax "Sales tax (domestic sea travel ticket)" (fareCents / 1000)
    (base := fareCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 3(1), 3(2), 3(8), Schedule One item 5 (10% of the fare)"))

private def taggedPurchases (entity : CanonGlobal) (good : Good) (tag description : String)
    (assess : Lean.Json → String → Except String (Option Charge)) : List (Except String (Option Charge)) :=
  let facts := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.filterMap fun (spend, index) =>
    let record := facts[index]?.getD Lean.Json.null
    if taggedPurchase spend record good tag then
      let event := s!"consumption {index + 1} ({description})"
      some ((assess record event).mapError (event ++ ": " ++ ·))
    else none

private def overseasTicketPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .transport "overseasTravelTicket" "overseas travel ticket" overseasTicketPurchase

private def domesticAirTicketPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .transport "domesticAirTravelTicket" "domestic air travel ticket" domesticAirTicketPurchase

private def domesticSeaTicketPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .transport "domesticSeaTravelTicket" "domestic sea travel ticket" domesticSeaTicketPurchase

private def movieTicketPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "movie tickets supplied and used in Solomon Islands required"
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "paid movie ticket purchase required"
  if price.mantissa <= 0 then throw "paid movie ticket purchase required"
  let .num ticketCount := readKey facts TaxKernel.K.«ticketCount».name nonnegativeWhole
    | throw "positive movie ticket count for this purchase required"
  if ticketCount == 0 then throw "positive movie ticket count for this purchase required"
  match readKey facts TaxKernel.K.«quantity».name nonnegativeWhole with
  | .absent => pure ()
  | .num quantity =>
    if quantity == ticketCount then pure () else throw "conflicting count for the movie ticket purchase"
  | _ => throw "conflicting count for the movie ticket purchase"
  match TaxKernel.K.«unallocatedMovieTicketSupplies».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated movie tickets and other supplies not modelled"
  match TaxKernel.K.«sbMovieTicketSalesTaxRelief».readText facts,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "movie ticket relief or prior tax not modelled"
  if ticketCount % 2 != 0 then throw "movie ticket Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax "Sales tax (movie tickets)" (ticketCount / 2)
    (base := ticketCount) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 7 (50 cents per ticket)"))

private def movieTicketPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .recreation "movieTicket" "movie tickets" movieTicketPurchase

private def videoTapeHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "video tape hire supplied and used in Solomon Islands required"
  if !["GE", "AO"].contains (TaxKernel.K.«tapeClassification».str facts) then
    throw "GE or AO classification of hired tapes required"
  match TaxKernel.K.«videoEquipmentIncluded».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "combined tape and equipment hire not modelled"
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "paid hire amount required"
  if price.mantissa <= 0 then throw "paid hire amount required"
  let .num tapeCount := readKey facts TaxKernel.K.«tapeCount».name nonnegativeWhole
    | throw "positive count of physical tapes in this hire required"
  if tapeCount == 0 then throw "positive count of physical tapes in this hire required"
  match TaxKernel.K.«sbVideoTapeSalesTaxRelief».readText facts, readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "hire relief or prior tax not modelled"
  return some (flatCharge .salesTax "Sales tax (video tape hire)" (tapeCount * 2)
    (base := tapeCount) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 3(1), 3(2), 3(8), Schedule One item 6 ($2 per tape)"))

private def videoTapeHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .recreation "videoTapeHire" "video tape hire" videoTapeHirePurchase

private def checkPaidHire (facts : Lean.Json) (reliefKey : String) : Except String Unit := do
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "paid hire amount required"
  if price.mantissa <= 0 then throw "paid hire amount required"
  match readKey facts reliefKey readStrVal,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "hire relief or prior tax not modelled"

private def taxableHireCents (facts : Lean.Json) (reliefKey description : String) : Except String Int := do
  checkPaidHire facts reliefKey
  let .num hiringCents := readKey facts TaxKernel.K.«taxableHiringChargeCents».name nonnegativeWhole
    | throw "separate positive taxable hiring charge in SBD cents required"
  if hiringCents == 0 then throw "separate positive taxable hiring charge in SBD cents required"
  if hiringCents % 100 != 0 then throw "taxable hiring charge not representable in whole SBD"
  if hiringCents % 1000 != 0 then throw (description ++ " Sales Tax not representable in whole SBD")
  return hiringCents

private def videoEquipmentHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "video equipment hire supplied and used in Solomon Islands required"
  match TaxKernel.K.«videoTapeIncluded».readFlag facts, readKey facts TaxKernel.K.«tapeCount».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 | .flag false, .absent | .flag false, .num 0 => pure ()
  | _, _ => throw "combined tape and equipment hire not modelled"
  let hiringCents ← taxableHireCents facts "sbVideoEquipmentSalesTaxRelief" "equipment hire"
  return some (flatCharge .salesTax "Sales tax (video equipment hire)" (hiringCents / 1000)
    (base := hiringCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 3(1), 3(2), 3(8), Schedule One item 14 (10% of the hiring charge)"))

private def videoEquipmentHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .recreation "videoEquipmentHire" "video equipment hire" videoEquipmentHirePurchase

private def computerEquipmentHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "computer equipment hire supplied and used in Solomon Islands required"
  if ["computerServicesIncluded", "videoEquipmentIncluded", "videoTapeIncluded"].any (fun key =>
    match readKey facts key readBoolVal with
    | .absent | .flag false => false
    | _ => true) then throw "combined computer hire and other supplies not modelled"
  match readKey facts TaxKernel.K.«tapeCount».name nonnegativeWhole with
  | .absent | .num 0 => pure ()
  | _ => throw "combined computer hire and other supplies not modelled"
  let hiringCents ← taxableHireCents facts "sbComputerEquipmentSalesTaxRelief" "equipment hire"
  return some (flatCharge .salesTax "Sales tax (computer equipment hire)" (hiringCents / 1000)
    (base := hiringCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 15 (10% of the hire charge)"))

private def computerEquipmentHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .recreation "computerEquipmentHire" "computer equipment hire" computerEquipmentHirePurchase

private def isVesselAircraftHire (spend : Spend) (facts : Lean.Json) : Bool :=
  spend.good == .transport && ["vesselHire", "vesselLease", "aircraftHire", "aircraftLease"].contains (TaxKernel.K.«sub».str facts)

private def vesselAircraftHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "vessel or aircraft hire supplied and used in Solomon Islands required"
  match TaxKernel.K.«transportServicesIncluded».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated vessel or aircraft hire and other services not modelled"
  let reliefKey := "sbVesselAircraftHireSalesTaxRelief"
  match TaxKernel.K.«transportHirePurpose».readText facts with
  | .absent | .text "ordinary" => pure ()
  | .text "transportingSickPerson" | .text "transportingDeceasedPerson" =>
    if (TaxKernel.K.«sub».str facts).endsWith "Lease" then
      throw "special-purpose lease under the hiring exclusion not modelled"
    checkPaidHire facts reliefKey
    return none
  | _ => throw "vessel or aircraft hire purpose not established"
  let hiringCents ← taxableHireCents facts reliefKey "vessel or aircraft hire"
  return some (flatCharge .salesTax "Sales tax (vessel or aircraft hire or lease)" (hiringCents / 1000)
    (base := hiringCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 16 (10% of the hiring or leasing charge)"))

private def vesselAircraftHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  let facts := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.filterMap fun (spend, index) =>
    let record := facts[index]?.getD Lean.Json.null
    if isVesselAircraftHire spend record then
      let event := s!"consumption {index + 1} (vessel or aircraft hire or lease)"
      some ((vesselAircraftHirePurchase record event).mapError (event ++ ": " ++ ·))
    else none

private def isPlantMachineryHire (spend : Spend) (facts : Lean.Json) : Bool :=
  spend.good == .other && ["plantMachineryHire", "plantMachineryLease"].contains (TaxKernel.K.«sub».str facts)

private def plantMachineryHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "plant hire supplied and used in Solomon Islands required"
  match TaxKernel.K.«unallocatedPlantServices».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated plant hire and other supplies not modelled"
  let hiringCents ← taxableHireCents facts "sbPlantMachineryHireSalesTaxRelief" "plant hire"
  return some (flatCharge .salesTax "Sales tax (plant, machinery or equipment hire or lease)" (hiringCents / 1000)
    (base := hiringCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 17 (10% of the hiring or leasing charge)"))

private def plantMachineryHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  let facts := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.filterMap fun (spend, index) =>
    let record := facts[index]?.getD Lean.Json.null
    if isPlantMachineryHire spend record then
      let event := s!"consumption {index + 1} (plant, machinery or equipment hire or lease)"
      some ((plantMachineryHirePurchase record event).mapError (event ++ ": " ++ ·))
    else none

private def electronicRepairPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "electronic repair supplied and used in Solomon Islands required"
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "paid electronic repair amount required"
  if price.mantissa <= 0 then throw "paid electronic repair amount required"
  match TaxKernel.K.«unallocatedRepairSupplies».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated electronic repair and other supplies not modelled"
  match TaxKernel.K.«sbElectronicRepairSalesTaxRelief».readText facts,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "electronic repair relief or prior tax not modelled"
  let .num costCents := readKey facts TaxKernel.K.«taxableServiceCostCents».name nonnegativeWhole
    | throw "separate positive taxable service cost in SBD cents required"
  if costCents == 0 then throw "separate positive taxable service cost in SBD cents required"
  if costCents % 100 != 0 then throw "taxable service cost not representable in whole SBD"
  if costCents % 1000 != 0 then throw "electronic repair Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax "Sales tax (electronic repair)" (costCents / 1000)
    (base := costCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 18 (10% of the cost of service)"))

private def electronicRepairPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "electronicRepair" "electronic repair" electronicRepairPurchase

private def classifiedServicePurchase (service allocationKey reliefKey : String) (item : Nat)
    (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw s!"{service} supplied and used in Solomon Islands required"
  let .ok (.num price) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw s!"paid {service} amount required"
  if price.mantissa <= 0 then throw s!"paid {service} amount required"
  match readKey facts allocationKey readBoolVal with
  | .absent | .flag false => pure ()
  | _ => throw s!"unallocated {service} and other supplies not modelled"
  match readKey facts reliefKey readStrVal,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw s!"{service} relief or prior tax not modelled"
  let .num valueCents := readKey facts TaxKernel.K.«taxableServiceValueCents».name nonnegativeWhole
    | throw "separate positive taxable service value in SBD cents required"
  if valueCents == 0 then throw "separate positive taxable service value in SBD cents required"
  if valueCents % 100 != 0 then throw "taxable service value not representable in whole SBD"
  if valueCents % 1000 != 0 then throw s!"{service} Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax s!"Sales tax ({service})" (valueCents / 1000)
    (base := valueCents / 100) (event := event) (bearer := .consumer)
    (statute := s!"Sales Tax Act (Cap. 125) ss. 2, 3(1), 3(2), 3(8), Schedule One item {item} (10% of value)"))

private def tyreServicePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "tyreService" "tyre service"
    (classifiedServicePurchase "tyre service" "unallocatedTyreSupplies" "sbTyreServiceSalesTaxRelief" 22)

private def laundryServicePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "laundryService" "laundry service"
    (classifiedServicePurchase "laundry service" "unallocatedLaundrySupplies" "sbLaundryServiceSalesTaxRelief" 21)

private def hairdressingServicePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "hairdressingBarberBeautyService" "hairdressing, barber or beauty service"
    (classifiedServicePurchase "hairdressing, barber or beauty service" "unallocatedHairdressingSupplies"
      "sbHairdressingServiceSalesTaxRelief" 19)

private def realEstateAgencyPurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "agency service supplied and used in Solomon Islands required"
  match TaxKernel.K.«unallocatedAgencySupplies».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated agency and other supplies not modelled"
  match TaxKernel.K.«sbRealEstateAgencySalesTaxRelief».readText facts,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "agency service relief or prior tax not modelled"
  let .num receivableCents := readKey facts TaxKernel.K.«agencyConsiderationReceivableCents».name nonnegativeWhole
    | throw "separate agency consideration receivable in SBD cents required"
  if receivableCents == 0 then return none
  if receivableCents % 100 != 0 then throw "agency consideration not representable in whole SBD"
  if receivableCents % 1000 != 0 then throw "agency Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax "Sales tax (real estate agency)" (receivableCents / 1000)
    (base := receivableCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2, 3(1), 3(2), 3(8), Schedule One item 10 (10% of agency consideration receivable)"))

private def realEstateAgencyPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "realEstateAgency" "real estate agency" realEstateAgencyPurchase

private def contractServiceTaxYear (facts : Lean.Json) (year : Nat) : Except String Bool := do
  let billed := TaxKernel.K.«billOfCostsIssued».readFlag facts
  let billYear := readKey facts TaxKernel.K.«billOfCostsYear».name nonnegativeWhole
  match TaxKernel.K.«retainer».readFlag facts with
  | .flag true =>
    match billed, billYear with
    | .flag false, .absent => return false
    | .absent, .num issueYear | .flag true, .num issueYear =>
      if issueYear == 0 then throw "positive year of bill of costs issue required"
      return issueYear == Int.ofNat year
    | _, _ => throw "retainer bill of costs issue status and year not established"
  | .absent | .flag false =>
    match billed, billYear with
    | .absent, .absent => return true
    | _, _ => throw "bill of costs facts require retainer classification"
  | _ => throw "retainer status must be a boolean"

private def contractServicePurchase (year item : Nat) (service reliefKey : String)
    (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "contract service supplied and used in Solomon Islands required"
  if !(← contractServiceTaxYear facts year) then return none
  let .ok (.num receipt) := facts.getObjVal? TaxKernel.K.«amount».name
    | throw "consideration received for the contract service required"
  if receipt.mantissa <= 0 then throw "consideration received for the contract service required"
  match TaxKernel.K.«unallocatedContractSupplies».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated contract service and other supplies not modelled"
  match readKey facts reliefKey readStrVal,
      readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole with
  | .absent, .absent | .absent, .num 0 => pure ()
  | _, _ => throw "contract service relief or prior tax not modelled"
  let .num costCents := readKey facts TaxKernel.K.«contractServiceCostCents».name nonnegativeWhole
    | throw "separate positive contract service cost in SBD cents required"
  if costCents == 0 then throw "separate positive contract service cost in SBD cents required"
  if costCents % 100 != 0 then throw "contract service cost not representable in whole SBD"
  if costCents % 1000 != 0 then throw "contract service Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax s!"Sales tax ({service})" (costCents / 1000)
    (base := costCents / 100) (event := event) (bearer := .consumer)
    (statute := s!"Sales Tax Act (Cap. 125) ss. 2, 3(1), 3(2), 3(8), Schedule One item {item} (10% of contract service cost; retainer bill of costs rule)"))

private def accountingContractPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "accountingLegalSecurityService" "accounting, legal or security service"
    (contractServicePurchase entity.year 8 "accounting, legal or security service" "sbAccountingContractSalesTaxRelief")

private def professionalContractPurchase (year : Nat) (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  match TaxKernel.K.«serviceClass».readText facts with
  | .text "architectural" | .text "surveying" | .text "valuation" =>
    contractServicePurchase year 11 "professional service" "sbProfessionalContractSalesTaxRelief" facts event
  | _ => throw "separately classified architectural, surveying or valuation service required"

private def professionalContractPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .other "professionalService" "professional service" (professionalContractPurchase entity.year)

private def motorVehicleHirePurchase (facts : Lean.Json) (event : String) : Except String (Option Charge) := do
  if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
    throw "motor vehicle hire supplied and used in Solomon Islands required"
  match readKey facts TaxKernel.K.«hiringDays».name nonnegativeWhole with
  | .num 1 => pure ()
  | _ => throw "one documented full day of motor vehicle hire required"
  match readKey facts TaxKernel.K.«quantity».name nonnegativeWhole with
  | .absent | .num 1 => pure ()
  | _ => throw "each motor vehicle hire purchase must be separate"
  match TaxKernel.K.«unallocatedVehicleHireSupplies».readFlag facts with
  | .absent | .flag false => pure ()
  | _ => throw "unallocated motor vehicle hire and other supplies not modelled"
  checkPaidHire facts "sbMotorVehicleHireSalesTaxRelief"
  let .num rateCents := readKey facts TaxKernel.K.«dailyHiringRateCents».name nonnegativeWhole
    | throw "separate positive daily hiring rate in SBD cents required"
  if rateCents == 0 then throw "separate positive daily hiring rate in SBD cents required"
  if rateCents % 100 != 0 then throw "daily hiring rate not representable in whole SBD"
  if rateCents % 1000 != 0 then throw "motor vehicle hire Sales Tax not representable in whole SBD"
  return some (flatCharge .salesTax "Sales tax (motor vehicle hire)" (rateCents / 1000)
    (base := rateCents / 100) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(b), 3(1), 3(2), 3(8), Schedule One item 9 (10% of the daily hiring rate)"))

private def motorVehicleHirePurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  taggedPurchases entity .transport "motorVehicleHire" "motor vehicle hire" motorVehicleHirePurchase

def domesticExciseScope : String := "excise (Customs and Excise Act) not modelled"

def hasDomesticExciseGoods (entity : CanonGlobal) : Bool :=
  entity.consumption.any fun spend => [.spirits, .wine, .beer, .cigarettes, .tobaccoOther].contains spend.good

private def classifiedCompanyTelecomSale (sale : Supply) (facts : Lean.Json) : Bool :=
  sale.good == .communication &&
    (["sbGeneralConsumerPriceSbd", "sbRecordedPrepaidSalesTax"].any (fun field => (propVal facts field).isSome) ||
      (match TaxKernel.K.«sbTelecomSupplyBasis».readText facts with
       | .absent | .text "retailEndUser" => false
       | _ => true))

private def companySaleFacts (entity : CanonGlobal) : List (Supply × Lean.Json × Nat) :=
  let facts := arrField ((TaxKernel.K.«company».propVal entity.raw).getD Lean.Json.null) "sales"
  entity.company.sales.zipIdx.map fun (sale, index) => (sale, facts[index]?.getD Lean.Json.null, index + 1)

private def requireSaleYear (facts : Lean.Json) (year : Nat) : Except String Unit := do
  match TaxKernel.K.«date».readDate facts with
  | .text date =>
    match parseIsoDate date with
    | some (saleYear, _) => if saleYear != year then throw "sale date outside the rule year"
    | none => throw "valid sale date required"
  | .bad _ => throw "valid sale date required"
  | _ => pure ()

private def documentedTelecomPurchase (year : Nat) (event priceKey : String)
    (allowWholesale : Bool) (facts : Lean.Json) : Except String Charge := do
  match TaxKernel.K.«export».readFlag facts with
  | .flag true => throw "export treatment not established"
  | .bad _ => throw "export must be a boolean"
  | _ => pure ()
  requireSaleYear facts year
  match TaxKernel.K.«sbTelecomSupplyBasis».readText facts with
  | .text "providerWholesale" =>
    if !allowWholesale then throw "provider wholesale outside the household purchase scope"
    match TaxKernel.K.«sbTelecomVendorProvider».readFlag facts, TaxKernel.K.«sbTelecomBuyerProvider».readFlag facts with
    | .flag true, .flag true =>
      return flatCharge .salesTax "Sales tax (telecommunications wholesale between providers)" 0
        (event := event) (bearer := .consumer)
        (statute := "Sales Tax Act (Cap. 125) s. 3A; Telecommunications Act 2009 s. 2: wholesale between eligible service providers other than retail end use")
    | _, _ => throw "service provider licence or exemption must be established for both parties"
  | .text "retailEndUser" | .absent => pure ()
  | _ => throw "telecommunications supply basis not recognised"
  let .num price := readKey facts priceKey nonnegativeWhole
    | throw s!"positive whole-SBD actual price required in {priceKey}"
  if price == 0 then throw s!"positive whole-SBD actual price required in {priceKey}"
  let .num generalPrice := readKey facts TaxKernel.K.«sbGeneralConsumerPriceSbd».name nonnegativeWhole
    | throw "positive whole-SBD generally charged consumer price required"
  if generalPrice == 0 then throw "positive whole-SBD generally charged consumer price required"
  let .num recorded := readKey facts TaxKernel.K.«sbRecordedPrepaidSalesTax».name nonnegativeWhole
    | throw "same-sale vendor prepayment record or established zero required in whole SBD"
  let base := max price generalPrice
  if base % 10 != 0 then throw "purchase Sales Tax is not representable in whole SBD"
  let gross := base / 10
  if recorded > gross then throw "recorded prepayment exceeds the calculated tax; excess not computed"
  return charge .salesTax "Sales tax (documented telecommunications)" base id (fun _ => gross)
    (credit := recorded) (event := event) (bearer := .consumer)
    (statute := "Sales Tax Act (Cap. 125) ss. 2(d), 2A–2B, 3(1), 3(8), Schedule One item 1 (10 cents in the dollar), Schedule Two item 1")

private def companyTelecomAssessments (entity : CanonGlobal) : List (Except String Charge) :=
  if entity.entity != .company then [] else
  (companySaleFacts entity).filterMap fun (sale, facts, number) =>
    if classifiedCompanyTelecomSale sale facts then
      let event := s!"company sale {number} (telecommunications)"
      some ((documentedTelecomPurchase entity.year event "net" true facts).mapError fun why => s!"company sale {number}: {why}")
    else none

private def telecomPrepaymentTag : String := "telecomPrepayment"

private def householdTelecomPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  if entity.entity != .household then [] else
  taggedPurchases entity .communication telecomPrepaymentTag "telecommunications" (fun facts event => do
    if TaxKernel.K.«supplyCountry».str facts != "SB" || TaxKernel.K.«useCountry».str facts != "SB" then
      throw "telecommunications supplied and used in Solomon Islands required"
    match TaxKernel.K.«sbTelecomSalesTaxRelief».readText facts with
    | .absent => pure ()
    | _ => throw "telecommunications relief treatment not established"
    let .ok (.num paid) := facts.getObjVal? TaxKernel.K.«amount».name | throw "paid telecommunications purchase amount required"
    if paid.mantissa ≤ 0 then throw "paid telecommunications purchase amount required"
    return some (← documentedTelecomPurchase entity.year event "sbActualPriceSbd" false facts))

private def cookedTakeawayTag : String := "cookedFoodTakeaway"

private def cookedTakeawayPurchases (entity : CanonGlobal) : List (Except String (Option Charge)) :=
  if entity.entity != .household then [] else
  taggedPurchases entity .food cookedTakeawayTag "cooked takeaway food" (fun facts event => do
    requireSaleYear facts entity.year
    match TaxKernel.K.«export».readFlag facts with
    | .absent | .flag false => pure ()
    | _ => throw "cooked takeaway export treatment not established"
    classifiedServicePurchase "cooked takeaway food" "unallocatedTakeawaySupplies"
      "sbTakeawaySalesTaxRelief" 2 facts event)

private def ordinaryBasket (entity : CanonGlobal) : List Spend :=
  if entity.entity != .household then entity.consumption else
  let facts := TaxKernel.K.«consumption».arr entity.raw
  entity.consumption.zipIdx.filterMap fun (spend, index) =>
    let record := facts[index]?.getD Lean.Json.null
    if taggedPurchase spend record .communication telecomPrepaymentTag ||
        taggedPurchase spend record .food cookedTakeawayTag then none
    else some spend

def withScopeNotes (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args entity =>
      let existing := model.unsupported args entity
      existing ++ ((companyTelecomAssessments entity).filterMap fun result => match result with
        | .error reason => some ("Telecommunications Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++ ((householdTelecomPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Telecommunications Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++ ((cookedTakeawayPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Cooked takeaway food Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++ ((fuelPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Fuel Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((overseasTicketPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Overseas ticket Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((domesticAirTicketPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Domestic air ticket Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((domesticSeaTicketPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Domestic sea ticket Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((videoTapeHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Video tape hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((movieTicketPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Movie ticket Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((videoEquipmentHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Video equipment hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((computerEquipmentHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Computer equipment hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((vesselAircraftHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Vessel or aircraft hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((plantMachineryHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Plant, machinery or equipment hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((electronicRepairPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Electronic repair Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((tyreServicePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Tyre service Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((laundryServicePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Laundry service Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((hairdressingServicePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Hairdressing, barber or beauty service Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((realEstateAgencyPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Real estate agency Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((accountingContractPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Accounting, legal or security service Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((professionalContractPurchases entity).filterMap fun result => match result with
        | .error reason => some ("Professional service Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      ((motorVehicleHirePurchases entity).filterMap fun result => match result with
        | .error reason => some ("Motor vehicle hire Sales Tax not modelled: " ++ reason ++ " (Cap. 125)")
        | .ok _ => none) ++
      (if hasDomesticExciseGoods entity && !existing.contains domesticExciseScope then [domesticExciseScope] else []) }

def companySalesTax (company : Company) : Charge :=
  { vat.businessCharge { company with inputs := [] }
      (vatStatute ++ "; gross collection before relief under ss. 2B and 10 (not computed)") with oecd := .salesTax }

private def companySalesTaxCharges (entity : CanonGlobal) : List Charge :=
  if entity.entity != .company then [] else
  let ordinary := (companySaleFacts entity).filterMap fun (sale, facts, _) =>
    if classifiedCompanyTelecomSale sale facts then none else some sale
  (if ordinary.isEmpty then [] else [companySalesTax { entity.company with sales := ordinary }]) ++
    (companyTelecomAssessments entity).filterMap (fun result => result.toOption)

def families : List Family :=
  [{ name := "5112 Sales tax (Cap. 125)", covers := [.salesTax, .excise],
     run := fun _ g _ =>
       let basket := ordinaryBasket g
       (if basket.isEmpty then [] else [{ vat.basketCharge basket vatStatute with oecd := .salesTax }])
       ++ companySalesTaxCharges g
       ++ (householdTelecomPurchases g ++ cookedTakeawayPurchases g ++ fuelPurchases g ++ overseasTicketPurchases g ++
           domesticAirTicketPurchases g ++ domesticSeaTicketPurchases g ++
           videoTapeHirePurchases g ++ movieTicketPurchases g ++ videoEquipmentHirePurchases g ++ computerEquipmentHirePurchases g ++
           vesselAircraftHirePurchases g ++ plantMachineryHirePurchases g ++ electronicRepairPurchases g ++
           tyreServicePurchases g ++ laundryServicePurchases g ++ hairdressingServicePurchases g ++ realEstateAgencyPurchases g ++
           accountingContractPurchases g ++ professionalContractPurchases g ++ motorVehicleHirePurchases g).filterMap
         (fun result => match result with | .ok line => line | .error _ => none) }]

def absent : List Absent :=
  []

def notes : List String := ["SB 5112: Sales Tax Act (Cap. 125) reprint as in force 5 February 2024, Schedule One"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let facts := TaxKernel.K.«consumption».arr g.raw
  (if !g.consumption.isEmpty then ["goods tax (Goods Tax Act Cap. 122 s. 69, Second Schedule: imported goods 15 %, local manufactures 10 %, rice 5 %) is charged on the wholesale value, not in the basket: not modelled"] else [])
  ++ (if g.consumption.zipIdx.any (fun (spend, index) =>
       let record := facts[index]?.getD Lean.Json.null
       (spend.good == .transport && !taggedPurchase spend record .transport "overseasTravelTicket" &&
         !taggedPurchase spend record .transport "domesticAirTravelTicket" &&
         !taggedPurchase spend record .transport "domesticSeaTravelTicket" &&
         !taggedPurchase spend record .transport "motorVehicleHire" && !isVesselAircraftHire spend record) ||
       (spend.good == .recreation && !taggedPurchase spend record .recreation "videoTapeHire" &&
         !taggedPurchase spend record .recreation "movieTicket" &&
         !taggedPurchase spend record .recreation "videoEquipmentHire" &&
         !taggedPurchase spend record .recreation "computerEquipmentHire") ||
       (spend.good == .other && !isPlantMachineryHire spend record &&
         !taggedPurchase spend record .other "electronicRepair" &&
         !taggedPurchase spend record .other "tyreService" &&
         !taggedPurchase spend record .other "laundryService" &&
         !taggedPurchase spend record .other "hairdressingBarberBeautyService" &&
         !taggedPurchase spend record .other "realEstateAgency" &&
         !taggedPurchase spend record .other "accountingLegalSecurityService" &&
         !taggedPurchase spend record .other "professionalService")) then ["Schedule One items charged per ticket or on particular services (air tickets $10, sea fares 10 %, movie tickets, professional, accounting, legal, real estate, vehicle hire) not modelled"] else [])
  ++ (if hasDomesticExciseGoods g then [domesticExciseScope] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .restaurants, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1100 } == 0

end SbGlobal.Consumption

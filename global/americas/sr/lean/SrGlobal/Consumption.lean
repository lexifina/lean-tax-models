import SrGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Suriname 2025: Belasting over de Toegevoegde Waarde (5111); excises grade C

Sources (Belastingdienst Suriname, wetgeving page, fetched 2026-11-21; `sr/law/`, ARCHIVE_INDEX.tsv): Wet Belasting over
de Toegevoegde Waarde 2022 (S.B. 2022 no. 121, Wet van 12 oktober 2022, in force 1 January 2023); nadere wijziging
S.B. 2022 no. 148 (Wet van 30 december 2022); nadere wijziging S.B. 2023 no. 126 (Wet van 5 september 2023, scanned:
OCR `btw_sb2023_126_wijz.ocr.txt`). Grade B (the 2023 amendment read from OCR; no later rate law on the Belastingdienst
list).
* **Art. 4 (1)**: "Het tarief van de belasting bedraagt 10 (tien) procent." Art. 4 (3) as inserted by S.B. 2022/148 I C:
  5 % on the goods and services in bijlage 4; art. 4 (4): 25 % on the goods in bijlage 3 (large cars, motorcycles over
  125 cm3, pleasure craft, small aircraft, arms, fireworks).
* **Bijlage 4** as replaced by S.B. 2023/126 I D (in force 1 November 2023, new art. 68 (8)): (a) water by the state
  undertaking for household use, and water in packs of 5 gallons or more; (b) "de levering van electriciteit en
  prestaties ter zake en kookgas"; (c) domestic goods transport. Motor fuel, at 5 % in the 2022/148 bijlage 4, is no
  longer listed: the general 10 % applies (explanatory note: items dropped from the annexes fall under the general rate).
* **Bijlage 2 (exempt)** as replaced by S.B. 2023/126 I B (in force 1 October 2023): medical professions; "het
  binnenlands vervoer van personen over de weg en te water"; hospitals; medical aids and medicines; "verzekering van
  lokale ziektekosten en levensverzekering"; recognised education and school materials; financial services; listed
  goods: fresh vegetables, fresh chicken, fresh fish, eggs, flour, bread and cassava bread, rice, padi, milk, soya oil,
  matches, contraceptives, disposable nappies, bath soap, toilet paper.
* The zero rate on the rent of dwellings (old bijlage 1 (c)) lapsed on 1 November 2023 (S.B. 2023/126 I G): rent is
  taxable at 10 % where the landlord is an ondernemer above the art. 21 threshold.
* **Art. 21 (1)**: an ondernemer with taxable turnover of "SRD 1.000.000,- ... of minder" a calendar year is relieved of
  the obligations (threshold).
* Food: only the bijlage 2 staples are exempt; other food is taxable at 10 % (food read as exempt: lower bound,
  flagged). Insurance read as the exempt local health and life cover; other insurance is taxable (flagged).
* Annex 3(c): S.B. 2024 no. 12 of 19 January 2024 specifies four CET 8903 pleasure-craft codes; Wet BTW art. 4(4), S.B. 2022 no. 148, 25 percent. No annual index. Household retail prices include VAT; company sales are net. A tariff code is not an input deduction or customs valuation.
* Wet BTW art. 15(1)(c): eligible common input tax follows the fraction of taxable consideration, without first rounding the fraction to basis points. The charge retains the model money unit.
* Wet BTW art. 5(1), Annex 2(n), S.B. 2024 no. 7 p. 11: domestic rice and paddy identified by one of the sixteen listed CET lines are exempt, not zero-rated. Historical specification; exact code membership for 2025 and 2026 awaits verification of the later S.B. 2024 no. 61 schedule.
* Wet BTW art. 4(1),(4), Annex 3(b), S.B. 2022 no. 148 arts. I(D),(N), II(2); S.B. 2024 no. 12 pp. 3–4 (19 January 2024): 25% on motorcycles above 125 cm³. No annual index.
* Wet BTW arts. 4, 5, 9, 14–15: S.B. 2022 no. 121; no. 148 I(C,G,H), effective 1 January 2023; S.B. 2023 no. 126 I(B,D,F), Annexes 2 and 4 effective 1 October and 1 November 2023. National carriage is classified by subject, mode, boarding/loading and destination; no annual index.
* Wet BTW S.B. 2022 no. 121, arts. 4(1),(2)(e), 9(2)(a,g), 9(4)(a), 14–15, effective 1 January 2023: in-country outsourcing to an actual foreign business recipient not resident or established in SR is taxable at zero; ordinary domestic hotel accommodation is taxable at 10 percent irrespective of the billing country. Standing provisions on both year keys.
* Wet BTW S.B. 2022 no. 121, arts. 14(1)(b)(1°), 14(2), 15(1), 18–19; S.B. 2022 no. 148 I(I), art. 11(4). In both rule years the periodic input credit for an ordinary customs-paid import uses the VAT paid in that period, an import document identifying the entrepreneur and the eligible use, not a domestic rate applied to the purchase invoice. Import deferral requires separate authority.
* Wet BTW 2022 S.B. 121, arts. 13, 23(3)–(4), effective 1 January 2023. In 2025 and 2026 a purchaser owes the proportion of previously deducted input VAT attributable to consideration unpaid one year after it became enforceable; a refund request by the supplier is a different event.
* Wet BTW S.B. 2022 no. 121, arts. 1(h), 12(1)(a)-(b), 13, 27(1),(3), 28(1); effective 1 January 2023, both 2025 and 2026. Ordinary domestic business output on dated standard-rated supplies follows invoice issue or the statutory issue deadline. The payment term in the Gazette p. 143 invoice is not proof of receipt.
* Ordinary national consumer supplies: Wet BTW art. 12(1)(c), “op het tijdstip waarop de levering of de dienst wordt verricht”; arts. 12(2), 13, 24, 27(1),(2),(7); S.B. 2022 nos. 121 and 148 I(J), effective in 2025 and 2026. A later retail payment or optional till does not move the date of performance; importer resale, advances and special regimes are not presumed.
* Wet BTW 2022, arts. 4(1), 10(2), 12(1)–(2), 13, 27(1),(3), memo p. 117: “vooruitbetalingen, anders dan contractuele”. For 2025 and 2026 a reconciled voluntary pre-delivery price payment is not charged twice on the ordinary final business invoice. An unknown deposit, prior return or special rate is not evidence of prior tax.
* National ordinary seller, both 2025 and 2026: Wet BTW 2022 arts. 4(2)(b), 12(3)(a)-(b), 13, 28(1); S.B. 148 I(B): “levering van goederen die worden uitgevoerd”; incorrectly invoiced VAT becomes separately due when “de vergoeding geheel of gedeeltelijk wordt ontvangen”. A fully reconciled collection of the stated amount is not a taxable sale or an input credit; partial receipts without an established allocation are not priced.
* National VAT, 2025 and 2026: Wet BTW art. 4(1),(4), Annex 3(a), S.B. 2023 no. 126 art. I(C); S.B. 2024 no. 12 p. 3. Domestic passenger cars: meer dan 2.500 cm³ of met een cif-waarde van US$ 40.000 of meer, uitgezonderd motorvoertuigen middels elektrische aandrijving. S.B. 2022 no. 148 I(D): 25 (vijfentwintig) procent; ordinary rate 10 (tien) procent.
-/

namespace SrGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def vat : Vat :=
  { name := "Belasting over de Toegevoegde Waarde (BTW)", standard := 1000, reduced := 500, reduced2 := 2500, threshold := 1000000,
    classOf := fun gd => match gd with
      | .food | .medicines | .health | .education | .transport | .insurance | .financial => .exempt
      | .water | .electricity | .gas => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Wet BTW 2022 (S.B. 2022 no. 121) art. 4 (1) 10 %, art. 4 (3) 5 % bijlage 4, art. 4 (4) 25 % bijlage 3 (S.B. 2022 no. 148); bijlagen 2 and 4 as replaced by S.B. 2023 no. 126; art. 21 (1) SRD 1,000,000"

def vatF : Family := vatFamily "Belasting over de Toegevoegde Waarde (BTW)" vat vatStatute .vat .central

open Lean

inductive CraftLine where
  | native | ordinary | listed | exported | reduced | exempt | unresolved
  deriving BEq

def craftCode (facts : Json) : Bool :=
  ["8903.10.00", "89031000", "8903.91.00", "89039100", "8903.92.00", "89039200",
   "8903.99.00", "89039900"].contains (TaxKernel.K.«cetCode».str facts)

def motorcycleBand (facts : Json) : Option (Int × Int) :=
  match TaxKernel.K.«cetCode».str facts with
  | "8711.20.90" | "87112090" => some (50, 250)
  | "8711.30.90" | "87113090" => some (250, 500)
  | "8711.40.90" | "87114090" => some (500, 800)
  | "8711.50.90" | "87115090" => some (800, 0)
  | _ => none

def motorcycleLine (facts : Json) (low high : Int) : CraftLine :=
  let treatment := TaxKernel.K.«consumptionTaxTreatment».str facts
  let category := TaxKernel.K.«supplyCategory».str facts
  let event := TaxKernel.K.«transactionType».str facts
  let place := TaxKernel.K.«placeOfSupply».str facts
  let flags := ["export", "foreign", "import"]
  let names := ["good", "consumptionTaxTreatment", "supplyCategory", "transactionType", "placeOfSupply", "vehicleKind", "fuel"]
  if flags.any (fun key => (facts.getObjVal? key).toOption.any (fun value => !value.getBool?.isOk)) ||
    names.any (fun key => (facts.getObjVal? key).toOption.any (fun value => !value.getStr?.isOk)) then .unresolved
  else if ["amount", "net", "consumptionTaxBase"].any (fun key => (facts.getObjVal? key).toOption.any (fun value => (value.getInt?.toOption.getD (-1)) < 0)) then .unresolved
  else if treatment == "outside" then .native
  else if TaxKernel.K.«foreign».bool facts || TaxKernel.K.«import».bool facts || event == "import" then .unresolved
  else if ["zero", "exempt"].contains treatment then .native
  else if (TaxKernel.K.«export».bool facts || category == "exportedGoods") && ["", "export"].contains event &&
    ["", "exportedGoods"].contains category && ["", "lower2"].contains treatment then .exported
  else if TaxKernel.K.«export».bool facts || !["", "domestic", "sale", "purchase"].contains event || category != "" ||
    !["", "SR", "Suriname", "domestic"].contains place || !["", "other", "transport", "recreation"].contains (TaxKernel.K.«good».str facts) ||
    !["", "motorcycle"].contains (TaxKernel.K.«vehicleKind».str facts) || ["electric", "batteryElectric"].contains (TaxKernel.K.«fuel».str facts) then .unresolved
  else
    let fields := ["engineCcm", "engineCc"]
    let values := fields.filterMap fun key => (facts.getObjVal? key).toOption
    if values.any (fun value => !value.getInt?.isOk) then .unresolved else
    let sizes := (values.filterMap (fun value => value.getInt?.toOption)).filter (· != 0)
    let capacity := sizes.head?.getD 0
    if sizes.any (· != capacity) || (capacity != 0 && (capacity <= low || (high > 0 && capacity > high))) then .unresolved
    else if capacity == 0 && low < 125 then .unresolved
    else if capacity == 0 || capacity > 125 then
      if ["", "lower2"].contains treatment then .listed else .unresolved
    else if ["", "standard"].contains treatment then .ordinary else .unresolved

def carriageMarked (raw : Json) : Bool :=
  let subject := raw.getObjValD TaxKernel.K.«transportSubject».name
  ["publicPassengerTransport", "otherPassengerTransport", "freightTransport", "medicalTransport"].contains (TaxKernel.K.«supplyCategory».str raw) ||
    (!subject.isNull && subject != .str "" && (TaxKernel.K.«good».str raw == "transport" ||
      (TaxKernel.K.«transactionType».str raw == "service" && ["goods", "passengers", "patients"].contains (TaxKernel.K.«transportSubject».str raw))))

def foreignDestination (code : String) : Bool :=
  code != "SR" && code.length == 2 && (" AD AE AF AG AI AL AM AO AQ AR AS AT AU AW AX AZ BA BB BD BE BF BG BH BI BJ BL BM BN BO BQ BR BS BT BV BW BY BZ CA CC CD CF CG CH CI CK CL CM CN CO CR CU CV CW CX CY CZ DE DJ DK DM DO DZ EC EE EG EH ER ES ET FI FJ FK FM FO FR GA GB GD GE GF GG GH GI GL GM GN GP GQ GR GS GT GU GW GY HK HM HN HR HT HU ID IE IL IM IN IO IQ IR IS IT JE JM JO JP KE KG KH KI KM KN KP KR KW KY KZ LA LB LC LI LK LR LS LT LU LV LY MA MC MD ME MF MG MH MK ML MM MN MO MP MQ MR MS MT MU MV MW MX MY MZ NA NC NE NF NG NI NL NO NP NR NU NZ OM PA PE PF PG PH PK PL PM PN PR PS PT PW PY QA RE RO RS RU RW SA SB SC SD SE SG SH SI SJ SK SL SM SN SO SR SS ST SV SX SY SZ TC TD TF TG TH TJ TK TL TM TN TO TR TT TV TW TZ UA UG UM US UY UZ VA VC VE VG VI VN VU WF WS YE YT ZA ZM ZW ").contains (" " ++ code ++ " ")

def carriageLine (raw : Json) : CraftLine :=
  let category := TaxKernel.K.«supplyCategory».str raw
  let subject := TaxKernel.K.«transportSubject».str raw
  let categorySubject := match category with
    | "publicPassengerTransport" | "otherPassengerTransport" => "passengers"
    | "freightTransport" => "goods" | "medicalTransport" => "patients" | _ => ""
  let kind := if subject.isEmpty then categorySubject else subject
  let mode := TaxKernel.K.«transportMode».str raw
  let loading := TaxKernel.K.«loadingCountry».str raw
  let boarding := TaxKernel.K.«boardingCountry».str raw
  let dest := TaxKernel.K.«destinationCountry».str raw
  let source := if kind == "goods" then loading else boarding
  let treatment := TaxKernel.K.«consumptionTaxTreatment».str raw
  let names := ["transportSubject", "transportMode", "loadingCountry", "boardingCountry", "destinationCountry", "good", "supplyCategory", "placeOfSupply", "transactionType", "cetCode", "consumptionTaxTreatment"]
  let flags := ["export", "import", "foreign", "outgoingGoods", "roundTrip", "multiLeg"]
  let malformed := names.any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getStr?.isOk)) ||
    flags.any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getBool?.isOk)) ||
    ["amount", "net", "consumptionTaxBase"].any (fun key => (raw.getObjVal? key).toOption.any (fun value => (value.getInt?.toOption.getD (-1)) < 0)) ||
    ["legs", "stops", "viaCountries"].any (fun key => (raw.getObjVal? key).toOption.any (fun value => value.getArr?.toOption.map (·.isEmpty) != some true))
  if malformed || TaxKernel.K.«roundTrip».bool raw || TaxKernel.K.«multiLeg».bool raw || TaxKernel.K.«import».bool raw || TaxKernel.K.«foreign».bool raw ||
    TaxKernel.K.«cetCode».str raw != "" || !["", "other", "transport"].contains (TaxKernel.K.«good».str raw) ||
    !["", "service", "sale", "domestic"].contains (TaxKernel.K.«transactionType».str raw) ||
    !["", "SR", "Suriname", "domestic"].contains (TaxKernel.K.«placeOfSupply».str raw) ||
    (category != "" && categorySubject == "") || (categorySubject != "" && categorySubject != kind) ||
    (if kind == "goods" then boarding != "" else loading != "") then .unresolved
  else if source == "" && dest == "" && mode == "" && !TaxKernel.K.«outgoingGoods».bool raw && !TaxKernel.K.«export».bool raw &&
    ["standard", "lower1", "exempt", "zero", "outside"].contains treatment then .native
  else if source != "SR" || !(dest == "SR" || foreignDestination dest) then .unresolved
  else
    let domestic := dest == "SR"
    let knownMode := ["road", "water", "riverVessel", "seagoingShip", "air"].contains mode
    let dispatch := TaxKernel.K.«outgoingGoods».bool raw
    let result := if !knownMode then CraftLine.unresolved
      else if kind == "goods" then
        if domestic && dispatch then .exported
        else if domestic then .reduced
        else if ["air", "seagoingShip"].contains mode then .exported else .unresolved
      else if !domestic || dispatch then .unresolved
      else if kind == "patients" then .exempt
      else if kind == "passengers" then (if mode == "air" then .ordinary else .exempt)
      else .unresolved
    let label := match result with
      | .ordinary => "standard" | .reduced => "lower1" | .exempt => "exempt" | .exported => "zero" | _ => ""
    if (TaxKernel.K.«export».bool raw && result != .exported) || (!domestic && TaxKernel.K.«transactionType».str raw == "domestic") ||
      (treatment != "" && treatment != label) then .unresolved else result

def carriageCitation : String := "; Wet BTW arts. 4(1),(2)(c)–(d),(3), 5(1), 9(2)(b),(4)(b), 14–15; S.B. 2022 no. 148 I(G,H), S.B. 2023 no. 126 I(B,D,F): boarding/loading place and the separately specified passenger or freight service determine the VAT class."

def sourceService (raw : Json) : Bool :=
  ["outsourcedCallCentre", "outsourcing", "hotelAccommodation"].contains (TaxKernel.K.«serviceKind».str raw) ||
    (TaxKernel.K.«supplyCategory».str raw == "accommodation" && (raw.getObjVal? TaxKernel.K.«propertyCountry».name).isOk)

def sourceServiceLine (raw : Json) : CraftLine :=
  let field := strField raw
  let kind := field "serviceKind"
  let hotel := kind == "hotelAccommodation" || (kind == "" && field "supplyCategory" == "accommodation")
  let country := field "customerCountry"
  let treatment := field "consumptionTaxTreatment"
  let textKeys := ["serviceKind", "supplyCategory", "transactionType", "good", "placeOfSupply", "cetCode", "supplierCountry", "recipientClass",
    "propertyCountry", "performanceCountry", "customerCountry", "customerKind", "customerResidenceCountry", "receivingEstablishmentCountry", "consumptionTaxTreatment"]
  let flags := ["export", "import", "foreign", "customerEstablishedInSR", "isIntermediary", "mixedSupply", "underPetroleumAct", "specialRelief"]
  let invalid := textKeys.any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getStr?.isOk)) ||
    flags.any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getBool?.isOk)) ||
    ["amount", "net", "consumptionTaxBase"].any (fun key => (raw.getObjVal? key).toOption.any (fun value => (value.getInt?.toOption.getD (-1)) < 0))
  if invalid || carriageMarked raw || field "cetCode" != "" || !["", "other"].contains (field "good") ||
    !["", "SR"].contains (field "supplierCountry") || !["", "SR", "domestic", "Suriname"].contains (field "placeOfSupply") ||
    !["", "sale", "domestic", "service"].contains (field "transactionType") || !["", "general"].contains (field "recipientClass") ||
    ["import", "foreign", "isIntermediary", "mixedSupply", "underPetroleumAct", "specialRelief"].any (boolField raw ·) ||
    (raw.getObjVal? TaxKernel.K.«performanceCountries».name).isOk then .unresolved else
  let category := field "supplyCategory"
  let result := if hotel then
      if field "propertyCountry" == "SR" && ["", "exportedService", "accommodation"].contains category &&
        ["", "SR"].contains (field "performanceCountry") then CraftLine.ordinary else .unresolved
    else if !["outsourcedCallCentre", "outsourcing"].contains kind || field "performanceCountry" != "SR" || field "propertyCountry" != "" ||
      field "customerKind" != "business" || !["", "exportedService"].contains category ||
      !["", country].contains (field "customerResidenceCountry") || !["", country].contains (field "receivingEstablishmentCountry") then .unresolved
    else if country == "SR" then .ordinary
    else if foreignDestination country && (raw.getObjVal? TaxKernel.K.«customerEstablishedInSR».name).toOption == some (.bool false) then .exported
    else .unresolved
  let label := if result == .ordinary then "standard" else if result == .exported then "zero" else ""
  if (TaxKernel.K.«export».bool raw && result != .exported) || (treatment != "" && treatment != label) then .unresolved else result

def sourceServiceCitation : String := "; Wet BTW arts. 4(1),(2)(e), 9(2)(a,g), 9(4)(a), 14–15: material performance and actual recipient for outsourcing; property situs for hotel accommodation."

def passengerCodes : List String :=
  ["8703.21.00", "8703.21.90", "8703.22.90", "8703.23.20", "8703.23.30", "8703.23.40",
   "8703.24.90", "8703.31.90", "8703.32.20", "8703.32.40", "8703.33.90"]

def passengerMarked (facts : Json) : Bool :=
  let code := TaxKernel.K.«cetCode».str facts
  code.startsWith "8703" || code == "" && ["car", "passengerCar"].contains (TaxKernel.K.«vehicleKind».str facts)

def passengerLine (facts : Json) : CraftLine := Id.run do
  let text := strField facts
  let field := fun key => (facts.getObjVal? key).toOption
  let treatment := text "consumptionTaxTreatment"
  let event := text "transactionType"
  let category := text "supplyCategory"
  let flags := ["export", "import", "foreign"]
  let names := ["cetCode", "vehicleKind", "fuel", "currency", "good", "consumptionTaxTreatment", "transactionType", "supplyCategory", "placeOfSupply", "supplyCountry", "destinationCountry"]
  if names.any (fun key => (field key).any (fun value => !value.getStr?.isOk)) ||
    flags.any (fun key => (field key).any (fun value => !value.getBool?.isOk)) ||
    ["amount", "net", "consumptionTaxBase"].any (fun key => (field key).any (fun value => value.getInt?.toOption.getD (-1) < 0)) then return .unresolved
  if treatment == "outside" then return .native
  if TaxKernel.K.«import».bool facts || TaxKernel.K.«foreign».bool facts || !["", "SR", "Suriname", "domestic"].contains (text "placeOfSupply") ||
    !["", "SR"].contains (text "supplyCountry") ||
    !["", "domestic", "sale", "purchase", "export"].contains event || !["", "SRD"].contains (text "currency") ||
    !["", "other", "transport"].contains (text "good") || !["", "car", "passengerCar"].contains (text "vehicleKind") ||
    !["", "exportedGoods"].contains category then return .unresolved
  if TaxKernel.K.«export».bool facts || category == "exportedGoods" then
    return if ["", "export"].contains event && ["", "zero"].contains treatment && text "destinationCountry" != "SR" then .exported else .unresolved
  if event == "export" || !["", "SR"].contains (text "destinationCountry") then return .unresolved
  if ["exempt", "zero"].contains treatment then return .native
  let code := passengerCodes.find? fun listed => text "cetCode" == listed || text "cetCode" == listed.replace "." ""
  let capacities := ["engineCcm", "engineCc"].filterMap field
  if capacities.any (fun capacity => capacity.getInt?.toOption.getD (-1) < 0) then return .unresolved
  let sizes := (capacities.filterMap (fun value => value.getInt?.toOption)).filter (· != 0)
  let size := sizes.head?.getD 0
  if sizes.any (· != size) then return .unresolved
  let ordinaryRate := if ["", "standard"].contains treatment then CraftLine.ordinary else .unresolved
  let listedRate := if ["", "lower2"].contains treatment then CraftLine.listed else .unresolved
  if ["electric", "batteryElectric"].contains (text "fuel") then
    return if size == 0 && ["", "8703.90.00", "8703.9000", "87039000"].contains (text "cetCode") &&
      ["car", "passengerCar"].contains (text "vehicleKind") then ordinaryRate else .unresolved
  let some item := code | return .unresolved
  let cif := (field "cifValueUsd").bind (fun value => value.getNum?.toOption)
  if (field "cifValueUsd").isSome && cif.all (fun value => value.mantissa < 0) then return .unresolved
  let overlapping := item == "8703.23.40"
  let large := item == "8703.24.90" || item == "8703.33.90"
  if size != 0 && (overlapping && (size <= 2000 || size > 3000) || item == "8703.24.90" && size <= 3000 ||
    item == "8703.33.90" && size <= 2500 || !overlapping && !large && size > 2500) then return .unresolved
  let expensive := cif.any fun value => !(value < (40000 : JsonNumber))
  if large || overlapping && size > 2500 || expensive then
    return if ["petrol", "gasoline", "diesel"].contains (text "fuel") then listedRate else .unresolved
  if overlapping && size == 0 || !cif.any (fun value => value.mantissa > 0) then return .unresolved
  return ordinaryRate

def craftLine (facts : Json) : CraftLine :=
  if sourceService facts then sourceServiceLine facts else
  if carriageMarked facts then carriageLine facts else
  if passengerMarked facts then passengerLine facts else
  if let some (low, high) := motorcycleBand facts then motorcycleLine facts low high else
  if !craftCode facts then .native else
  let treatment := TaxKernel.K.«consumptionTaxTreatment».str facts
  let category := TaxKernel.K.«supplyCategory».str facts
  let invalid := ["export", "import", "foreign"].any (fun key => (facts.getObjVal? key).toOption.any (fun value => value.getBool?.isOk == false)) ||
    ["consumptionTaxTreatment", "supplyCategory", "transactionType"].any (fun key => (facts.getObjVal? key).toOption.any (fun value => value.getStr?.isOk == false))
  if invalid then .unresolved else if ["outside", "zero", "exempt"].contains treatment then .native
  else if TaxKernel.K.«transactionType».str facts == "import" || TaxKernel.K.«import».bool facts || TaxKernel.K.«foreign».bool facts then .unresolved
  else if TaxKernel.K.«export».bool facts || category == "exportedGoods" then .exported
  else if (treatment == "" || treatment == "lower2") && category == "" then .listed
  else .unresolved

def craftVat : Vat := { vat with classOf := fun _ => .reduced2 }

-- provenance: property (well-formedness of the parameter record)
theorem craftVat_valid : TaxKernel.Global.Vat.wf craftVat = true := by decide

def craftCitation : String := "; Wet BTW art. 4(4): 25 (vijfentwintig) procent; S.B. 2024 no. 12, Bijlage 3(c), CET 8903.10.00/91.00/92.00/99.00 (pleziervaartuigen). Art. 4(2)(b): delivery of exported goods."

def annexCitation (rows : List Json) (key : String) : String :=
  let relevant := rows.filter fun raw => (TaxKernel.K.«consumptionTaxBase».int raw (intField raw key)) != 0 && [CraftLine.ordinary, .listed, .exported, .reduced, .exempt].contains (craftLine raw)
  (if relevant.any sourceService then sourceServiceCitation else "") ++
  (if relevant.any passengerMarked then "; Wet BTW art. 4(1),(2)(b),(4), Annex 3(a); S.B. 2023 no. 126 art. I(C); S.B. 2024 no. 12 p. 3: passenger vehicles, cylinder capacity, USD CIF and electric propulsion." else "") ++
  (if relevant.any craftCode then craftCitation else "") ++
  (if relevant.any (fun raw => (motorcycleBand raw).isSome) then "; Wet BTW art. 4(1),(2)(b),(4), Annex 3(b), S.B. 2022 no. 148, art. I(N); S.B. 2024 no. 12 pp. 3–4: motorfietsen met een cilinderinhoud meer dan 125 cm³; otherwise the ordinary domestic rate applies." else "")

def routeCitationFor (rows : List Json) (key : String) : String :=
  if rows.any (fun raw => carriageMarked raw && (TaxKernel.K.«consumptionTaxBase».int raw (intField raw key)) != 0 && ![CraftLine.native, .unresolved].contains (craftLine raw)) then carriageCitation else ""

def craftFacts (input : CanonGlobal) (key : String) : List Json :=
  (arrField (if key == "consumption" then input.raw else input.raw.getObjValD TaxKernel.K.«company».name) key).toList

def statedBase (facts : Json) (amountKey : String) : Int :=
  let amount := TaxKernel.K.«consumptionTaxBase».int facts (-1)
  if amount >= 0 then amount else intField facts amountKey

def carriageValue (raw : Json) (key : String) : Bool :=
  statedBase raw key != 0 || [key, "consumptionTaxBase"].any (fun name => (raw.getObjVal? name).toOption.any (fun value => !value.getInt?.isOk))

def unresolvedCraft (items : List Json) (amountKey : String) : Bool :=
  items.any fun facts => (statedBase facts amountKey != 0 || ((passengerMarked facts || sourceService facts || carriageMarked facts) && carriageValue facts amountKey)) && craftLine facts == .unresolved

def undeterminedInput (input : CanonGlobal) : Bool :=
  (craftFacts input "inputs").any fun facts => ((craftCode facts || (motorcycleBand facts).isSome) && TaxKernel.K.«net».int facts != 0) || ((passengerMarked facts || sourceService facts || carriageMarked facts) && (TaxKernel.K.«net».int facts != 0 || carriageValue facts "net"))

def craftBasket (input : CanonGlobal) (prior : Charge) : Option Charge :=
  let facts := craftFacts input "consumption"
  if unresolvedCraft facts "amount" then none else
  if !facts.any (fun raw => [CraftLine.ordinary, .listed, .exported, .reduced, .exempt].contains (craftLine raw) && statedBase raw "amount" != 0) then some prior else
  let due := isum (input.consumption.zipIdx.map fun (item, index) =>
    match craftLine (facts.getD index .null) with
    | .reduced => ({ vat with classOf := fun _ => .reduced } : Vat).embedded item | .exempt => 0
    | .ordinary => vat.embedded { item with good := .other } | .listed => craftVat.embedded item | .exported => 0 | _ => vat.embedded item)
  some { prior with gross := due, due := due, statute := prior.statute ++ annexCitation facts "amount" ++ routeCitationFor facts "amount" }

inductive ImportInput where
  | native | unresolved | settled (direct common : Int)
  deriving BEq

def importEntry (raw : Json) (year : Int) : ImportInput :=
  let field := strField raw
  let entry := field "transactionType"
  let invalidNumber := fun (key : String) => (raw.getObjVal? key).toOption.any (fun value => (value.getInt?.toOption.getD (-1)) < 0)
  let nonzero := fun (key : String) => intField raw key != 0 || invalidNumber key
  let amounts := ["customsVatBase", "importVatAtCustoms", "importVatOnReturn"]
  let marked := (raw.getObjVal? TaxKernel.K.«import».name).toOption.any (fun value => value != .bool false && !value.isNull) || entry == "import" || amounts.any nonzero
  if !marked || !(nonzero "net" || amounts.any nonzero || nonzero "claimedDeduction") then .native else
  let paid := TaxKernel.K.«importVatAtCustoms».int raw
  let use := field "inputUse"
  let period := field "returnPeriod"
  let months := ["01", "02", "03", "04", "05", "06", "07", "08", "09", "10", "11", "12"]
  let differentPeriod := field "importPaymentPeriod" != period || (period != "" && !months.any (fun month => period == toString year ++ "-" ++ month))
  let names := ["transactionType", "good", "cetCode", "supplyCategory", "consumptionTaxTreatment", "serviceKind", "importCountry", "currency", "importVatCurrency", "inputUse", "supplyPurpose", "destinationCountry", "importPaymentPeriod", "returnPeriod", "importSettlement"]
  let invalid := names.any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getStr?.isOk)) ||
    ["import", "export", "importAccountingPermission", "importDocumentForCompany"].any (fun key => (raw.getObjVal? key).toOption.any (fun value => !value.getBool?.isOk)) ||
    (amounts ++ ["net", "claimedDeduction"]).any invalidNumber
  if invalid || (!TaxKernel.K.«import».bool raw && (entry != "import" || (raw.getObjVal? TaxKernel.K.«import».name).isOk)) ||
    !["", "import", "purchase"].contains entry || TaxKernel.K.«export».bool raw || TaxKernel.K.«importAccountingPermission».bool raw ||
    TaxKernel.K.«importVatOnReturn».int raw != 0 || paid <= 0 || (raw.getObjVal? TaxKernel.K.«claimedDeduction».name).isOk ||
    !["", "SR"].contains (field "importCountry") || !["", "SR"].contains (field "destinationCountry") || !["", "customsPaid"].contains (field "importSettlement") ||
    differentPeriod || !["", "SRD"].contains (field "currency") || !["", "SRD"].contains (field "importVatCurrency") ||
    (raw.getObjVal? TaxKernel.K.«importPaymentYear».name).toOption.any (fun value => value.getInt?.toOption != some year) ||
    !["", "other", "clothing"].contains (field "good") || field "cetCode" != "" || field "serviceKind" != "" || carriageMarked raw ||
    field "supplyCategory" != "" || !["", "standard"].contains (field "consumptionTaxTreatment") || field "supplyPurpose" != "" ||
    (raw.getObjVal? TaxKernel.K.«consumptionTaxBase».name).isOk ||
    (raw.getObjVal? TaxKernel.K.«customsVatBase».name).toOption.any (fun value => vat.outputTax [{ good := .other, net := value.getInt?.toOption.getD 0 }] != paid) then .unresolved else
  match (raw.getObjVal? TaxKernel.K.«importDocumentForCompany».name).toOption with
  | some (.bool false) => .settled 0 0
  | some (.bool true) => match use with
      | "taxableResale" => .settled paid 0
      | "exemptResale" => .settled 0 0
      | "commonOperatingMaterials" => .settled 0 paid
      | _ => .unresolved
  | _ => .unresolved

def importEntries (input : CanonGlobal) : List ImportInput :=
  (craftFacts input "inputs").map (importEntry · (TaxKernel.K.«year».int input.raw))

def importAllocationUnknown (input : CanonGlobal) (entries : List ImportInput) : Bool :=
  entries.contains .unresolved || (entries.any (· != .native) &&
    ((craftFacts input "sales").any (fun raw => TaxKernel.K.«net».int raw < 0 || statedBase raw "net" != TaxKernel.K.«net».int raw) ||
     input.company.inputs.any (fun item => item.net < 0) ||
     (input.company.sales.all (fun item => item.net == 0) && (input.company.inputs.zip entries).any (fun (item, entry) => match entry with
        | .settled _ common => common > 0 | .native => vat.inputTax [item] != 0 | .unresolved => true))))

def importCitation : String := "; Wet BTW arts. 11(3)–(4), 14(1)(b)(1°), 14(2), 15(1), 18–19: VAT paid at customs in the return period; import document and eligible use govern deduction. Border payment is not new output on this return."

def craftSupplies (input : CanonGlobal) (prior : Charge) : Option Charge :=
  let company := input.company
  if company.turnover ≤ vat.threshold then some prior else
  let facts := craftFacts input "sales"
  let imports := importEntries input
  let hasImports := imports.any (· != .native)
  if unresolvedCraft facts "net" || undeterminedInput input || importAllocationUnknown input imports then none else
  let hasCraft := facts.any (fun raw => [CraftLine.ordinary, .listed, .exported, .reduced, .exempt].contains (craftLine raw) && statedBase raw "net" != 0)
  if !hasCraft && company.inputs.isEmpty then some prior else
  let rows := company.sales.zipIdx.map fun (item, index) => (item, craftLine (facts.getD index .null))
  let output := isum (rows.map fun (item, treatment) => match treatment with
    | .reduced => ({ vat with classOf := fun _ => .reduced } : Vat).outputTax [{ item with exported := false }] | .exempt => 0
    | .ordinary => vat.outputTax [{ item with good := .other, exported := false }] | .listed => craftVat.outputTax [item] | .exported => 0 | _ => vat.outputTax [item])
  let total := isum (company.sales.map (·.net))
  let taxable := isum (rows.map fun (item, treatment) =>
    if treatment != .exempt && (treatment == .reduced || treatment == .ordinary || treatment == .listed || treatment == .exported || item.exported || vat.classOf item.good != .exempt) then item.net else 0)
  let direct := isum (imports.map fun entry => match entry with | .settled amount _ => amount | _ => 0)
  let inputTax := if !hasImports then vat.inputTax company.inputs else
    isum ((company.inputs.zip imports).map fun (item, entry) => match entry with
      | .settled _ common => common | _ => vat.inputTax [item])
  let ordinary := company.sales.all (fun item => item.net >= 0) && company.inputs.all (fun item => item.net >= 0) &&
    facts.all (fun raw => statedBase raw "net" == TaxKernel.K.«net».int raw)
  if !hasImports && !hasCraft && (!ordinary || taxable <= 0 || taxable >= total || inputTax <= 0) then some prior else
  let credit := if ordinary && total > 0 then divR .down (inputTax * taxable) total
    else if total <= 0 then inputTax else divR .down (inputTax * divR .up (BP * taxable) total) BP
  let due := output - credit - direct
  if !hasImports && !hasCraft && due == prior.due then some prior else
  let citation := (if hasImports then importCitation else "") ++ (if hasCraft then annexCitation facts "net" ++ routeCitationFor facts "net" else "") ++
    (if ordinary && 0 < taxable && taxable < total && inputTax > 0 then
      "; Wet BTW art. 15(1)(c), 'in dezelfde verhouding': eligible common input VAT times taxable consideration divided by total consideration, before whole-unit conversion." else "")
  some { prior with gross := due, due := due, statute := prior.statute ++ citation }

def importReturnCharges (args : List String) (input : CanonGlobal) (previous : List Charge) : List Charge :=
  let ordinaryCharges := vatF.run args input previous
  let purchaseOnly := input.entity == .company && input.company.turnover > vat.threshold && input.company.sales.isEmpty &&
    (importEntries input).any (fun entry => match entry with | .settled direct _ => direct > 0 | _ => false)
  if purchaseOnly then ordinaryCharges ++ [vat.businessCharge input.company vatStatute] else ordinaryCharges

def ratedFamily : Family := { vatF with run := fun args input previous =>
  (importReturnCharges args input previous).filterMap fun tax =>
    if tax.event == "basket" then craftBasket input tax
    else if tax.event == "supplies" then craftSupplies input tax else some tax }

inductive RiceLine where
  | native | exempt | unresolved
  deriving BEq

def riceCode (raw : Json) : Bool :=
  let code := TaxKernel.K.«cetCode».str raw
  code != "" && ["1006.10.10", "1006.10.90", "1006.20.10", "1006.20.20", "1006.20.30", "1006.20.40",
    "1006.30.10", "1006.30.20", "1006.30.30", "1006.30.40", "1006.30.50", "1006.30.60", "1006.30.70",
    "1006.30.80", "1006.40.10", "1006.40.90"].any (fun listed => code == listed || code == listed.replace "." "")

def riceLine (raw : Json) (key : String) : RiceLine :=
  if !riceCode raw then .native else
  let purchase := key == "inputs"
  let amountKey := if key == "consumption" then "amount" else "net"
  let amount := if purchase then TaxKernel.K.«net».int raw else statedBase raw amountKey
  if amount == 0 then .native else
  let invalid := ["export", "import", "foreign"].any (fun name => (raw.getObjVal? name).toOption.any (fun value => !value.getBool?.isOk)) ||
    ["good", "consumptionTaxTreatment", "supplyCategory", "transactionType", "placeOfSupply"].any (fun name =>
      (raw.getObjVal? name).toOption.any (fun value => !value.getStr?.isOk))
  let treatment := TaxKernel.K.«consumptionTaxTreatment».str raw
  let category := TaxKernel.K.«supplyCategory».str raw
  if invalid || amount < 0 then .unresolved
  else if !purchase && treatment == "outside" then .native
  else if !purchase && treatment == "zero" && (TaxKernel.K.«export».bool raw || category == "exportedGoods") &&
    !TaxKernel.K.«import».bool raw && !TaxKernel.K.«foreign».bool raw && ["", "export"].contains (TaxKernel.K.«transactionType».str raw) then .native
  else if TaxKernel.K.«foreign».bool raw || TaxKernel.K.«import».bool raw || TaxKernel.K.«export».bool raw ||
    !["", "SR", "Suriname", "domestic"].contains (TaxKernel.K.«placeOfSupply».str raw) ||
    !["", "domestic", "sale", "purchase"].contains (TaxKernel.K.«transactionType».str raw) ||
    !["", "food", "other"].contains (TaxKernel.K.«good».str raw) || !["", "food"].contains category ||
    !["", "exempt"].contains treatment || (purchase && statedBase raw "net" != amount) then .unresolved
  else .exempt

def riceState (input : CanonGlobal) (key : String) (state : RiceLine) : Bool :=
  (craftFacts input key).any fun raw => riceLine raw key == state

def riceAdjust {Item : Type} (items : List Item) (records : List Json) (key : String) (adjust : Item → Item) : List Item :=
  match items, records with
  | item :: rest, raw :: more => (if riceLine raw key == .exempt then adjust item else item) :: riceAdjust rest more key adjust
  | rest, _ => rest

def riceCitation : String := "; Wet BTW art. 5(1), Bijlage 2(n) rijst en padie; S.B. 2024 no. 7, p. 11, CET 1006: domestic exempt supplies, not zero-rated turnover (arts. 14-15). Exact code membership for this year is provisional pending verification of S.B. 2024 no. 61."

def citeRice (tax : Charge) : Charge := { tax with statute := tax.statute ++ riceCitation }

def riceRun (args : List String) (input : CanonGlobal) (previous : List Charge) : List Charge :=
  let basket := riceState input "consumption" .exempt
  let sales := riceState input "sales" .exempt
  let purchases := riceState input "inputs" .exempt
  let basketProblem := riceState input "consumption" .unresolved
  let businessProblem := riceState input "sales" .unresolved || riceState input "inputs" .unresolved
  if !(basket || sales || purchases || basketProblem || businessProblem) then ratedFamily.run args input previous else
  let company := input.company
  let active := company.turnover > vat.threshold
  let adjusted := { input with
    consumption := if basket then riceAdjust input.consumption (craftFacts input "consumption") "consumption" (fun item => { item with good := .food }) else input.consumption
    company := { company with
      sales := if sales then riceAdjust company.sales (craftFacts input "sales") "sales" (fun item => { item with good := .food, exported := false }) else company.sales
      inputs := if purchases then riceAdjust company.inputs (craftFacts input "inputs") "inputs" (fun item => { item with good := .food, exported := false }) else company.inputs } }
  (ratedFamily.run args adjusted previous).filterMap fun tax =>
    if (tax.event == "basket" && basketProblem) || (tax.event == "supplies" && active && businessProblem) then none
    else if (tax.event == "basket" && basket) || (tax.event == "supplies" && active && (sales || purchases)) then some (citeRice tax)
    else some tax

def purchaserDate (text : String) : Option (Nat × Nat × Nat) := do
  let [year, month, day] := text.splitOn "-" | none
  guard (year.length == 4 && month.length == 2 && day.length == 2 &&
    [year, month, day].all (fun part => part.toList.all Char.isDigit))
  let yy ← year.toNat?
  let mm ← month.toNat?
  let dd ← day.toNat?
  let leap := yy % 4 == 0 && (yy % 100 != 0 || yy % 400 == 0)
  let limit := if mm == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains mm then 30 else 31
  guard (yy > 0 && mm >= 1 && mm <= 12 && dd >= 1 && dd <= limit)
  return (yy, mm, dd)

def purchaserAmount (raw : Json) (year : Int) (companyPeriod : Option Json) : Option Int := do
  let allowed := ["role", "originalDueDate", "measurementDate", "originalInvoiceNet", "originalInvoiceVat",
    "paidGross", "originalInputDeduction", "priorYearInvoice", "amountAlreadyReversed", "invoiceId",
    "returnPeriod", "currency", "paidGrossAtAnniversary", "uncollectibleEstablished", "creditNote", "reimbursedGross"]
  let fields ← raw.getObj?.toOption
  guard (fields.toList.all (fun pair => allowed.contains pair.1))
  let field := fun (key : String) => (raw.getObjVal? key).toOption
  let amount := fun (key : String) => (field key).bind (fun value => value.getInt?.toOption)
  let text := strField raw
  guard ((field "currency").all (· == .str "SRD") && (field "invoiceId").all (fun value => value.getStr?.toOption.any (· != "")) &&
    (field "priorYearInvoice").all (fun value => value.getBool?.isOk))
  guard (["uncollectibleEstablished", "creditNote"].all (fun key => (field key).all (· == .bool false)) &&
    (field "reimbursedGross").all (fun value => value.getInt?.toOption == some 0))
  let net ← amount "originalInvoiceNet"
  let tax ← amount "originalInvoiceVat"
  let deducted ← amount "originalInputDeduction"
  let paid ← amount "paidGross"
  let reversed ← if (field "amountAlreadyReversed").isSome then amount "amountAlreadyReversed" else some 0
  let gross := net + tax
  guard (net >= 0 && tax >= 0 && deducted >= 0 && deducted <= tax && paid >= 0 && paid <= gross && reversed >= 0 && reversed <= deducted)
  let (original, month, day) ← purchaserDate (text "originalDueDate")
  let (measured, currentMonth, currentDay) ← purchaserDate (text "measurementDate")
  let period := Json.str ((text "measurementDate").take 7).toString
  guard (Int.ofNat measured == year && (field "returnPeriod").all (· == period) && companyPeriod.all (· == period))
  if deducted == 0 then return 0
  guard (net > 0 && original <= measured && !(month == 2 && day == 29))
  let anniversary := (original + 1) * 10000 + month * 100 + day
  let observation := measured * 10000 + currentMonth * 100 + currentDay
  if observation < anniversary then
    guard ((field "paidGrossAtAnniversary").isNone && reversed == 0)
    return 0
  guard (measured == original + 1 && currentMonth == month)
  let atDate ← if (field "paidGrossAtAnniversary").isSome then amount "paidGrossAtAnniversary" else do
    guard (observation == anniversary)
    pure paid
  guard (atDate >= 0 && atDate <= paid && (observation != anniversary || atDate == paid))
  let share := deducted * (gross - atDate)
  guard (share % gross == 0 && share / gross >= reversed)
  return share / gross - reversed

def purchaserAdjustment (input : CanonGlobal) : Option Int := do
  if input.entity != .company then return 0
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let raw := company.getObjValD TaxKernel.K.«vatAdjustments».name
  if raw.isNull then return 0
  let history ← raw.getArr?.toOption
  let entries := history.toList.filter fun item => !(item.isNull || item == Json.mkObj [] || TaxKernel.K.«role».str item == "supplier")
  guard (entries.all (fun item => TaxKernel.K.«role».str item == "buyer"))
  let ids := entries.map (fun item => TaxKernel.K.«invoiceId».str item)
  let periods := entries.map (fun item => ((TaxKernel.K.«measurementDate».str item).take 7).toString)
  let sellerIds := history.toList.filterMap fun item => if TaxKernel.K.«role».str item == "supplier" then (item.getObjVal? TaxKernel.K.«invoiceId».name).toOption.bind (·.getStr?.toOption) else none
  guard ((entries.length <= 1 || (!ids.contains "" && ids.eraseDups.length == ids.length && periods.eraseDups.length == 1)) && !ids.any (fun key => key != "" && sellerIds.contains key))
  let amounts ← entries.mapM (fun item => purchaserAmount item (TaxKernel.K.«year».int input.raw) (company.getObjVal? TaxKernel.K.«returnPeriod».name).toOption)
  let total := isum amounts
  let turnover := TaxKernel.K.«consumptionTaxThresholdTurnover».int company
  guard (total == 0 || TaxKernel.K.«consumptionTaxRegistered».bool company || (if turnover > 0 then turnover else input.company.turnover) > vat.threshold)
  return total

def purchaserRun (args : List String) (input : CanonGlobal) (previous : List Charge) : List Charge :=
  let ordinary := riceRun args input previous
  match purchaserAdjustment input with
  | some amount => if amount > 0 then ordinary ++ [charge .vat vat.name amount id id (event := "prior input deduction")
      (bearer := .entity) (statute := "Wet BTW 2022 art. 23(3)-(4), art. 13: proportion of previously deducted input VAT unpaid one year after enforceability, less the amount already reversed.")] else ordinary
  | none => ordinary

def purchaserNotes (input : CanonGlobal) : List String :=
  if (purchaserAdjustment input).isNone then
    ["Prior input VAT: purchaser adjustment not computed; total excludes this component. Verify invoice, enforceability, payment at the one-year date, earlier events, previous deductions/reversals, monetary precision, registration and return period (Wet BTW art. 23(3)-(4))."] else []

inductive InvoicePeriod where
  | native | unlinkedReceipt | unresolved | stated (amount : Option Int) | dated (change : Int) (usesPrior : Bool)

def invoiceMonth (stamp : Nat × Nat × Nat) : Nat := stamp.1 * 12 + stamp.2.1

def invoiceDay (stamp : Nat × Nat × Nat) : Nat := invoiceMonth stamp * 32 + stamp.2.2

def invoiceDateFields (row : Json) : Bool :=
  ["business", "consumer"].contains (TaxKernel.K.«customerType».str row) && ["invoiceDate", "supplyDate", "invoiceIssued"].any (fun key => (row.getObjVal? key).isOk)

def invoiceList (raw : Json) (key : String) : Option (List Json) := do
  let value := raw.getObjValD key
  if value.isNull then return []
  return (← value.getArr?.toOption).toList

def invoiceBlank (entry : Json) : Bool :=
  if entry.isNull || entry == Json.mkObj [] then true else
  let keys := ["net", "invoiceVat", "good", "transactionId", "invoiceId", "customerType", "supplyDate", "invoiceDate", "currency", "description"]
  entry.getObj?.toOption.any (fun fields => fields.toList.all (fun pair => keys.contains pair.1)) &&
    (entry.getObjVal? TaxKernel.K.«net».name).toOption.bind (·.getInt?.toOption) == some 0 &&
    (entry.getObjVal? TaxKernel.K.«invoiceVat».name).toOption.all (fun amount => amount.getInt?.toOption == some 0)

def receiptFields (receipt : Json) : Bool :=
  let keys := ["transactionId", "receiptId", "receiptDate", "receiptType", "currency", "grossReceived"]
  receipt.getObj?.toOption.any (fun fields => fields.toList.all (fun pair => keys.contains pair.1))

def receiptMaterial (receipt : Json) : Bool :=
  !receipt.isNull && receipt != Json.mkObj [] && (!receiptFields receipt ||
    ((receipt.getObjVal? TaxKernel.K.«grossReceived».name).toOption.bind (·.getInt?.toOption)) != some 0)

def orphanReceipt (company : Json) : Bool :=
  let period := TaxKernel.K.«returnPeriod».str company
  match invoiceList company "vatReceipts", invoiceList company "vatReceiptsToDate" with
  | some current, some cumulative => current.any receiptMaterial || cumulative.any (fun row => receiptMaterial row &&
      !((purchaserDate (TaxKernel.K.«receiptDate».str row)).any (fun stamp =>
        (purchaserDate (period ++ "-01")).any (fun close => invoiceMonth stamp < invoiceMonth close))))
  | _, _ => true

def invoiceTaxPoint (row : Json) (receipts : List Json) : Option Nat := do
  let keys := ["transactionId", "invoiceId", "customerType", "supplyDate", "invoiceDate", "invoiceIssued", "good", "net",
    "invoiceVat", "currency", "description", "paymentTermDays", "contractualAdvance", "creditNote", "export", "supplyCountry", "consumptionTaxTreatment"]
  let members ← row.getObj?.toOption
  guard (members.toList.all (fun pair => keys.contains pair.1))
  let field := fun (key : String) => (row.getObjVal? key).toOption
  let retail := TaxKernel.K.«customerType».str row == "consumer"
  guard ((retail || TaxKernel.K.«customerType».str row == "business") && ["other", "clothing"].contains (TaxKernel.K.«good».str row) &&
    (field "currency").all (· == .str "SRD") && (field "supplyCountry").all (· == .str "SR") &&
    (field "consumptionTaxTreatment").all (· == .str "standard") &&
    ["contractualAdvance", "creditNote", "export"].all (fun key => (field key).all (· == .bool false)) &&
    ["transactionId", "invoiceId", "description"].all (fun key => (field key).all (fun value => value.getStr?.isOk)) &&
    (field "paymentTermDays").all (fun value => value.getInt?.toOption.any (· >= 0)))
  let net ← (field "net").bind (·.getInt?.toOption)
  guard (net >= 0 && net * vat.standard % BP == 0 &&
    (field "invoiceVat").all (fun value => value.getInt?.toOption == some (net * vat.standard / BP)))
  let delivered ← purchaserDate (TaxKernel.K.«supplyDate».str row)
  let deadline := invoiceMonth delivered + 1
  if !retail && (field "invoiceDate").isNone then
    guard (field "invoiceIssued" == some (.bool false) && receipts.isEmpty)
    return deadline
  let issued ← if retail then do
      guard ((field "invoiceDate").isNone && (field "invoiceId").isNone && (field "invoiceIssued").all (· == .bool false))
      pure delivered
    else do
      let stamp ← purchaserDate (TaxKernel.K.«invoiceDate».str row)
      guard ((field "invoiceIssued").all (· == .bool true) && invoiceDay delivered <= invoiceDay stamp)
      pure stamp
  for receipt in receipts do
    let collected ← purchaserDate (TaxKernel.K.«receiptDate».str receipt)
    guard (receiptFields receipt && invoiceDay issued <= invoiceDay collected && TaxKernel.K.«receiptType».str receipt == "pricePayment" &&
      (receipt.getObjVal? TaxKernel.K.«currency».name).toOption.all (· == .str "SRD") &&
      ((receipt.getObjVal? TaxKernel.K.«grossReceived».name).toOption.bind (·.getInt?.toOption)).any (fun amount => amount >= 0 && amount <= net + net * vat.standard / BP))
  return if retail then invoiceMonth delivered else min (invoiceMonth issued) deadline

def advanceInvoiceBase (row : Json) (receipts : List Json) (period : Nat) (prior : Int) : Option Int := do
  guard (TaxKernel.K.«customerType».str row == "business" && (row.getObjVal? TaxKernel.K.«contractualAdvance».name).toOption == some (.bool false))
  let point ← invoiceTaxPoint row []
  let delivered ← purchaserDate (TaxKernel.K.«supplyDate».str row)
  let issued ← purchaserDate (TaxKernel.K.«invoiceDate».str row)
  guard (point == invoiceMonth issued && point <= period && TaxKernel.K.«transactionId».str row != "")
  let net := TaxKernel.K.«net».int row
  let totalVat := net * vat.standard / BP
  let mut earlierGross := 0
  let mut totalGross := 0
  let mut advanceSeen := false
  let mut identities : List String := []
  let mut seen : List Json := []
  for receipt in receipts do
    let stamp ← purchaserDate (TaxKernel.K.«receiptDate».str receipt)
    let amount ← (receipt.getObjVal? TaxKernel.K.«grossReceived».name).toOption.bind (·.getInt?.toOption)
    guard (receiptFields receipt && TaxKernel.K.«transactionId».str receipt == TaxKernel.K.«transactionId».str row &&
      TaxKernel.K.«receiptType».str receipt == "pricePayment" && (receipt.getObjVal? TaxKernel.K.«currency».name).toOption.all (· == .str "SRD") &&
      invoiceMonth stamp <= period && amount > 0 && !seen.contains receipt)
    seen := receipt :: seen
    if let some key := (receipt.getObjVal? TaxKernel.K.«receiptId».name).toOption then
      let identifier ← key.getStr?.toOption
      guard (identifier != "" && !identities.contains identifier)
      identities := identifier :: identities
    if invoiceDay stamp < invoiceDay delivered then
      advanceSeen := true
      if invoiceMonth stamp < point then earlierGross := earlierGross + amount
    else guard (invoiceDay stamp >= invoiceDay issued)
    totalGross := totalGross + amount
  guard (advanceSeen && totalGross <= net + totalVat && earlierGross * vat.standard % (BP + vat.standard) == 0)
  if point < period then
    guard (prior == totalVat)
    return 0
  let earlierVat := earlierGross * vat.standard / (BP + vat.standard)
  guard (prior == earlierVat)
  return net - (earlierGross - earlierVat)

def statedExport (row : Json) : Bool :=
  (row.getObjVal? TaxKernel.K.«export».name).toOption == some (.bool true) && (row.getObjVal? TaxKernel.K.«invoiceVat».name).isOk &&
    ["other", "clothing"].contains (TaxKernel.K.«good».str row)

def statedCollection (company row : Json) (period : Nat) : Option Int := do
  let field := fun (key : String) => (row.getObjVal? key).toOption
  let keys := ["transactionId", "invoiceId", "customerType", "supplyDate", "invoiceDate", "invoiceIssued", "good", "net",
    "invoiceVat", "currency", "description", "paymentTermDays", "creditNote", "contractualAdvance", "export", "supplyCountry"]
  let members ← row.getObj?.toOption
  guard (members.toList.all (fun pair => keys.contains pair.1) && TaxKernel.K.«transactionId».str row != "" &&
    (field "customerType").all (fun value => [.str "business", .str "consumer"].contains value) &&
    (field "currency").all (· == .str "SRD") && (field "supplyCountry").all (· == .str "SR") &&
    (field "invoiceIssued").all (· == .bool true) && ["contractualAdvance", "creditNote"].all (fun key => (field key).all (· == .bool false)) &&
    ["invoiceId", "description"].all (fun key => (field key).all (fun value => value.getStr?.isOk)) &&
    (field "paymentTermDays").all (fun value => value.getInt?.toOption.any (· >= 0)))
  let net ← (field "net").bind (·.getInt?.toOption)
  let stated ← (field "invoiceVat").bind (·.getInt?.toOption)
  let prior ← (company.getObjValD TaxKernel.K.«priorVatRecognisedOnTransaction».name).getInt?.toOption
  let supplied ← purchaserDate (TaxKernel.K.«supplyDate».str row)
  let issued ← purchaserDate (TaxKernel.K.«invoiceDate».str row)
  guard (net > 0 && stated >= 0 && prior >= 0 && invoiceDay supplied <= invoiceDay issued && invoiceMonth issued <= period)
  let cumulative ← (company.getObjValD TaxKernel.K.«vatReceiptsToDate».name).getArr?.toOption
  let payments := cumulative.toList.filter receiptMaterial
  let thisMonth := payments.filter (fun receipt => (purchaserDate (TaxKernel.K.«receiptDate».str receipt)).any (fun stamp => invoiceMonth stamp == period))
  if (company.getObjVal? TaxKernel.K.«vatReceipts».name).isOk then
    let entries ← (company.getObjValD TaxKernel.K.«vatReceipts».name).getArr?.toOption
    let current := entries.toList.filter receiptMaterial
    guard (current.length == thisMonth.length && current.eraseDups.length == current.length && thisMonth.all current.contains)
  guard (payments.eraseDups.length == payments.length)
  let mut earlier := 0
  let mut gross := 0
  let mut identities : List String := []
  for receipt in payments do
    let stamp ← purchaserDate (TaxKernel.K.«receiptDate».str receipt)
    let paid ← (receipt.getObjValD TaxKernel.K.«grossReceived».name).getInt?.toOption
    guard (receiptFields receipt && TaxKernel.K.«transactionId».str receipt == TaxKernel.K.«transactionId».str row &&
      TaxKernel.K.«receiptType».str receipt == "pricePayment" && (receipt.getObjVal? TaxKernel.K.«currency».name).toOption.all (· == .str "SRD") &&
      invoiceDay issued <= invoiceDay stamp && invoiceMonth stamp <= period && paid > 0)
    if let some raw := (receipt.getObjVal? TaxKernel.K.«receiptId».name).toOption then
      let identifier ← raw.getStr?.toOption
      guard (identifier != "" && !identities.contains identifier)
      identities := identifier :: identities
    gross := gross + paid
    if invoiceMonth stamp < period then earlier := earlier + paid
  guard (gross <= net + stated)
  if stated == 0 || gross == 0 then
    guard (prior == 0)
    return 0
  guard (gross == net + stated)
  if earlier == gross then
    guard (prior == stated)
    return 0
  guard (earlier == 0 && prior == 0)
  return stated

def invoiceMovement (input : CanonGlobal) (history : List Json) : Option InvoicePeriod := do
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let yr := TaxKernel.K.«year».int input.raw
  let period ← purchaserDate (TaxKernel.K.«returnPeriod».str company ++ "-01")
  guard (Int.ofNat period.1 == yr && (company.getObjVal? TaxKernel.K.«vatAccountingMethod».name).toOption.all (· == .str "ordinary") &&
    (company.getObjVal? TaxKernel.K.«designationInForce».name).toOption.all (· == .bool false) &&
    (company.getObjVal? TaxKernel.K.«salesBasis».name).toOption.all (· == .str "delivery"))
  let priorField := (company.getObjVal? TaxKernel.K.«priorVatRecognisedOnTransaction».name).toOption
  let prior ← match priorField with
    | none => some 0
    | some value => value.getInt?.toOption
  guard (prior >= 0)
  let postings := craftFacts input "sales"
  let ids := history.map (strField · "transactionId")
  let postedIds := (postings.map (strField · "transactionId")).filter (· != "")
  guard (!ids.contains "" && ids.eraseDups.length == ids.length && postedIds.eraseDups.length == postedIds.length &&
    (history.isEmpty || postings.all (fun row => TaxKernel.K.«transactionId».str row != "")))
  let linked ← history.mapM fun row => do
    let posted := postings.find? (fun sale => TaxKernel.K.«transactionId».str sale == TaxKernel.K.«transactionId».str row)
    if let some sale := posted then
      let members ← sale.getObj?.toOption
      guard (members.toList.all (fun pair => (row.getObjVal? pair.1).toOption == some pair.2))
      guard ((sale.getObjVal? TaxKernel.K.«net».name).isOk && (sale.getObjVal? TaxKernel.K.«good».name).isOk)
    return (row, posted.isSome)
  let own := postings.filter (fun row => invoiceDateFields row && !ids.contains (TaxKernel.K.«transactionId».str row))
  let lines := linked ++ own.map (fun row => (row, true))
  if lines.any (fun pair => TaxKernel.K.«customerType».str pair.1 == "consumer") then
    guard (["requiresInvoice", "resaleOfOwnImports"].all (fun key => (company.getObjVal? key).toOption.all (· == .bool false)) &&
      (importEntries input).all (· == .native))
  if let [(row, posted)] := lines then
    if statedExport row then
      guard (!posted || postings.any (fun sale => TaxKernel.K.«transactionId».str sale == TaxKernel.K.«transactionId».str row && TaxKernel.K.«export».bool sale))
      return .stated (statedCollection company row (invoiceMonth period))
  let receipts ← invoiceList company "vatReceipts"
  let toDate ← invoiceList company "vatReceiptsToDate"
  let current := receipts.filter receiptMaterial
  let cumulative := toDate.filter receiptMaterial
  guard (current.all (fun row => (purchaserDate (TaxKernel.K.«receiptDate».str row)).any (fun stamp => invoiceMonth stamp == invoiceMonth period)) &&
    cumulative.all (fun row => (purchaserDate (TaxKernel.K.«receiptDate».str row)).any (fun stamp => invoiceMonth stamp <= invoiceMonth period)) &&
    (!(company.getObjVal? TaxKernel.K.«vatReceiptsToDate».name).isOk || current.all (fun row => cumulative.contains row)))
  let payments := if (company.getObjVal? TaxKernel.K.«vatReceiptsToDate».name).isOk then cumulative else current
  guard (payments.all (fun receipt => TaxKernel.K.«transactionId».str receipt != "" && lines.any (fun pair => TaxKernel.K.«transactionId».str pair.1 == TaxKernel.K.«transactionId».str receipt)))
  let single := lines.length == 1 && history.length == 1
  guard (prior == 0 || single)
  let movements ← lines.mapM fun (row, posted) => do
    let received := payments.filter (fun receipt => TaxKernel.K.«transactionId».str receipt == TaxKernel.K.«transactionId».str row)
    let net := TaxKernel.K.«net».int row
    guard (isum (received.map (intField · "grossReceived")) <= net + net * vat.standard / BP)
    let ordinary : Option Int := do
      guard (prior == 0)
      let point ← invoiceTaxPoint row received
      return if point == invoiceMonth period then net else 0
    if let some amount := ordinary then return (amount - (if posted then net else 0), false)
    guard (single && priorField.isSome && (company.getObjValD TaxKernel.K.«vatReceiptsToDate».name).getArr?.isOk)
    if (company.getObjVal? TaxKernel.K.«vatReceipts».name).isOk then
      let thisMonth := cumulative.filter (fun receipt => (purchaserDate (TaxKernel.K.«receiptDate».str receipt)).any (fun stamp => invoiceMonth stamp == invoiceMonth period))
      guard ((company.getObjValD TaxKernel.K.«vatReceipts».name).getArr?.isOk && current.length == thisMonth.length && current.eraseDups.length == current.length && thisMonth.all current.contains)
    let amount ← advanceInvoiceBase row received (invoiceMonth period) prior
    return (amount - (if posted then net else 0), true)
  let change := isum (movements.map Prod.fst)
  guard (change == 0 || (input.company.inputs.all (fun item => item.net == 0) &&
    (craftFacts input "inputs").all (fun row => TaxKernel.K.«net».int row == 0 && statedBase row "net" == 0) && (importEntries input).all (· == .native)))
  return .dated change (movements.any Prod.snd)

def invoiceState (input : CanonGlobal) : InvoicePeriod := Id.run do
  if input.entity != .company then return .native
  let company := input.raw.getObjValD TaxKernel.K.«company».name
  let turnover := TaxKernel.K.«consumptionTaxThresholdTurnover».int company
  if !TaxKernel.K.«consumptionTaxRegistered».bool company && (if turnover > 0 then turnover else input.company.turnover) <= vat.threshold || TaxKernel.K.«salesBasis».str company == "taxPoint" then
    return if (craftFacts input "sales" ++ craftFacts input "vatTimingTransactions").any statedExport then .stated none else .native
  let some entries := invoiceList company "vatTimingTransactions" | return .unresolved
  let history := entries.filter (fun entry => !invoiceBlank entry)
  let sales := craftFacts input "sales"
  let special := TaxKernel.K.«vatAccountingMethod».str company == "designatedCash" || TaxKernel.K.«designationInForce».bool company
  if history.isEmpty && (!(company.getObjVal? TaxKernel.K.«returnPeriod».name).isOk || (!sales.any invoiceDateFields && !(special && sales.any (fun row => TaxKernel.K.«net».int row != 0)))) then
    if sales.any statedExport then return .stated none
    return if orphanReceipt company then .unlinkedReceipt else .native
  match invoiceMovement input history with
  | none => return .unresolved
  | some state => return state

def invoiceCitation : String := "; Wet BTW arts. 1(h), 12(1)(a)-(b), 13, 27(1),(3), 28(1): current ordinary B2B output follows invoice issue or the statutory issue deadline, not the payment term."

def supplierPeriodCitation (input : CanonGlobal) : String :=
  let rows := craftFacts input "sales" ++ craftFacts input "vatTimingTransactions"
  let has := fun (kind : String) => rows.any (fun row => !invoiceBlank row && invoiceDateFields row && TaxKernel.K.«customerType».str row == kind)
  if !has "consumer" then invoiceCitation else
    (if has "business" then invoiceCitation else "") ++ "; Wet BTW arts. 12(1)(c), 13, 24, 27(1),(2),(7) (S.B. 2022 no. 148): for an ordinary consumer supply without a required invoice, VAT is due on performance, not later settlement."

def invoiceRun (args : List String) (input : CanonGlobal) (previous : List Charge) : List Charge :=
  let original := purchaserRun args input previous
  match invoiceState input with
  | .native | .unlinkedReceipt | .stated none => original
  | .stated (some amount) => if amount == 0 then original else original ++
    [flatCharge .vat vat.name amount (event := "invoice VAT collected") (bearer := .consumer)
      (statute := "Wet BTW 2022 arts. 4(2)(b), 12(3)(a)-(b), 13: amount collected as VAT on a zero-rated goods export; remitted by the seller, not tax on the export price.")]
  | .unresolved => original.filter (fun item => !(item.oecd == .vat && item.event == "supplies"))
  | .dated change usesPrior =>
    let citation := if usesPrior then "; Wet BTW arts. 4(1), 10(2), 12(1)-(2), 13, 27(1),(3): ordinary business invoice, less VAT already recognised on linked voluntary advances before this invoice month." else supplierPeriodCitation input
    let increase := change * vat.standard / BP
    let charges := if change > 0 && input.company.sales.isEmpty && !original.any (fun item => item.oecd == .vat && item.event == "supplies") then
        original ++ [vat.businessCharge input.company vatStatute] else original
    charges.map fun item => if item.oecd == .vat && item.event == "supplies" then
      { item with
        base := item.base + change, relieved := item.relieved + change
        gross := item.gross + increase, due := item.due + increase, statute := item.statute ++ citation } else item

def invoiceNotes (input : CanonGlobal) : List String :=
  match invoiceState input with
  | .stated none => ["Invoice collection: additional VAT on the export invoice is not determined; ordinary supplies are retained. Verify the invoice, payment allocation, correction, prior recognition, accounting basis and return period (Wet BTW arts. 4, 12(3), 13)."]
  | .unlinkedReceipt => ["Invoice receipts: additional output VAT is not determined. The reported sales amount is retained; without a linked supply, classification, prior recognition and period, a receipt alone does not determine the complete return (Wet BTW arts. 12-13, 24, 27-28)."]
  | .unresolved => if (craftFacts input "sales" ++ craftFacts input "vatTimingTransactions").any (fun row =>
      TaxKernel.K.«customerType».str row == "consumer" && !(row.getObjVal? TaxKernel.K.«invoiceDate».name).isOk) then
      ["Invoice period: monthly consumer-supply VAT is not computed. Verify actual performance, any compulsory invoice, earlier consideration, import resale, accounting designation and input allocation (Wet BTW arts. 12-15, 24, 27)."]
    else ["Invoice period: monthly supplier VAT is not computed. Establish the ordinary domestic B2B invoice, dates, linked receipts and prior recognition; cash designation, advances, special supplies and changed input allocation are not assessed by this rule (Wet BTW arts. 12-15, 24, 27-28)."]
  | _ => []

def craftFamily : Family := { ratedFamily with run := invoiceRun }

def riceNotes (input : CanonGlobal) (active : Bool) : List String :=
  (if riceState input "consumption" .unresolved then
    ["Annex 2 rice: VAT basket not computed; location, transaction, adjustment or supplied classification needs resolution (Wet BTW arts. 4-5, S.B. 2024 no. 7)."] else []) ++
  (if active && (riceState input "sales" .unresolved || riceState input "inputs" .unresolved) then
    ["Annex 2 rice: net business VAT not computed; supply or purchase facts do not determine the domestic exemption and credit treatment (Wet BTW arts. 4-5, 14-15)."] else [])

def craftNotes (input : CanonGlobal) : List String :=
  invoiceNotes input ++ purchaserNotes input ++
  let facts := input.raw.getObjValD TaxKernel.K.«company».name
  let turnover := TaxKernel.K.«consumptionTaxThresholdTurnover».int facts
  let active := input.entity == .company && (TaxKernel.K.«consumptionTaxRegistered».bool facts ||
    (if turnover > 0 then turnover else input.company.turnover) > vat.threshold)
  let missing := fun (key amount : String) => (craftFacts input key).any fun raw =>
    (motorcycleBand raw).isSome && statedBase raw amount != 0 && craftLine raw == .unresolved
  let inputs := craftFacts input "inputs"
  (if missing "consumption" "amount" || (active && missing "sales" "net") then
    ["Annex 3(b) motorcycle: VAT not computed for the affected aggregate; resolve the invoice classification, cylinder capacity or supply/valuation facts (Wet BTW art. 4; S.B. 2024 no. 12 pp. 3–4)."] else []) ++
  (if active && inputs.any (fun raw => (motorcycleBand raw).isSome && TaxKernel.K.«net».int raw != 0) then
    ["Annex 3(b) motorcycle purchase: net supplier VAT not computed without the rate, invoice, business use and deduction allocation (Wet BTW arts. 14–16)."] else []) ++
  let missingCar := fun (key amount : String) => (craftFacts input key).any fun raw =>
    passengerMarked raw && carriageValue raw amount && craftLine raw == .unresolved
  (if missingCar "consumption" "amount" || (active && missingCar "sales" "net") then
    ["Annex 3(a) passenger car: VAT not computed for the affected aggregate. Verify the domestic goods supply, CET class, propulsion, displacement and USD CIF value (Wet BTW art. 4; S.B. 2024 no. 12 p. 3)."] else []) ++
  (if active && inputs.any (fun raw => passengerMarked raw && carriageValue raw "net") then
    ["Annex 3(a) passenger car purchase: deductible VAT is not determined by a vehicle classification alone (Wet BTW arts. 14–16)."] else []) ++
  let imports := importEntries input
  (if active && importAllocationUnknown input imports then
    ["Import VAT: periodic supplier VAT not computed. Verify customs settlement in the period, amount, document, eligible use and allocation; deferred, split and conflicting entries are not assessed (Wet BTW arts. 11, 14–15, 18–19)."] else []) ++
  (if input.entity == .company && !active && imports.any (· != .native) then ["Import VAT: the small-enterprise treatment of supplies does not determine VAT payable separately at customs (Wet BTW arts. 18–21)."] else []) ++
  let missingService := fun (key amount : String) => (craftFacts input key).any fun raw =>
    sourceService raw && carriageValue raw amount && sourceServiceLine raw == .unresolved
  (if missingService "consumption" "amount" || (active && missingService "sales" "net") then
    ["Service VAT not computed for the affected aggregate: verify the service, actual recipient, place, valuation and any separate relief (Wet BTW arts. 4, 5, 9)."] else []) ++
  (if active && inputs.any (fun raw => sourceService raw && (TaxKernel.K.«net».int raw != 0 || carriageValue raw "net")) then
    ["Service input: net VAT not computed without the qualifying invoice and deduction entitlement (Wet BTW arts. 14–15)."] else []) ++
  let missingRoute := fun (key amount : String) => (craftFacts input key).any fun raw =>
    carriageMarked raw && carriageValue raw amount && carriageLine raw == .unresolved
  (if missingRoute "consumption" "amount" || (active && missingRoute "sales" "net") then
    ["Carriage VAT not computed for the affected aggregate: the supplied service, route, place, dispatch evidence or rate determination is incomplete or inconsistent; foreign-place credit and multi-leg allocation are not assessed (Wet BTW arts. 4, 5, 9, 14–15)."] else []) ++
  (if active && inputs.any (fun raw => carriageMarked raw && (TaxKernel.K.«net».int raw != 0 || carriageValue raw "net")) then
    ["Carriage input: net business VAT not computed without an established input invoice, use and deduction allocation (Wet BTW arts. 14–15)."] else []) ++
  riceNotes input active ++
  (if unresolvedCraft ((craftFacts input "consumption").filter craftCode) "amount" then
    ["VAT basket not computed: the stated Annex 3(c) tariff code conflicts with the supply facts, or import valuation is required (Wet BTW arts. 4, 8, 10, 19)."] else []) ++
  (if active && unresolvedCraft ((craftFacts input "sales").filter craftCode) "net" then
    ["Net business VAT not computed: the stated Annex 3(c) tariff code conflicts with the sale facts, or import valuation is required (Wet BTW arts. 4, 8, 10, 19)."] else []) ++
  (if active && inputs.any (fun raw => craftCode raw && TaxKernel.K.«net».int raw != 0) then
    ["Net business VAT not computed: a purchase of Annex 3(c) craft does not establish deductible input tax, an eligible invoice and business use (Wet BTW arts. 14-16)."] else [])

def families : List Family := [craftFamily]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 13): Grondwet art. 155 lid 1: \"Belastingen worden geheven krachtens de wet\" (`sr/law/const_art-155.md`). No law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (the omzetbelasting was replaced by the BTW from 2023) (laws read include: Wet BTW 2022 (S.B. 2022 no. 121) art. 4, 21; Wet Inkomstenbelasting art. 47 lid 1: 36 percent; Wet Inkomstenbelasting 1922 art. 1 lid 3, art. 27 lid 2 (S.B. 2024 no. 3): not a binnenlandse bron of a non-resident: no tax, none withheld; Wet Dividendbelasting 1973 arts. 1-6 (S.B. 1981 no. 184, S.B. 1984 no. 109); 1.x model (see its summary.json); Wet Algemeen Pensioen 2014 (S.B. 2014 no. 113, 9 Sep 2014) art. 8: lid 1 3 % of the bijdragegrondslag)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := when (g.consumption.any fun s => s.good == .food) "food: only the bijlage 2 staples (fresh vegetables, chicken, fish, eggs, flour, bread, rice, milk, soya oil) are exempt; other food is taxable at 10 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .rent) "rent of dwellings: taxable at 10 % since 1 November 2023 (S.B. 2023/126), but a landlord with turnover of SRD 1,000,000 or less is not liable (art. 21): charged at 10 % (upper bound)"
  ++ when (g.consumption.any fun s => s.good == .insurance) "insurance read as exempt local health and life cover (bijlage 2); other insurance is taxable at 10 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel) "accijnzen on alcohol, tobacco and fuel not modelled (Wet Accijnzen not reached)"
  ++ craftNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .electricity, amount := 1050 } == 50
#guard vat.embedded { good := .petrol, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1100 } == 0
#guard vat.threshold == 1000000

end SrGlobal.Consumption

import MeGlobal.Pit

/-!
# Montenegro 2025 and 2026: property

* 4400 Real-estate transfer and stamp duties (Zakon o porezu na promet nepokretnosti (3 %)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)


* **4400 Real-estate transfer and stamp duties (incomplete)**: Zakon o porezu na promet nepokretnosti (3 %): porez na promet nepokretnosti: progressive 3-6 % on market value; the band limits are not in the B source and the act was not read ((PwC WWTS 2025 captures on disk))


## 4400 Porez na promet nepokretnosti
Source: Službeni list Crne Gore 28/2023; read from lexifina/montenegro-law `zakon/2023/333502` (commit 4995845c3, in force 1.1.2024).
* čl. 11 (28/2023): 3 % up to 150 000 EUR; 4 500 EUR + 5 % on the excess above 150 000; 22 000 EUR + 6 % on the excess above 500 000
* Hand check: purchase of 200 000: 4 500 + 2 500 = 7 000


National acquisition duty, 2025 and 2026: čl. 9 and 10(1), (4), statutory market assessment on an ordinary undervalued or unpriced acquisition; all consideration for public auction or bankruptcy sale. Čl. 11 tariff unchanged.

National transfer duty, both years, čl. 13(1): ‘kao osnivački ulog ili se povećava osnovni kapital, u skladu sa Zakonom o privrednim društvima’. A completed founding contribution or basic-capital increase is distinct from consideration in shares alone.

National transfer duty, čl. 6: ‘na koje se plaća porez na dodatu vrijednost’; 33/26 čl. 1–2 ‘i građevinskog zemljišta’, ‘od 1. aprila 2026. godine’. Only the whole documented supply; VAT Act čl. 4 and 72b. The purchase date is the statutory acquisition event under čl. 15.
ME national transfer duty, 2025 and 2026: art. 4(2) ‘svako sticanje prava svojine na nepokretnosti u Crnoj Gori’; art. 3 ‘Domaća i strana pravna i fizička lica izjednačena su’. The situs of the immovable, not the acquirer's residence, controls territorial scope. See
National transfer duty, 2025 and 2026: čl. 14(1)(1) “nasljednik prvog nasljednog reda, bračni drug i roditelj ostavioca”; “poklonoprimac prvog nasljednog reda i bračni drug poklonodavca”. Life Partnership Act čl. 67: “za vrijeme trajanja partnerstva” and “do momenta smrti partnera”. Transfer Duty amendment 132/26 expressly includes partners from 10 Sep 2026. See
National transfer duty, 2025 and 2026: čl. 12(1)(6) “do iznosa vrijednosti njihovog suvlasničkog dijela”; čl. 14(1)(4) “pri diobi zajedničke imovine zbog razvoda braka”; 132/26 čl. 2–3 “odnosno raskida životnog partnerstva lica istog pola” from 10.9.2026. Single assessed partition award; excess over the existing share uses the ordinary schedule. See
National in 2025 and 2026, transfer duty art. 14(1)(3): “na jedan naslijeđeni, odnosno na poklon primljeni stan”, “neprekidno živio u zajedničkom domaćinstvu najmanje godinu dana prije smrti ostavioca, odnosno prije prijema poklona”. A documented second-order recipient, a single apartment and continuous household with the donor/decedent. See
Montenegro, 2025 and 2026. Zakon o porezu na nepokretnosti, čl. 3(1) “na teritoriji Crne Gore”, čl. 4(1) “na dan 1. januara godine za koju se porez utvrđuje”, čl. 7(1) “nastaje 1. januara”. A purchase alone does not establish opening ownership. Domestic valuation, assessment, exemptions, and local amounts remain unsupported. See
National transfer duty, both 2025 and 2026: čl. 14 st. 2–3 “promijeni zanimanje prije isteka pet godina”, “u roku od 15 dana” and “plaća porez ... po stopi iz člana 11”. Previously granted farm-only relief, earlier-year title. The filing deadline is not the liability threshold. Prior transitional tariff and same-year reviews may require separate assessment. See
Montenegro, 2025 and 2026, national transfer duty: čl. 14(1)(2) “poljoprivrednik drugog nasljednog reda”, “imovinu koja mu služi za obavljanje poljoprivredne djelatnosti”, “neprekidno živio u zajedničkom domaćinstvu najmanje tri godine”; čl. 14(2)–(3) on change of occupation. Separate from the single apartment and unconditional family grounds. See
Montenegro national duty, 2025 and 2026: čl. 12 st. 1 tač. 4 “do 20 m2 po članu domaćinstva”, st. 2 “sa istom adresom stanovanja”; 132/26 čl. 1 i 3 “odnosno životnog partnera lica istog pola” from 10 September 2026; PR-OPPN “Oporeziva kvadratuta”, “Vrijednost u m2”. See
Montenegro national transfer duty, both 2025 and 2026: čl. 8 st. 2 “na nasljeđe od kojeg se odrekao, odnosno na ustupljeni dio nasljeđa”; čl. 14 st. 1 tač. 5 “na imovinu koja mu je ustupljena u ostavinskom postupku, koju bi naslijedio da se nasljednik - poklonodavac odrekao nasljeđa”. These are separate sides of the disposition
-/

namespace MeGlobal.Property
open TaxKernel TaxKernel.Global

/-- Zakon o porezu na promet nepokretnosti čl. 11 (redakcija Sl. list CG 28/2023, od 1.1.2024) -/
def p6meTransfer : TransferDuty := { name := "Porez na promet nepokretnosti", sched := Schedule.ofList [(0, 300), (150000, 500), (500000, 600)], higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

def acquisitionBases (g : CanonGlobal) : List Purchase :=
  let records := arrField g.raw "purchases"
  g.purchases.zipIdx.map fun (purchase, index) =>
    if boolField (records[index]?.getD Lean.Json.null) "mePublicAuctionOrBankruptcySale" then
      { purchase with assessed := -1 }
    else purchase

inductive CapitalTreatment where
  | ordinary | exempt | unclassified
  deriving BEq

def capitalTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : CapitalTreatment :=
  if g.entity != .company || !p6meTransfer.kinds.contains purchase.kind then .ordinary else
  let general := (record.getObjVal? "contributionInKind").toOption
  let event := (record.getObjVal? "mePropertyCapitalEvent").toOption
  match event with
  | none => if general.isNone || general == some (.bool false) then .ordinary else .unclassified
  | some (.str "formation") | some (.str "increase") =>
    if (general.isSome && general != some (.bool true)) || boolField record "mePublicAuctionOrBankruptcySale" then .unclassified else .exempt
  | _ => .unclassified

inductive AcquisitionTreatment where
  | ordinary | capital | vat | unresolvedCapital | unresolvedVat | outsideDomesticScope | family | partner | unresolvedFamily | unresolvedPartition | familyPartition | commonApartment | unresolvedApartment | farmInitial | farmOrdinary | farmChanged | unresolvedFarm
  | probateRenounced | probateAssigned | probateSubstitute | unresolvedProbate
  | unresolvedFirstHome | firstHomeBase (remaining : Int)
  | partitionShare (remaining : Int)

def acquisitionBeforeFamily (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : AcquisitionTreatment :=
  let domestic := match (record.getObjVal? "situs").toOption with
    | none => true
    | some (.str place) => place == "" || place.trimAscii.toString.toUpper == "ME"
    | _ => false
  if p6meTransfer.kinds.contains purchase.kind && !domestic then .outsideDomesticScope else
  let capital := capitalTreatment g purchase record
  match (record.getObjVal? "mePropertyVatSupply").toOption with
  | none => match capital with
    | .ordinary => .ordinary
    | .exempt => .capital
    | .unclassified => .unresolvedCapital
  | some supply =>
    if !p6meTransfer.kinds.contains purchase.kind then .ordinary else
    if capital != .ordinary || (record.getObjVal? "mePropertyCapitalEvent").isOk || boolField record "contributionInKind" then .unresolvedVat else
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let date := (day.bind fun value => value.getStr?.toOption).getD ""
    if day.isSome && (!validDate date || dateYear? date != some g.year) then .unresolvedVat else
    match supply with
    | .str "firstSupplyNewBuilding" =>
      if purchase.kind == .home || purchase.kind == .realEstate then .vat else .unresolvedVat
    | .str "authorisedBuildingLand" =>
      if purchase.kind != .land then .unresolvedVat else
      if g.year == 2025 then .ordinary else
      if g.year != 2026 || day.isNone then .unresolvedVat else
      if dateKey date < 20260401 then .ordinary else .vat
    | _ => .unresolvedVat

def partitionForm (record : Lean.Json) : String :=
  ((record.getObjVal? "acquisition").toOption.bind fun value => value.getStr?.toOption).getD ""

def isPartitionForm (form : String) : Bool :=
  ["partition", "divorcePartition", "partnershipDissolutionPartition"].contains form

def partitionTreatment (g : CanonGlobal) (record : Lean.Json)
    (form : String) (prior : AcquisitionTreatment) : AcquisitionTreatment :=
  match prior with
  | .outsideDomesticScope => .outsideDomesticScope
  | .ordinary =>
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let date := (day.bind fun value => value.getStr?.toOption).getD ""
    let price := (record.getObjVal? "price").toOption
    if (day.isSome && (!validDate date || dateYear? date != some g.year)) ||
       (price.isSome && (price.bind fun value => value.getInt?.toOption) != some 0) ||
       boolField record "mePublicAuctionOrBankruptcySale" || (record.getObjVal? "mePropertyVatSupply").isOk ||
       (record.getObjVal? "mePropertyCapitalEvent").isOk || boolField record "contributionInKind" then .unresolvedPartition else
    let relation := ((record.getObjVal? "relation").toOption.bind fun value => value.getStr?.toOption).getD ""
    if form == "divorcePartition" then
      if g.entity == .household && relation == "formerSpouse" then .familyPartition else .unresolvedPartition
    else if form == "partnershipDissolutionPartition" && (g.entity != .household || relation != "formerRegisteredLifePartner") then .unresolvedPartition
    else if form == "partnershipDissolutionPartition" && g.year == 2026 && dateKey date >= 20260910 then .familyPartition
    else
      let awards := (arrField g.raw "purchases").filter fun item => isPartitionForm (partitionForm item)
      let share := (record.getObjVal? "priorPartitionShareValue").toOption.bind fun value => value.getInt?.toOption
      let assessed := (record.getObjVal? "assessed").toOption.bind fun value => value.getInt?.toOption
      match share, assessed with
      | some previous, some award =>
        if awards.size != 1 || previous <= 0 || award <= 0 then .unresolvedPartition
        else if award <= previous then .partitionShare 0
        else if form == "partnershipDissolutionPartition" || relation == "formerSpouse" || relation == "formerRegisteredLifePartner" then .unresolvedPartition
        else .partitionShare (award - previous)
      | _, _ => .unresolvedPartition
  | _ => .unresolvedPartition

def commonApartmentTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json)
    (form titleDate relation : String) : AcquisitionTreatment :=
  let keys := ["immovableSubtype", "awardApartmentCount", "successionOrder", "sharedHouseholdSince", "familyReferenceDate"]
  if !keys.any (fun key => (record.getObjVal? key).isOk) then .unresolvedFamily else
  let text := fun key => ((record.getObjVal? key).toOption.bind fun value => value.getStr?.toOption).getD ""
  let number := fun key => (record.getObjVal? key).toOption.bind fun value => value.getInt?.toOption
  let started := text "sharedHouseholdSince"
  let ended := text "familyReferenceDate"
  let records := arrField g.raw "purchases"
  let possible := g.purchases.zipIdx.filter fun (item, index) =>
    let other := records[index]?.getD Lean.Json.null
    (item.kind == .home || item.kind == .realEstate) && ["gift", "inheritance"].contains (partitionForm other)
  if !(purchase.kind == .home || purchase.kind == .realEstate) || text "immovableSubtype" != "apartment" ||
     number "awardApartmentCount" != some 1 || number "successionOrder" != some 2 || possible.length != 1 ||
     !["parent", "sibling", "niece", "nephew", "siblingDescendant"].contains relation ||
     !validDate started || dateYear? started == some 0 || !validDate ended || !validDate titleDate || dateYear? titleDate != some g.year then .unresolvedApartment else
  let finish := dateKey ended
  if finish > dateKey titleDate || (form == "gift" && ended != titleDate) || finish < dateKey started + 10000 then .unresolvedApartment
  else .commonApartment

def secondOrderTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json)
    (form titleDate relation : String) : AcquisitionTreatment :=
  let apartment := commonApartmentTreatment g purchase record form titleDate relation
  match apartment with
  | .commonApartment => .commonApartment
  | _ =>
    let occupation := strField record "recipientOccupation"
    let use := strField record "recipientParcelUse"
    if occupation.isEmpty && use.isEmpty then apartment else
    let started := strField record "sharedHouseholdSince"
    let ended := strField record "familyReferenceDate"
    if ((record.getObjVal? "successionOrder").toOption.bind fun value => value.getInt?.toOption) != some 2 ||
       !validDate started || !validDate ended || !validDate titleDate || dateYear? started == some 0 ||
       dateYear? titleDate != some g.year || dateKey started > dateKey ended || dateKey ended > dateKey titleDate ||
       (form == "gift" && titleDate != ended) then .unresolvedFarm else
    let short := dateKey ended < dateKey started + 30000
    let leapBoundary := dateKey started % 10000 == 229 && dateKey ended == dateKey started + 29999
    let priorShare := (record.getObjVal? "priorPartitionShareValue").toOption
    if form == "inheritance" && purchase.kind == .land && dateYear? ended == some g.year && purchase.assessed > 0 &&
       (strField record "originalRelief").isEmpty && (strField record "priorRecovery").isEmpty &&
       (priorShare.isNone || priorShare == some .null || (priorShare.bind fun value => value.getInt?.toOption) == some 0) &&
       (occupation == "nonFarmer" || ["rentedToFarmer", "nonAgricultural"].contains use || (short && !leapBoundary)) then .farmOrdinary else
    if occupation != "farmer" || use != "ownAgriculture" || short then .unresolvedFarm else
    let changeValue := (record.getObjVal? "occupationChangedOn").toOption
    let changed := strField record "occupationChangedOn"
    if !["", "article14(1)(2)"].contains (strField record "originalRelief") ||
       !["", "outstanding"].contains (strField record "priorRecovery") then .unresolvedFarm else
    if changeValue.isNone || changeValue == some .null || changeValue == some (.str "") then .farmInitial else
    if !validDate changed || dateKey changed <= dateKey ended then .unresolvedFarm else
    if dateKey changed > dateKey ended + 50000 then .farmInitial else
    if dateYear? changed != some g.year then
      if dateKey changed > dateKey titleDate then .farmInitial else .unresolvedFarm
    else if dateYear? ended != some g.year || dateKey changed < dateKey titleDate ||
            dateKey changed == dateKey ended + 50000 || purchase.assessed <= 0 ||
            strField record "originalRelief" != "article14(1)(2)" || strField record "priorRecovery" != "outstanding" then .unresolvedFarm
    else .farmChanged


def firstHomeTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json)
    (prior : AcquisitionTreatment) : AcquisitionTreatment :=
  match prior with
  | .ordinary =>
    let evidence := (record.getObjVal? "meFirstHome").toOption.getD Lean.Json.null
    if g.entity != .household || !purchase.firstHome ||
       (purchase.kind != .home && purchase.kind != .realEstate) then .ordinary else
    let fact := fun key => (evidence.getObjVal? key).toOption
    let flag := fun key => (fact key).bind fun val => val.getBool?.toOption
    let number := fun key => (fact key).bind fun val => val.getInt?.toOption
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let date := (day.bind fun val => val.getStr?.toOption).getD ""
    let claims := g.purchases.filter fun item => item.firstHome && (item.kind == .home || item.kind == .realEstate)
    let form := (record.getObjVal? "acquisition").toOption
    if (day.isSome && (!validDate date || dateYear? date != some g.year)) ||
       (form.isSome && form != some (.str "purchase") && form != some (.str "sale")) || flag "wholeResaleDwelling" != some true ||
       purchase.additionalHome || purchase.price <= 0 || claims.length != 1 || boolField record "newBuild" ||
       boolField record "mePublicAuctionOrBankruptcySale" ||
       boolField record "contributionInKind" || (record.getObjVal? "mePropertyCapitalEvent").isOk then .unresolvedFirstHome else
    let personal := [flag "adult", flag "citizenME", flag "domiciledME", flag "housingNeed"]
    let owned := flag "ownsDwellingME"
    if personal.contains (some false) || owned == some true then .ordinary else
    if personal.contains none || owned != some false then .unresolvedFirstHome else
    let area := number "areaHundredthsM2"
    match area with
    | some surface =>
      if surface <= 0 then .unresolvedFirstHome else
      if surface <= 2000 then .firstHomeBase 0 else
      match number "otherFamily", number "partnerFamily" with
      | some relatives, some partners =>
        if relatives < 0 || partners < 0 then .unresolvedFirstHome else
        let commonCap := 2000 * (1 + relatives)
        if surface <= commonCap then .firstHomeBase 0 else
        if partners > 0 && g.year == 2026 && day.isNone then .unresolvedFirstHome else
        let cap := commonCap + (if g.year == 2026 && dateKey date >= 20260910 then 2000 * partners else 0)
        if surface <= cap then .firstHomeBase 0 else
        match number "uniformEuroPerM2" with
        | some unit =>
          let scaled := (surface - cap) * unit
          if unit <= 0 || surface * unit != 100 * p6meTransfer.base purchase || scaled % 100 != 0 then .unresolvedFirstHome
          else .firstHomeBase (scaled / 100)
        | none => .unresolvedFirstHome
      | _, _ => .unresolvedFirstHome
    | none => .unresolvedFirstHome
  | other => other

def normalAcquisition (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : AcquisitionTreatment :=
  let prior := acquisitionBeforeFamily g purchase record
  let form := partitionForm record
  if !p6meTransfer.kinds.contains purchase.kind then prior else
  if isPartitionForm form then partitionTreatment g record form prior else
  if form != "gift" && form != "inheritance" then firstHomeTreatment g purchase record prior else
  match prior with
  | .outsideDomesticScope => .outsideDomesticScope
  | .ordinary =>
    let price := (record.getObjVal? "price").toOption
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let date := (day.bind fun value => value.getStr?.toOption).getD ""
    if g.entity != .household || (price.isSome && (price.bind fun value => value.getInt?.toOption) != some 0) ||
       (day.isSome && (!validDate date || dateYear? date != some g.year)) ||
       boolField record "mePublicAuctionOrBankruptcySale" || (record.getObjVal? "mePropertyVatSupply").isOk ||
       (record.getObjVal? "mePropertyCapitalEvent").isOk || boolField record "contributionInKind" then .unresolvedFamily else
    match ((record.getObjVal? "relation").toOption.bind fun value => value.getStr?.toOption).getD "" with
    | "child" | "spouse" => .family
    | "parent" => if form == "inheritance" then .family else secondOrderTreatment g purchase record form date "parent"
    | relation@"sibling" | relation@"niece" | relation@"nephew" | relation@"siblingDescendant" => secondOrderTreatment g purchase record form date relation
    | "registeredLifePartner" => if form == "gift" then .partner else .unresolvedFamily
    | "registeredLifePartnerUntilDeath" => if form == "inheritance" then .partner else .unresolvedFamily
    | "unrelated" =>
      let order := (record.getObjVal? "successionOrder").toOption
      if order.isSome && (order.bind fun value => value.getInt?.toOption) != some 0 then .unresolvedApartment
      else if purchase.assessed > 0 then .ordinary else .unresolvedFamily
    | _ => .unresolvedFamily
  | _ => .unresolvedFamily

def probateOtherGround (prior : AcquisitionTreatment) : Bool :=
  match prior with
  | .family | .partner | .commonApartment | .farmInitial => true
  | _ => false

def acquisitionTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : AcquisitionTreatment :=
  let prior := normalAcquisition g purchase record
  let entry := (record.getObjVal? "meProbate").toOption.getD Lean.Json.null
  if !p6meTransfer.kinds.contains purchase.kind || entry == .null || entry == Lean.Json.mkObj [] then prior else
  match acquisitionBeforeFamily g purchase record with
  | .outsideDomesticScope => .outsideDomesticScope
  | .ordinary =>
    let form := partitionForm record
    let role := strField entry "role"
    let finalDay := strField entry "finalOn"
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let price := (record.getObjVal? "price").toOption
    let delivery := (entry.getObjVal? "notification").toOption
    if g.entity != .household || strField entry "scope" != "wholeRecordedInterest" ||
       (strField record "situs").trimAscii.toString.toUpper != "ME" ||
       (delivery.isSome && delivery != some (.str "timely")) ||
       !validDate finalDay || dateYear? finalDay != some g.year || (day.isSome && day != some (.str finalDay)) ||
       (price.isSome && (price.bind fun value => value.getInt?.toOption) != some 0) ||
       boolField record "mePublicAuctionOrBankruptcySale" || (record.getObjVal? "mePropertyVatSupply").isOk ||
       (record.getObjVal? "mePropertyCapitalEvent").isOk || boolField record "contributionInKind" then .unresolvedProbate else
    let actor := (strField entry "partyRef").trimAscii.toString
    let other := (strField entry "otherHeirRef").trimAscii.toString
    let farmReview := (record.getObjVal? "occupationChangedOn").isOk || (record.getObjVal? "originalRelief").isOk
    if actor.isEmpty || (farmReview && role != "receivingCoheir") then .unresolvedProbate else
    if role == "renouncingHeir" then
      if form == "inheritance" && !(entry.getObjVal? "otherHeirRef").isOk && !(entry.getObjVal? "alternativeRef").isOk then .probateRenounced else .unresolvedProbate
    else if other.isEmpty || other == actor then .unresolvedProbate else
    if role == "assigningCoheir" then
      if form == "inheritance" && !(entry.getObjVal? "alternativeRef").isOk then .probateAssigned else .unresolvedProbate
    else if role != "receivingCoheir" || form != "gift" then .unresolvedProbate else
    let alternate := (strField entry "alternativeRef").trimAscii.toString
    if farmReview then
      if alternate.isEmpty || alternate == actor || alternate == other then .unresolvedProbate else prior
    else if alternate == actor then .probateSubstitute else
    if probateOtherGround prior then prior else
    if alternate.isEmpty || alternate == other then .unresolvedProbate else
    match prior with
    | .ordinary => if purchase.assessed > 0 then .ordinary else .unresolvedProbate
    | _ => .unresolvedProbate
  | _ => .unresolvedProbate

def acquisitionCharges (g : CanonGlobal) (statute : String) : List Charge :=
  let records := arrField g.raw "purchases"
  (acquisitionBases g).zipIdx.filterMap fun (purchase, index) =>
    if !p6meTransfer.kinds.contains purchase.kind then none else
    let event := s!"purchase {index + 1}"
    match acquisitionTreatment g purchase (records[index]?.getD Lean.Json.null) with
    | .ordinary => some (charge .transactions p6meTransfer.name purchase.price (fun _ => p6meTransfer.base purchase)
        (fun _ => p6meTransfer.amount purchase) (event := event) (statute := statute))
    | .capital => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 13(1): nepokretnost unosi u privredno društvo kao osnivački ulog ili se povećava osnovni kapital"))
    | .vat => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 6: ne smatra se prometom; VAT-taxed new building or, from 1 April 2026, VAT-taxed building land (Sl. list CG 33/26 čl. 1–2)"))
    | .family => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 1 tač. 1; Zakon o nasljeđivanju čl. 11"))
    | .partner => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o životnom partnerstvu lica istog pola čl. 67 tač. 1–2"))
    | .farmInitial => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 1 tač. 2: poljoprivrednik drugog nasljednog reda i tri godine zajedničkog domaćinstva"))
    | .farmOrdinary => some (charge .transactions p6meTransfer.name purchase.assessed id
        (fun value => p6meTransfer.amount { purchase with price := value, assessed := value })
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 4, 9 i 11: naslijeđeno zemljište van uslova iz čl. 14 st. 1 tač. 2"))
    | .farmChanged => some (charge .transactions p6meTransfer.name purchase.assessed id
        (fun value => p6meTransfer.amount { purchase with price := value, assessed := value })
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 2 i 3, čl. 9 i 11: promjena zanimanja u godini sticanja"))
    | .commonApartment => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 1 tač. 3: jedan stan, drugi nasljedni red i najmanje godinu dana neprekidno u zajedničkom domaćinstvu"))
    | .probateRenounced => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 8 st. 2: nasljeđe od kojeg se nasljednik odrekao u ostavinskom postupku"))
    | .probateAssigned => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 8 st. 2: ustupljeni dio nasljeđa drugom sanasljedniku"))
    | .probateSubstitute => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 1 tač. 5: ustupljena imovina koju bi poklonoprimac naslijedio"))
    | .firstHomeBase remaining => some (charge .transactions p6meTransfer.name (p6meTransfer.base purchase) (fun _ => remaining)
        (fun value => p6meTransfer.amount { purchase with price := value, assessed := value }) (event := event)
        (statute := "Zakon o porezu na promet nepokretnosti čl. 9–12, čl. 12 st. 1 tač. 4 i st. 2: do 20 m2 po članu domaćinstva; Sl. list CG 132/26 od 10.9.2026."))
    | .partitionShare remaining => some (charge .transactions p6meTransfer.name purchase.assessed (fun _ => remaining)
        (fun value => p6meTransfer.amount { purchase with price := value, assessed := value }) (event := event)
        (statute := "Zakon o porezu na promet nepokretnosti čl. 9, 11 i 12 st. 1 tač. 6: do iznosa vrijednosti njihovog suvlasničkog dijela"))
    | .familyPartition => some (charge .transactions p6meTransfer.name (max 0 purchase.assessed) (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 1 tač. 4: dioba zajedničke imovine; Sl. list CG 132/26 čl. 2–3 od 10.9.2026. za raskid životnog partnerstva"))
    | .unresolvedCapital | .unresolvedVat | .unresolvedFamily | .unresolvedPartition | .unresolvedApartment | .unresolvedFarm | .unresolvedFirstHome | .unresolvedProbate | .outsideDomesticScope => none

def acquisitionNotes (g : CanonGlobal) : List String :=
  let records := arrField g.raw "purchases"
  g.purchases.zipIdx.filterMap fun (purchase, index) =>
    match acquisitionTreatment g purchase (records[index]?.getD Lean.Json.null) with
    | .farmInitial =>
      let valueNote := if purchase.assessed < 0 then "; no market valuation supplied" else ""
      some s!"4400 purchase {index + 1}: agricultural acquisition exempt at initial assessment{valueNote}; a later change of occupation within five years is a separate review under čl. 14(2)–(3); no later liability inferred"
    | .unresolvedFarm => some s!"4400 purchase {index + 1}: second-order farmer, agricultural use, uninterrupted common household, acquisition, competing relief or occupation-change evidence unresolved under čl. 14(1)(2), (2)–(3); duty not determined"
    | .probateRenounced | .probateAssigned | .probateSubstitute =>
      if purchase.assessed < 0 then some s!"4400 purchase {index + 1}: probate interest exempt; no market valuation supplied" else none
    | .unresolvedProbate => some s!"4400 purchase {index + 1}: probate disposition, parties, finality, retained interest or alternative succession unresolved under čl. 8(2), 14(1)(5) and 15; duty not determined"
    | .unresolvedFirstHome => some s!"4400 purchase {index + 1}: first-home eligibility, household area, title, date or valuation unresolved under čl. 12(1)(4) and (2); duty not determined"
    | .unresolvedApartment => some s!"4400 purchase {index + 1}: second-order single apartment, uninterrupted common household or relevant dates not established under čl. 14(1)(3); other relief and duty not determined"
    | .unresolvedPartition => some s!"4400 purchase {index + 1}: partition award, prior ownership, consideration, relationship or chargeable date unresolved under čl. 12(1)(6), 14(1)(4) and 15; transfer duty not computed"
    | .unresolvedFamily => some s!"4400 purchase {index + 1}: gratuitous acquisition, relationship, acquisition date or market value unresolved under čl. 9, 14 and 15; transfer duty not computed"
    | .outsideDomesticScope => some s!"4400 purchase {index + 1}: property situs is not established in Montenegro; Montenegrin transfer duty not assessed (čl. 4(2)); foreign duties not computed"
    | .unresolvedCapital =>
      some s!"4400 purchase {index + 1}: capital transaction unclassified under čl. 13(1); transfer duty not computed"
    | .unresolvedVat => some s!"4400 purchase {index + 1}: VAT supply, event date or consideration unclassified under čl. 6; transfer duty not computed"
    | _ => none

inductive AnnualSitus where
  | domestic | indeterminate | notEstablishedInME
  deriving BEq

def annualSitus (record : Lean.Json) : AnnualSitus :=
  let place := ((record.getObjVal? "situs").toOption.bind fun item => item.getStr?.toOption).getD ""
  let location := place.trimAscii.toString.toUpper
  let foreign := boolField record "foreign"
  if location == "ME" then (if foreign then .indeterminate else .domestic)
  else if foreign || (location.length == 2 && location.toList.all Char.isAlpha) then .notEstablishedInME
  else .indeterminate

def hasDomesticAcquisition (g : CanonGlobal) : Bool :=
  let records := arrField g.raw "purchases"
  g.purchases.zipIdx.any fun (item, index) =>
    item.kind.isRealEstate && (match acquisitionBeforeFamily g item (records[index]?.getD Lean.Json.null) with
      | .outsideDomesticScope => false
      | _ => true)

def annualPropertyNotes (g : CanonGlobal) : List String :=
  let records := arrField g.raw "assets"
  let places := g.assets.zipIdx.filterMap fun (item, index) =>
    if item.kind.isRealEstate then some (annualSitus (records[index]?.getD Lean.Json.null)) else none
  let domestic := places.contains .domestic
  let unknown := places.contains .indeterminate
  (if domestic then ["4100 Recurrent property tax: Montenegro immovable reported; liability on the 1 January interest requires a municipal valuation and applicable local rules; amount not computed (čl. 2–5, 7)"] else []) ++
  (if unknown then ["4100 Recurrent property tax: missing or conflicting immovable situs; establish location and the 1 January interest before assessing annual tax (čl. 3, 4, 7)"] else []) ++
  (if places.contains .notEstablishedInME then ["4100 territorial scope: reported location does not establish an immovable in Montenegro; foreign property tax not computed (čl. 3)"] else []) ++
  (if !domestic && !unknown && hasDomesticAcquisition g then ["4100 opening ownership: an immovable acquisition is not a 1 January inventory; annual liability cannot be inferred from the transaction alone (čl. 4, 7)"] else [])

inductive FarmReviewResult where
  | outside | unresolved | amount (base : Int)

def farmReviewRecords (g : CanonGlobal) : Option (Array Lean.Json) :=
  let key := "meFarmReliefReviews"
  let top := (g.raw.getObjVal? key).toOption
  let nested := ((g.raw.getObjVal? "household").toOption.bind fun hh => (hh.getObjVal? key).toOption)
  if top.isSome && nested.isSome && top != nested then none else
  match top.orElse (fun _ => nested) with
  | none | some .null => some #[]
  | some (.arr entries) => some entries
  | _ => none

def farmReviewResult (g : CanonGlobal) (entries : Array Lean.Json) (record : Lean.Json) : FarmReviewResult :=
  let changed := strField record "occupationChangedOn"
  if !validDate changed || dateYear? changed == some 0 then .unresolved else
  if dateYear? changed != some g.year then .outside else
  let original := strField record "originalDate"
  let title := (strField record "titleId").trimAscii.toString
  let place := (strField record "situs").trimAscii.toString.toUpper
  if g.entity != .household || place != "ME" || title.isEmpty ||
     !(strField record "originalRelief" == "article14(1)(2)") ||
     !["gift", "inheritance"].contains (strField record "originalAcquisition") ||
     !validDate original || dateYear? original == some 0 || dateKey original >= dateKey changed then .unresolved else
  let first := dateKey original
  let last := dateKey changed
  if strField record "priorRecovery" == "alreadyAssessed" then .outside else
  if first % 10000 == 229 && last == first + 49999 then .unresolved else
  if last == first + 50000 then .unresolved else
  if last > first + 50000 then .outside else
  let overlaps := (arrField g.raw "purchases").any fun item =>
    let candidate := (strField item "titleId").trimAscii.toString
    candidate == title || (candidate.isEmpty && ["gift", "inheritance"].contains (partitionForm item) &&
      (AssetKind.ofString (strField item "kind")).isRealEstate)
  if strField record "priorRecovery" != "outstanding" || dateYear? original == some g.year || overlaps ||
     (entries.filter (fun entry => (strField entry "titleId").trimAscii.toString == title)).size != 1 then .unresolved else
  match (record.getObjVal? "originalAssessedValue").toOption.bind fun value => value.getInt?.toOption with
  | some amount => if amount > 0 && (first > 20240101 || amount <= 150000) then .amount amount else .unresolved
  | none => .unresolved

def farmReviewCharges (g : CanonGlobal) : List Charge :=
  let entries := (farmReviewRecords g).getD #[]
  entries.toList.zipIdx.filterMap fun (record, index) =>
    match farmReviewResult g entries record with
    | .amount base => some (charge .transactions p6meTransfer.name base id
        (fun value => p6meTransfer.amount { kind := .land, price := value })
        (event := s!"prior farm relief {index + 1}")
        (statute := "Zakon o porezu na promet nepokretnosti čl. 14 st. 2 i 3, čl. 9 i 11: promjena zanimanja prije isteka pet godina"))
    | _ => none

def farmReviewNotes (g : CanonGlobal) : List String :=
  match farmReviewRecords g with
  | none => ["4400 prior farm relief: conflicting or malformed review inventory; occupation-change duty not computed (čl. 14 st. 2–3)"]
  | some entries => entries.toList.zipIdx.filterMap fun (record, index) =>
    match farmReviewResult g entries record with
    | .unresolved => some s!"4400 prior farm relief {index + 1}: grant, situs, review dates, separate identity, original assessed interest or applicable tariff unresolved; duty not computed (čl. 9, 11, 14 st. 2–3, 26a–26b)"
    | _ => none

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Porez na promet nepokretnosti", covers := [.transactions],
     run := fun args g prev =>
       acquisitionCharges g "Zakon o porezu na promet nepokretnosti čl. 9, 10(1), 10(4), 11: assessed market value on an undervalued acquisition; all consideration at public auction or in bankruptcy" ++ farmReviewCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["ME 4400 Porez na promet nepokretnosti: law as published with amendment 28/2023 in force from 1.1.2024; next amendments 33/2026 and 132/2026 (2026): text in force all of 2025 (via lexifina/montenegro-law)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  annualPropertyNotes g
  ++ (if hasDomesticAcquisition g then ["4400 other personal, capital and gratuitous reliefs under čl. 12–14 not fully modelled"] else [])
  ++ acquisitionNotes g
  ++ farmReviewNotes g

#guard p6meTransfer.amount { kind := .home, price := 200000 } == 7000
#guard p6meTransfer.amount { kind := .home, price := 2000000 } == 112000
#guard p6meTransfer.amount { kind := .vehicle, price := 100000 } == 0

end MeGlobal.Property

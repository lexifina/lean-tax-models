import LcGlobal.Sub
import LcGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Saint Lucia 2025: Value Added Tax (5111); excise grade C

Source: Value Added Tax Act, Cap. 15.42, Revised Laws of Saint Lucia (2023), Attorney General's Chambers site
(`lc/law/vat_s10.html` and others, fetched 2026-11-21; ARCHIVE_INDEX.tsv). Grade B (the 2023 revision with notes of
later S.I.s).
* **s. 10 (1)**: "at the rate of 12.5% of the value of taxable goods or services ... except in the case of a supply that
  is zero rated (Amended by S.I. 101/2016)". s. 10 (2): the Minister may by Order specify the rate for hotels and other
  tourism providers.
* **S.I. 188/2020 ss. 1(2), 2, 3(a)** (Gazette 23 November 2020, effective 1 December 2020; 2025 and 2026): "the rate of
  seven per cent tax applies with regard to a supply of a tourism accommodation service", defined as "the supply of a
  service for sleeping accommodation in the tourism sector with or without related facilities for consideration".
  `hotels` is the accommodation input, not separately supplied restaurant meals, tours or recreation under s. 3(b).
* **Schedule 1 (zero rated)** para 2 (1) (h) "a supply of fuel"; (j) listed basic foods (milk, sugar, infant food,
  pasta ...); services (e) "water and sewerage provided by the Saint Lucia Water and Sewerage Company", (f) "electrical
  energy provided by Saint Lucia Electricity Services Limited".
* **Schedule 2 (exempt)** para 2 (a) financial services (incl. "insurance and reinsurance transactions"), (b) medical
  services, (h) education services, (j) educational supplies (printed matter 49.01–49.05), (m)
  accommodation in a dwelling, (q) "local transportation of passengers", (cc) 112 tariff lines of basic food.
  Item 2(b) excludes "elective services that are cosmetic in nature". On both year keys a domestic `health` line
  with `sub: "electiveCosmeticService"` asserts both facts. Other health inputs retain the existing convention;
  provider registration and disputed classifications are not inferred.
  Schedule 2 item 1 excludes debt collection, factoring and securities custody from the respective categories of
  financial services. On both keys, exact domestic `financial` service tags for non-bank providers identify the gross
  separate service fee, not the value of a debt or securities. The special provision for banks is unchanged.
* Food: only listed basic foods are zero rated or exempt; other food is taxable at 12.5 % (food read as relieved: lower
  bound, flagged). Unclassified medicines use the ordinary rate. Schedule 2 item 2(g) exempts "a supply of
  prophylactics and contraceptives"; the domestic basket identifies contraceptives in HS 3006.60 and 4014.10.
  Item 2(bb) exempts "a supply of toilet paper"; the domestic basket identifies HS 4818.10, not all of heading 48.18.
  For (j), the domestic basket identifies unqualified goods lines in headings 49.01, 49.02, 49.03 and 49.05 on
  both keys. Heading 49.04 alone does not distinguish printed music from manuscripts. Printing services are separate.
-/

namespace LcGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon LcGlobal

def vat : Vat :=
  { name := "Value Added Tax", standard := 1250, reduced := 700,
    classOf := fun gd => match gd with
      | .food | .books | .newspapers | .education | .transport | .insurance | .financial | .health | .rent => .exempt
      | .water | .electricity | .petrol | .diesel => .zero
      | .hotels => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "VAT Act Cap. 15.42 (Rev. 2023) s. 10 (1) (12.5 %); Sched. 1 para 2 (1) (h), (j), services (e), (f) (zero); Sched. 2 para 2 (a), (b), (h), (j), (m), (q), (cc) (exempt)"

inductive ConstructionVat where
  | ordinary | relieved | dateRequired | juneUnresolved | switchPlateStartUnresolved
  deriving BEq

def supplyMonthDay (year : Nat) (date : String) : Option (Nat × Nat) := do
  let [yearText, monthText, dayText] := date.splitOn "-" | none
  let supplyYear ← yearText.toNat?
  let month ← monthText.toNat?
  let day ← dayText.toNat?
  let leap := isLeapYear year
  let next := if month == 12 then daysInYear year else daysBeforeMonth leap (month + 1)
  if supplyYear == year && 1 ≤ month && month ≤ 12 && 1 ≤ day &&
      day ≤ next - daysBeforeMonth leap month then some (month, day) else none

def switchPlateCode : String := "3925.90.30"

def constructionCode (raw : String) : Option String := do
  let heading ← hsNormalize raw
  ["2523.29.10", "3925.90.10", "3925.90.20", switchPlateCode, "3925.90.90", "8302.41.00",
    "44.07", "44.08", "44.09", "44.10", "44.11", "44.12",
    "72.10", "72.11", "72.12", "72.13", "72.14", "72.15", "72.16"].find?
    (fun code => hsCovers code heading)

def constructionVat (year : Nat) (line : Spend) (extras : SpendX) (facts : CustomsX) : ConstructionVat :=
  if line.good != .other || extras.imported || facts.customsValue ≥ 0 ||
      !((facts.origin == TaxKernel.Global.OriginIn.absent) || facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.LC)) ||
      (year != 2025 && year != 2026) then .ordinary else
  match constructionCode facts.hsRaw.text with
  | none => .ordinary
  | some code =>
    if year == 2025 && code != switchPlateCode && extras.date.text.isEmpty then .relieved
    else match supplyMonthDay year extras.date.text with
         | none => .dateRequired
         | some (month, day) =>
           if year == 2026 && month == 6 then .juneUnresolved
           else if year == 2025 && code == switchPlateCode && month ≤ 10 &&
               (8 < month || (month == 8 && 2 ≤ day)) then .switchPlateStartUnresolved
           else .relieved

def constructionNotes (g : CanonGlobal) : List String :=
  if ((lineDate? g).bind dateYear?).getD g.year != g.year then [] else
  (consumptionC g).zipIdx.filterMap fun ((line, extras, facts), index) =>
    let code := (constructionCode facts.hsRaw.text).getD facts.hsRaw.text
    let label := s!"VAT: line {index + 1} (HS {code}) not computed: "
    match constructionVat g.year line extras facts with
    | .dateRequired => some (label ++ "date missing or outside the applicable rule year")
    | .juneUnresolved => some (label ++ "June 2026: approved draft and published order differ (S.I. 140/2026 and 150/2026)")
    | .switchPlateStartUnresolved =>
      some (label ++ "August–October 2025: first applicability of the added tariff line is unresolved (S.I. 118/2025, 155/2025 and 150/2026)")
    | _ => none

inductive DomesticVat where
  | ordinary | contraceptive | toiletPaper | electiveCosmetic | computerItem | sanitaryGoods | sanitaryDateRequired
  | printedEducationalGoods | nonbankFinancialService | documentedFuel | standaloneDomesticFreight
  | standaloneNoninstitutionalTuition | educationalPrintingService
  | waterReconnection | electricityReconnection
  | foodAnimalVeterinaryService | nonFoodAnimalVeterinaryService
  | businessPremisesLease
  | recognizedDaycare
  | onSiteResidentialCare
  | photovoltaicPanels | photovoltaicDateRequired | photovoltaicScopeRequired
  | photovoltaicInstallation | photovoltaicInstallationDateRequired
  deriving BEq

def sanitaryGoodsVat (year : Nat) (date : String) : DomesticVat :=
  if year == 2026 then
    if date.isEmpty || (supplyMonthDay year date).isSome then .sanitaryGoods else .sanitaryDateRequired
  else match supplyMonthDay year date with
    | none => .sanitaryDateRequired
    | some (month, day) =>
      if month < 8 || (month == 8 && day == 1) || month > 9 || (month == 9 && day ≥ 9) then .sanitaryGoods
      else .ordinary

def photovoltaicPanelsVat (year : Nat) (date : String) : DomesticVat :=
  match supplyMonthDay year date with
  | none => .photovoltaicDateRequired
  | some (month, day) =>
    if year == 2026 then
      if 8 < month || (month == 8 && 2 ≤ day) then .photovoltaicPanels
      else .photovoltaicScopeRequired
    else if 11 ≤ month then .photovoltaicScopeRequired
    else .ordinary

def photovoltaicInstallationVat (year : Nat) (date : String) : DomesticVat :=
  match supplyMonthDay year date with
  | none => .photovoltaicInstallationDateRequired
  | some (month, day) =>
    let fromAugustSecond := 8 < month || (month == 8 && 2 ≤ day)
    if (year == 2025 && !fromAugustSecond) || (year == 2026 && fromAugustSecond) then
      .photovoltaicInstallation
    else .ordinary

def isScheduledFuel (year : Nat) (date heading : String) : Bool :=
  let suppliedOn := supplyMonthDay year date
  let current := year == 2026 || suppliedOn.any (fun (month, _) => 11 ≤ month)
  let matchesCode := fun code : String => heading == code || (current && heading == code ++ "00")
  if !date.isEmpty && suppliedOn.isNone then false
  else if ["27101910", "27101920", "27101940", "27111100", "27111911", "27111912", "27111913",
      "27111914"].any matchesCode then true
  else if current then ["27101220", "27111990"].any matchesCode
  else suppliedOn.isSome && heading == "27101130"

def domesticBasketClass (year : Nat) (line : Spend) (extras : SpendX) (facts : CustomsX)
    (details : Lean.Json := .null) : DomesticVat :=
  if (year != 2025 && year != 2026) || extras.imported || facts.customsValue ≥ 0 ||
      !((facts.origin == TaxKernel.Global.OriginIn.absent) || facts.origin == TaxKernel.Global.OriginIn.domestic || facts.origin == (TaxKernel.Global.OriginIn.code TaxKernel.Global.Iso3166.LC)) then .ordinary
  else if line.good == .health && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«electiveCosmeticService» && (facts.hsRaw == TaxKernel.Global.HsIn.absent) then .electiveCosmetic
  else if (line.good == .health || line.good == .other) && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«veterinaryService» && (facts.hsRaw == TaxKernel.Global.HsIn.absent) then
    match TaxKernel.K.«veterinaryAnimalClass».str details with
    | "liveFoodBird" | "liveFoodLivestock" | "otherLiveFoodAnimal" => .foodAnimalVeterinaryService
    | "otherLiveNonFoodAnimal" => .nonFoodAnimalVeterinaryService
    | _ => .ordinary
  else if line.good == .financial && (facts.hsRaw == TaxKernel.Global.HsIn.absent) &&
      [LcGlobal.LcSub.«nonbankDebtCollectionService», LcGlobal.LcSub.«nonbankFactoringService», LcGlobal.LcSub.«nonbankSecuritiesCustodyService»].contains (LcGlobal.LcSub.ofText extras.sub) then
    .nonbankFinancialService
  else if line.good == .transport && (facts.hsRaw == TaxKernel.Global.HsIn.absent) && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«standaloneDomesticFreightService» then
    .standaloneDomesticFreight
  else if line.good == .education && (facts.hsRaw == TaxKernel.Global.HsIn.absent) && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«standaloneNoninstitutionalTuition» then
    .standaloneNoninstitutionalTuition
  else if line.good == .rent && (facts.hsRaw == TaxKernel.Global.HsIn.absent) &&
      [LcGlobal.LcSub.«officePremisesLease», LcGlobal.LcSub.«retailPremisesLease»].contains (LcGlobal.LcSub.ofText extras.sub) then
    .businessPremisesLease
  else if line.good == .other && (facts.hsRaw == TaxKernel.Global.HsIn.absent) &&
      [LcGlobal.LcSub.«daycareService», LcGlobal.LcSub.«afterSchoolCare»].contains (LcGlobal.LcSub.ofText extras.sub) && TaxKernel.K.«daycareMinistryRecognized».bool details then
    .recognizedDaycare
  else if line.good == .other && (facts.hsRaw == TaxKernel.Global.HsIn.absent) &&
      [LcGlobal.LcSub.«onSiteNursingHomeCare», LcGlobal.LcSub.«onSiteResidentialFacilityCare»].contains (LcGlobal.LcSub.ofText extras.sub) &&
      ["aged", "indigent", "disabled"].contains (TaxKernel.K.«careRecipientClass».str details) &&
      TaxKernel.K.«careRequired».bool details then
    .onSiteResidentialCare
  else if line.good == .other && (facts.hsRaw == TaxKernel.Global.HsIn.absent) && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«educationalPrinting» &&
      TaxKernel.K.«printingProofRetained».bool details &&
      (hsNormalize (TaxKernel.K.«printingOutputHs».str details)).any
        (fun heading => ["4901", "4902", "4903", "4904", "4905"].any (fun listedHeading => hsCovers listedHeading heading)) then
    .educationalPrintingService
  else if line.good == .other && (facts.hsRaw == TaxKernel.Global.HsIn.absent) && TaxKernel.K.«reconnectionProofRetained».bool details &&
      [LcGlobal.LcSub.«waterReconnectionService», LcGlobal.LcSub.«electricityReconnectionService»].contains (LcGlobal.LcSub.ofText extras.sub) then
    match extras.sub, TaxKernel.K.«reconnectionUtility».str details with
    | "waterReconnectionService", "WASCO" => .waterReconnection
    | "electricityReconnectionService", "LUCELEC" => .electricityReconnection
    | _, _ => .ordinary
  else if line.good == .other && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«documentedPhotovoltaicInstallationService» && (facts.hsRaw == TaxKernel.Global.HsIn.absent) then
    photovoltaicInstallationVat year extras.date.text
  else match facts.hsRaw.code? with
    | some heading =>
      if line.good == .other && hsCovers "4818.10" heading then .toiletPaper
      else if line.good == .other && LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.«documentedFuelSupply» && isScheduledFuel year extras.date.text heading then
        .documentedFuel
      else if line.good == .other && (LcGlobal.LcSub.ofText extras.sub == LcGlobal.LcSub.unstated) &&
          ["49.01", "49.02", "49.03", "49.05"].any (fun code => hsCovers code heading) then .printedEducationalGoods
      else if line.good == .other && hsCovers "9619" heading then sanitaryGoodsVat year extras.date.text
      else if line.good == .other && heading == "8541430000" then photovoltaicPanelsVat year extras.date.text
      else if line.good == .other &&
          ["8471.30.00", "8471.41.00", "8471.49.00", "8471.50.00", "8471.60.00", "8471.70.00",
            "8473.30.00"].any (fun code => hsCovers code heading) then .computerItem
      else if (line.good == .other || line.good == .medicines) &&
          (hsCovers "3006.60" heading || hsCovers "4014.10" heading) then .contraceptive
      else .ordinary
    | none => .ordinary

def sanitaryGoodsNotes (g : CanonGlobal) : List String :=
  if ((lineDate? g).bind dateYear?).getD g.year != g.year then [] else
  (consumptionC g).zipIdx.filterMap fun ((line, extras, facts), index) =>
    if domesticBasketClass g.year line extras facts == .sanitaryDateRequired then
      some s!"VAT: line {index + 1} (HS 96.19) not computed: supply date missing or outside the applicable rule year"
    else none

def photovoltaicNotes (g : CanonGlobal) : List String :=
  if ((lineDate? g).bind dateYear?).getD g.year != g.year then [] else
  (consumptionC g).zipIdx.filterMap fun ((line, extras, facts), index) =>
    let label := s!"VAT: line {index + 1} (HS 8541.43.00.00) not computed: "
    match domesticBasketClass g.year line extras facts with
    | .photovoltaicDateRequired => some (label ++ "supply date missing or outside the applicable rule year")
    | .photovoltaicScopeRequired => some (label ++ "earlier photovoltaic system sole-use condition not modelled (S.I. 155/2025)")
    | .photovoltaicInstallationDateRequired =>
      some s!"VAT: line {index + 1} (photovoltaic installation service) not computed: supply date missing or outside the applicable rule year"
    | _ => none

def domesticBasket (g : CanonGlobal) (original : List Charge) : List Charge :=
  let details := TaxKernel.K.«consumption».arr g.raw
  let lines := (consumptionC g).zipIdx.map fun ((line, extras, facts), index) =>
    (line, constructionVat g.year line extras facts, domesticBasketClass g.year line extras facts
      (details[index]?.getD .null))
  let hasConstruction := lines.any fun (_, treatment, _) => treatment != .ordinary
  let hasContraceptives := lines.any fun (_, _, classification) => classification == .contraceptive
  let hasCosmetic := lines.any fun (_, _, classification) => classification == .electiveCosmetic
  let hasNonbankFinancialService := lines.any fun (_, _, classification) => classification == .nonbankFinancialService
  let hasStandaloneFreight := lines.any fun (_, _, classification) => classification == .standaloneDomesticFreight
  let hasStandaloneTuition := lines.any fun (_, _, classification) => classification == .standaloneNoninstitutionalTuition
  let hasDocumentedFuel := lines.any fun (_, _, classification) => classification == .documentedFuel
  let hasToiletPaper := lines.any fun (_, _, classification) => classification == .toiletPaper
  let hasPrintedEducationalGoods := lines.any fun (_, _, classification) => classification == .printedEducationalGoods
  let hasEducationalPrinting := lines.any fun (_, _, classification) => classification == .educationalPrintingService
  let hasWaterReconnection := lines.any fun (_, _, classification) => classification == .waterReconnection
  let hasElectricityReconnection := lines.any fun (_, _, classification) => classification == .electricityReconnection
  let hasFoodAnimalVeterinary := lines.any fun (_, _, classification) => classification == .foodAnimalVeterinaryService
  let hasNonFoodAnimalVeterinary := lines.any fun (_, _, classification) => classification == .nonFoodAnimalVeterinaryService
  let hasBusinessPremisesLease := lines.any fun (_, _, classification) => classification == .businessPremisesLease
  let hasRecognizedDaycare := lines.any fun (_, _, classification) => classification == .recognizedDaycare
  let hasResidentialCare := lines.any fun (_, _, classification) => classification == .onSiteResidentialCare
  let hasComputerItems := lines.any fun (_, _, classification) => classification == .computerItem
  let hasSanitaryGoods := lines.any fun (_, _, classification) => classification == .sanitaryGoods
  let hasSanitaryDateRequired := lines.any fun (_, _, classification) => classification == .sanitaryDateRequired
  let hasPhotovoltaic := lines.any fun (_, _, classification) => classification == .photovoltaicPanels
  let hasInstallation := lines.any fun (_, _, classification) => classification == .photovoltaicInstallation
  let hasPhotovoltaicUnsupported := lines.any fun (_, _, classification) =>
    classification == .photovoltaicDateRequired || classification == .photovoltaicScopeRequired ||
      classification == .photovoltaicInstallationDateRequired
  if !hasConstruction && !hasContraceptives && !hasCosmetic && !hasToiletPaper && !hasComputerItems &&
      !hasPrintedEducationalGoods && !hasEducationalPrinting && !hasNonbankFinancialService && !hasStandaloneFreight &&
      !hasDocumentedFuel && !hasWaterReconnection && !hasElectricityReconnection &&
      !hasFoodAnimalVeterinary && !hasNonFoodAnimalVeterinary && !hasBusinessPremisesLease && !hasRecognizedDaycare &&
      !hasStandaloneTuition && !hasSanitaryGoods && !hasSanitaryDateRequired && !hasPhotovoltaic && !hasInstallation &&
      !hasPhotovoltaicUnsupported && !hasResidentialCare then original
  else
    let assessed := lines.filter fun (_, treatment, classification) =>
      (treatment == .ordinary || treatment == .relieved) && classification != .sanitaryDateRequired &&
        classification != .photovoltaicDateRequired && classification != .photovoltaicScopeRequired &&
        classification != .photovoltaicInstallationDateRequired
    let base := isum (assessed.map fun (line, _, _) => line.amount)
    let standard := { vat with classOf := fun _ => .standard }
    let due := isum (assessed.map fun (line, treatment, classification) =>
      if treatment != .ordinary then 0
      else match classification with
        | .electiveCosmetic | .nonbankFinancialService | .standaloneDomesticFreight
        | .standaloneNoninstitutionalTuition | .nonFoodAnimalVeterinaryService | .businessPremisesLease => standard.embedded line
        | .contraceptive | .toiletPaper | .printedEducationalGoods | .computerItem | .sanitaryGoods | .sanitaryDateRequired
        | .documentedFuel | .photovoltaicPanels | .photovoltaicDateRequired | .photovoltaicScopeRequired
        | .photovoltaicInstallation | .photovoltaicInstallationDateRequired | .educationalPrintingService
        | .waterReconnection | .electricityReconnection | .foodAnimalVeterinaryService | .recognizedDaycare => 0
        | .onSiteResidentialCare => 0
        | .ordinary => vat.embedded line)
    original.filterMap fun result =>
      if !result.isEvent .basket then some result
      else if assessed.isEmpty then none
      else
        let statute := result.statute
          ++ (if hasConstruction then "; VAT Act s. 16, Sched. 1 item 2(1)(m)/(p)/(r) (S.I. 92/2023, 102/2023, 118/2025, 155/2025, 150/2026)" else "")
          ++ (if hasContraceptives then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(g)" else "")
          ++ (if hasCosmetic then "; VAT Act Cap. 15.42 ss. 10, 17 and Sched. 2 item 2(b) (elective cosmetic service)" else "")
          ++ (if hasNonbankFinancialService then
                "; VAT Act Cap. 15.42 ss. 10, 17, Sched. 2 items 1 and 2(a) (non-bank financial service fee)" else "")
          ++ (if hasStandaloneFreight then
                "; VAT Act Cap. 15.42 ss. 10, 17, Sched. 2 items 1 and 2(q)/(x) (standalone domestic freight)" else "")
          ++ (if hasStandaloneTuition then
                "; VAT Act Cap. 15.42 ss. 10, 17, Sched. 2 items 1 and 2(h) (standalone noninstitutional tuition)" else "")
          ++ (if hasDocumentedFuel then
                "; VAT Act Cap. 15.42 s. 16, Sched. 1 items 1 and 2(1)(h) (S.I. 155/2025 from 1 Nov. 2025)" else "")
          ++ (if hasToiletPaper then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(bb) (toilet paper)" else "")
          ++ (if hasPrintedEducationalGoods then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(j) (printed educational goods)" else "")
          ++ (if hasComputerItems then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(ff) (S.I. 150/2012)" else "")
          ++ (if hasSanitaryGoods then "; VAT Act Cap. 15.42 s. 16, Sched. 1 item 2(1)(m)(F)/(u) (S.I. 92/2023, 130/2025)" else "")
          ++ (if hasPhotovoltaic then "; VAT Act Cap. 15.42 s. 16, Sched. 1 item 2(1)(n) (S.I. 174/2026)" else "")
          ++ (if hasInstallation then "; VAT Act Cap. 15.42 s. 16, Sched. 1 item 2(1)(o) (" ++
                (if g.year == 2025 then "S.I. 92/2023" else "S.I. 174/2026") ++ ")" else "")
          ++ (if hasEducationalPrinting then "; VAT Act Cap. 15.42 s. 16, Sched. 1 items 1 and 2(2)(g) (S.I. 156/2019)" else "")
          ++ (if hasWaterReconnection then "; VAT Act Cap. 15.42 s. 16, Sched. 1 item 2(2)(i) (S.I. 174/2019)" else "")
          ++ (if hasElectricityReconnection then "; VAT Act Cap. 15.42 s. 16, Sched. 1 item 2(2)(j) (S.I. 174/2019)" else "")
          ++ (if hasFoodAnimalVeterinary then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(e) (food-animal veterinary service)" else "")
          ++ (if hasNonFoodAnimalVeterinary then "; VAT Act Cap. 15.42 ss. 10, 17, Sched. 2 item 2(e) (other non-food animal)" else "")
          ++ (if hasBusinessPremisesLease then
                "; VAT Act Cap. 15.42 ss. 10, 17, Sched. 2 items 1 and 2(m) (business premises lease)" else "")
          ++ (if hasRecognizedDaycare then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(i) (recognized daycare)" else "")
          ++ (if hasResidentialCare then "; VAT Act Cap. 15.42 s. 17, Sched. 2 item 2(c) (on-site residential care)" else "")
        some (flatCharge .vat result.tax due (event := result.event) (eventTag := result.eventTag) (level := result.level)
          (bearer := result.bearer) (base := base) (statute := statute))

def vatF : Family :=
  let ordinary := vatFamily "Value Added Tax" vat vatStatute .vat .central
  let accommodation := vatFamily "Value Added Tax" vat
    (vatStatute ++ "; S.I. 188/2020 ss. 2, 3(a) (paid tourism sleeping accommodation: 7 %)") .vat .central
  { ordinary with run := fun args g pit =>
    let original :=
      if g.consumption.any (fun line => line.good == .hotels) ||
          (g.entity == .company && (g.company.sales ++ g.company.inputs).any (fun line => line.good == .hotels))
      then accommodation.run args g pit else ordinary.run args g pit
    domesticBasket g original }

def families : List Family := [vatF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .food) "food: only the basic foods listed in VAT Sched. 1 para 2 (1) (j) and Sched. 2 para 2 (cc) are relieved; other food is taxable at 12.5 % (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "excise tax on alcohol and tobacco not modelled (Excise Tax Act schedules not reached)"
  ++ constructionNotes g
  ++ sanitaryGoodsNotes g
  ++ photovoltaicNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1125 } == 125
#guard vat.embedded { good := .hotels, amount := 1070 } == 70
#guard vat.embedded { good := .electricity, amount := 1125 } == 0
#guard vat.embedded { good := .rent, amount := 1125 } == 0

end LcGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_a-z_of_taxes_2025-09-07.txt: "ied on goods imported into or manufactured in the State, with rates ranging from 0% to 35%. What is the VAT rate in Saint Lucia? The standard rate is 12.5%, with a reduced rate of ten per ce", quoted): standard rate 12.5 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 125,000, and a tax-inclusive price of 1,125,000 holds 125,000
#guard LcGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 125000
#guard LcGlobal.Consumption.vat.embedded { good := .other, amount := 1125000 } == 125000
-- B3 statute tests: end

-- B4 statute tests: begin (expected values: arithmetic on the rate printed in the saved official text; not the model's output)
-- provenance: statute (law/lc_si188-2020_gl_20261212.md, S.I. 188/2020 s. 3 (a), in force 1 December 2020, not amended or revoked by any later S.I. or Act to 12 Dec 2026: "the rate of seven per cent tax applies with regard to a supply of a tourism accommodation service", quoted): hotel accommodation of net 1,000,000 bears 70,000; a price of 1,070,000 including VAT holds 70,000 (the IRD FAQ's 10 % on hotel accommodation is the S.I. 64/2014 rate that s. 4 revoked)
#guard LcGlobal.Consumption.vat.outputTax [{ good := .hotels, net := 1000000 }] == 70000
#guard LcGlobal.Consumption.vat.embedded { good := .hotels, amount := 1070000 } == 70000
-- provenance: statute (law/vat_s10.txt, VAT Act Cap. 15.42 s. 10 (1) as amended by S.I. 101/2016: "at the rate of 12.5% of the value of taxable goods or services", quoted): clothing (not listed in Schedules 1 / 2 or S.I. 188/2020) of net 1,000,000 bears 125,000
#guard LcGlobal.Consumption.vat.outputTax [{ good := .clothing, net := 1000000 }] == 125000
-- B4 statute tests: end

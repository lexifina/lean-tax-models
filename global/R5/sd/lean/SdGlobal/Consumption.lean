import SdGlobal.Sub
import TaxKernel.Global2.Attributes
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

namespace SdGlobal
open TaxKernel TaxKernel.Global

def vat : Vat := { name := "الضريبة على القيمة المضافة", standard := 1700 }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def telecomVat : Vat := { vat with standard := 4000 }

-- provenance: property (well-formedness of the parameter record)
theorem telecomVat_valid : TaxKernel.Global.Vat.wf telecomVat = true := by decide

def telecomService (good : Good) (sub : String) : Bool :=
  good == .communication && sub == "telecomService"

def telecomStatute : String :=
  "VAT Act 2001 art. 14(2) and 20 January 2022 VAT Amendment Act art. 2(a); Finance Ministry 10 August 2025 (40%: بنسبة 40% على الخدمات التي يقدمها قطاع الاتصالات)"

def absentOrFalse (scope : Lean.Json) (key : String) : Bool :=
  match scope.getObjVal? key with | .error _ | .ok (.bool false) => true | _ => false

def knownGoodsList (scope : Lean.Json) (key : String) : Bool :=
  match scope.getObjVal? key with
  | .error _ => true
  | .ok (.arr goods) => goods.all (fun good => match good with | .str _ => true | _ => false)
  | .ok _ => false

def domesticRetailLine (global : CanonGlobal) (spend : Spend) (line : Lean.Json) : Bool :=
  ["", "SD", "DOMESTIC"].contains (TaxKernel.K.«destination».str line).toUpper &&
    !(strList global.raw "importedGoods").contains spend.good.name &&
    (["origin", "destination"].all (fun key =>
      match line.getObjVal? key with | .ok (.str _) | .error _ => true | .ok _ => false)) &&
    (match readOrigin global line spend with | .flag true | .bad _ => false | _ => true)

def bankService (good : Good) (sub : String) : Bool :=
  good == .financial && ["bankCashFinancing", "bankCashWithdrawal", "bankCashDeposit"].contains sub

def investmentFinanceService (good : Good) (sub : String) : Bool :=
  good == .financial &&
    ["investmentCompanyCashFinancing", "investmentCompanyCashWithdrawal", "investmentCompanyCashDeposit",
      "financingFundCashFinancing", "financingFundCashWithdrawal", "financingFundCashDeposit"].contains sub

def cashFinanceService (good : Good) (sub : String) : Bool :=
  bankService good sub || investmentFinanceService good sub

def providerSecuritiesSale (good : Good) (sub : String) : Bool :=
  good == .financial &&
    ["bankShareSale", "bankBondSale", "investmentCompanyShareSale", "investmentCompanyBondSale",
      "financingFundShareSale", "financingFundBondSale"].contains sub

def licensedPremium (good : Good) (sub : String) : Bool :=
  good == .insurance && sub == "licensedInsurancePremium"

def licensedEducation (good : Good) (line : Lean.Json) : Bool :=
  good == .education &&
    ["licensedPrimaryAcademicTuition", "licensedSecondaryAcademicTuition", "licensedUniversityAcademicTuition",
      "licensedGeneralTechnicalSecondaryTuition"].contains (TaxKernel.K.«sub».str line) &&
    absentOrFalse line "educationExemptionExcluded"

def educationExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(iii), VAT Regulations 2017 reg. 32(xvii): التعليم الأكاديمي والفني العام ... بواسطة جهات يصدق لها رسمياً من الجهات المختصة ما عدا الحالات التي يتم استبعادها"

def bankServiceExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(i), VAT Regulations 2017 reg. 32(xv): الخدمات المالية التي تقدمها المصارف في شكل تمويل نقدي أو عمليات السحب والإيداع"

def investmentFinanceExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(i), VAT Regulations 2017 reg. 32(xv): شركات توظيف الأموال وصناديق التمويل في شكل تمويل نقدي أو عمليات السحب والإيداع"

def securitiesExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(i), VAT Regulations 2017 reg. 32(xv): الخدمات المالية التي تقدمها المصارف وشركات توظيف الأموال وصناديق التمويل ... وتشمل أيضاً بيع الأسهم والسندات والأوراق المالية"

def licensedPremiumExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(ii), VAT Regulations 2017 reg. 32(xvi): قيمة أقساط التأمين التي يدفعها المؤمن له من الأشخاص المرخص لهم بمزاولة نشاط التأمين"

def rawLivestockMeat (good : Good) (sub : String) : Bool :=
  good == .food && ["rawBeef", "rawSheepMeat", "rawCamelMeat", "rawGoatMeat"].contains sub

def liveLivestock (good : Good) (sub : String) : Bool :=
  good == .other && ["liveCattle", "liveSheep", "liveCamels", "liveGoats"].contains sub

def livestockOrMeat (good : Good) (sub : String) : Bool :=
  liveLivestock good sub || rawLivestockMeat good sub

def standardLivestockProduct (good : Good) (sub : String) : Bool :=
  good == .other && ["rawLivestockHide", "tannedLivestockHide", "livestockWool", "livestockHair"].contains sub

def livestockYarn (line : Lean.Json) : Bool :=
  TaxKernel.K.«good».str line == "other" &&
    ["manufacturedSheepWoolYarn", "manufacturedCamelHairYarn"].contains (TaxKernel.K.«sub».str line)

def standardFishProduct (good : Good) (sub : String) : Bool :=
  good == .food && ["cannedFish", "manufacturedFish"].contains sub

def exemptFreshFish (good : Good) (sub : String) : Bool :=
  good == .food && sub == "freshFish"

def exemptBread (good : Good) (sub : String) : Bool :=
  good == .food && sub == "bread"

def exemptPoultryEggs (good : Good) (sub : String) : Bool :=
  good == .food && sub == "poultryEggs"

def taxableLivestockProduct (spend : Spend) (facts : SpendX) : Bool :=
  standardLivestockProduct spend.good facts.sub

def taxableFishProduct (spend : Spend) (facts : SpendX) : Bool :=
  standardFishProduct spend.good facts.sub

def standardRatedRetail (spend : Spend) (facts : SpendX) (line : Lean.Json) : Bool :=
  spend.good == .clothing || taxableLivestockProduct spend facts || taxableFishProduct spend facts || livestockYarn line ||
  (spend.good == .other && SdGlobal.SdSub.ofText facts.sub == SdGlobal.SdSub.unstated)

def adultPoultry (good : Good) (sub : String) : Bool :=
  good == .other && sub == "liveAdultPoultry"

def poultryChicks (good : Good) (sub : String) : Bool :=
  good == .other && sub == "livePoultryChicks"

def livePoultry (good : Good) (sub : String) : Bool :=
  adultPoultry good sub || poultryChicks good sub

def livestockExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(ii): الماشية واللحوم ويقصد بالماشية البقر والضأن والإبل والماعز"

def poultryExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(iii): الدواجن ومنتجاتها من البيض والكتاكيت"

def breadExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(viii), VAT Regulations 2017 reg. 32(xi): الخبز"

def localFlourExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(vii), VAT Regulations 2017 reg. 32(x): الدقيق المنتج محلياً"

def localDairyExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(v): الألبان ومنتجاتها من الجبن والسمن والزبد والزبادي وذلك باستثناء الألبان ومنتجاتها المستوردة"

def agriculturalInputExemption (good : Good) (sub : String) : Option String :=
  if good != .other then none else
    match sub with
    | "licensedChemicalFertilizer" =>
      some "VAT Act 2001 art. 37(1)(a)(iii), VAT Regulations 2017 reg. 32(vi), (ix): الأسمدة"
    | "registeredVarietyPlantingSeed" =>
      some "VAT Act 2001 art. 37(1)(a)(iv), VAT Regulations 2017 reg. 32(ix): التقاوى"
    | "registeredInsecticide" | "registeredHerbicide" =>
      some "VAT Act 2001 art. 37(1)(a)(v), VAT Regulations 2017 reg. 32(viii), (ix): المبيدات الحشرية ومبيدات الحشائش"
    | _ => none

def domesticNonExportRetailLine (global : CanonGlobal) (spend : Spend) (line : Lean.Json) : Bool :=
  domesticRetailLine global spend line &&
    [global.raw, line].all (fun scope => absentOrFalse scope "export")

def medicineExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(vi), VAT Regulations 2017 reg. 32(vii), (ix): الأدوية للاستعمالات البشرية والبيطرية"

def classifiedMedicine (good : Good) (sub : String) : Bool :=
  good == .medicines && ["humanMedicine", "veterinaryMedicine"].contains sub

def retailMedicine (good : Good) (line : Lean.Json) : Bool :=
  good == .medicines &&
    (match line.getObjVal? TaxKernel.K.«sub».name with
    | .error _ => true
    | .ok (.str sub) => sub == "" || classifiedMedicine good sub
    | _ => false)

def clinicalExemption : String :=
  "VAT Act 2001 art. 37(1)(b)(iv), VAT Regulations 2017 reg. 32(xviii): العناية الصحية والعلاجية البشرية والبيطرية"

def clinicalService (good : Good) (sub : String) : Bool :=
  good == .health &&
    ["hospitalConsultation", "clinicConsultation", "dispensaryConsultation", "hospitalDiagnosticImaging",
      "clinicDiagnosticImaging", "medicalLaboratoryTest", "hospitalTherapeuticSurgery", "clinicTherapeuticSurgery",
      "veterinaryClinicTreatment", "veterinaryHospitalTreatment", "hospitalMedicalEndoscopy",
      "clinicMedicalEndoscopy"].contains sub

def fishClassification : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(iv): الأسماك باستثناء الأسماك المعلبة أو المصنعة"

def exemptCompanyProduct (good : Good) (sub : String) : Bool :=
  exemptFreshFish good sub || exemptBread good sub || exemptPoultryEggs good sub ||
    livestockOrMeat good sub || livePoultry good sub || classifiedMedicine good sub || clinicalService good sub ||
    cashFinanceService good sub || providerSecuritiesSale good sub || licensedPremium good sub ||
    (agriculturalInputExemption good sub).isSome

def livestockProductClassification : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(ii): ويستثني من ذلك الجلود مدبوغة كانت أو خاماً والصوف والوبر"

def livestockYarnClassification : String :=
  "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(ii): ويستثني من ذلك ... والصوف والوبر ومنتجاتها"

def locallyProduced (global : CanonGlobal) (spend : Spend) (line : Lean.Json) : Bool :=
  ["SD", "DOMESTIC"].contains (TaxKernel.K.«origin».str line).toUpper ||
    (match readOrigin global line spend with | .flag false => true | _ => false)

def wholeRawProduce (sub : String) : Bool :=
  ["wholeRawFruit", "wholeRawVegetables", "wholeRawSorghumGrain", "wholeRawMilletGrain"].contains sub

def naturalProduceExemption : String :=
  "VAT Act 2001 art. 37(1)(a)(i), VAT Regulations 2017 reg. 32(i): المنتجات الزراعية التي تباع بحالتها الطبيعية الناتجة عن نشاط زراعي تم داخل البلاد"

def naturalProduce (global : CanonGlobal) (spend : Spend) (facts : SpendX) (line : Lean.Json) : Bool :=
  spend.good == .food && wholeRawProduce facts.sub &&
    locallyProduced global spend line && !(strList global.raw "importedGoods").contains spend.good.name &&
    (match line.getObjVal? TaxKernel.K.«origin».name with | .ok (.str _) | .error _ => true | .ok _ => false) &&
    (match readOrigin global line spend with | .flag true | .bad _ => false | _ => true)

def retailExemption (g : CanonGlobal) (spend : Spend) (facts : SpendX) (line : Lean.Json) : Option String :=
  if retailMedicine spend.good line then
    some medicineExemption
  else if clinicalService spend.good facts.sub then
    some clinicalExemption
  else if licensedEducation spend.good line && domesticRetailLine g spend line then
    some educationExemption
  else if bankService spend.good facts.sub && domesticRetailLine g spend line then
    some bankServiceExemption
  else if investmentFinanceService spend.good facts.sub && domesticRetailLine g spend line then
    some investmentFinanceExemption
  else if providerSecuritiesSale spend.good facts.sub && domesticRetailLine g spend line then
    some securitiesExemption
  else if licensedPremium spend.good facts.sub && domesticRetailLine g spend line then
    some licensedPremiumExemption
  else if spend.good == .other && domesticNonExportRetailLine g spend line then
    if liveLivestock spend.good facts.sub then some livestockExemption
    else if livePoultry spend.good facts.sub then some poultryExemption
    else agriculturalInputExemption spend.good facts.sub
  else if rawLivestockMeat spend.good facts.sub && domesticNonExportRetailLine g spend line then
    some livestockExemption
  else if spend.good == .food then
    match SdGlobal.SdSub.ofText facts.sub with
    | .«bread» => some breadExemption
    | .«poultryEggs» => some poultryExemption
    | .«freshFish» => some fishClassification
    | .«butter» =>
      if locallyProduced g spend line then
        some "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(v): والزبد ... باستثناء الألبان ومنتجاتها المستوردة"
      else none
    | .«milk» | .«cheese» | .«ghee» | .«yogurt» =>
      if locallyProduced g spend line then
        some "VAT Act 2001 art. 37(1)(a)(ii), VAT Regulations 2017 reg. 32(v): الألبان ومنتجاتها باستثناء الألبان ومنتجاتها المستوردة"
      else none
    | .«flour» =>
      if locallyProduced g spend line then
        some localFlourExemption
      else none
    | _ => if naturalProduce g spend facts line then some naturalProduceExemption else none
  else none

def knownRetailPrice (line : Lean.Json) : Bool :=
  match line.getObjVal? TaxKernel.K.«amount».name with
  | .ok (.num amount) => amount.mantissa >= 0
  | _ => false

def explicitVatGood (good : Good) (line : Lean.Json) : Bool :=
  TaxKernel.K.«good».str line == good.name

def ordinaryValuation (scope : Lean.Json) : Bool :=
  ["relatedParty", "nonArmsLength", "selfSupply"].all (absentOrFalse scope)

def retailBasket (g : CanonGlobal) : Bool :=
  g.entity == .household && !g.consumption.isEmpty &&
    ordinaryValuation g.raw &&
    absentOrFalse g.raw "imported" &&
    ["importedGoods", "localGoods"].all (knownGoodsList g.raw) &&
    (originLines g).all (fun ((spend, facts), line, _) =>
      explicitVatGood spend.good line && knownRetailPrice line && ordinaryValuation line &&
        !facts.imported && absentOrFalse line "imported" &&
        ["", "SD", "DOMESTIC"].contains (TaxKernel.K.«origin».str line).toUpper &&
        domesticNonExportRetailLine g spend line &&
        (standardRatedRetail spend facts line || (g.year == 2025 && telecomService spend.good facts.sub) ||
          (retailExemption g spend facts line).isSome))

def basketStatute (g : CanonGlobal) : String :=
  let standard := "VAT Act 2001 arts. 12–15, 22, 37; art. 14(1) and 19 June 2012 Council order (17%: بتعديل فئة الضريبة إلى ١٧٪), as published by the Taxation Chamber in its 2025 laws index"
  let exemptions := ((originLines g).filterMap (fun ((spend, facts), line, _) => retailExemption g spend facts line)).eraseDups
  "; ".intercalate ((if (originLines g).any (fun ((spend, facts), line, _) => standardRatedRetail spend facts line) then [standard] else []) ++
    (if (consumptionX g).any (fun (spend, facts) => taxableLivestockProduct spend facts) then [livestockProductClassification] else []) ++
    (if (originLines g).any (fun (_, line, _) => livestockYarn line) then [livestockYarnClassification] else []) ++
    (if (consumptionX g).any (fun (spend, facts) => taxableFishProduct spend facts) then [fishClassification] else []) ++
    (if g.year == 2025 && g.consumption.any (fun spend => spend.good == .communication) then [telecomStatute] else []) ++ exemptions).eraseDups

def ordinaryDomesticSupply (line : Lean.Json) : Bool :=
  (match line.getObjVal? TaxKernel.K.«net».name with | .ok (.num amount) => amount.mantissa >= 0 | _ => false) &&
  ordinaryValuation line &&
    ["origin", "destination"].all (fun key =>
      match line.getObjVal? key with
      | .error _ => true
      | .ok (.str territory) => ["", "SD", "DOMESTIC"].contains territory.toUpper
      | .ok _ => false) &&
    ["imported", "export"].all (absentOrFalse line)

def companySaleLines (global : CanonGlobal) : Array Lean.Json :=
  TaxKernel.K.«sales».arr (global.raw.getObjValD TaxKernel.K.«company».name)

def companyHasProduct (global : CanonGlobal) (qualifies : Good → String → Bool) : Bool :=
  (companySaleLines global).any (fun line => qualifies (parseSupply line).good (TaxKernel.K.«sub».str line))

def companyHasLicensedEducation (global : CanonGlobal) : Bool :=
  (companySaleLines global).any (fun line => licensedEducation (parseSupply line).good line)

def explicitDomesticFood (good : Good) (line : Lean.Json) : Bool :=
  good == .food &&
    ["SD", "DOMESTIC"].contains (TaxKernel.K.«origin».str line).toUpper

def localFlourSale (good : Good) (line : Lean.Json) : Bool :=
  explicitDomesticFood good line && TaxKernel.K.«sub».str line == "flour"

def localDairySale (good : Good) (line : Lean.Json) : Bool :=
  explicitDomesticFood good line && ["milk", "cheese", "ghee", "butter", "yogurt"].contains (TaxKernel.K.«sub».str line)

def localProduceSale (good : Good) (line : Lean.Json) : Bool :=
  explicitDomesticFood good line && wholeRawProduce (TaxKernel.K.«sub».str line)

def companyHasLocalFlour (global : CanonGlobal) : Bool :=
  (companySaleLines global).any (fun line => localFlourSale (parseSupply line).good line)

def companyHasLocalDairy (global : CanonGlobal) : Bool :=
  (companySaleLines global).any (fun line => localDairySale (parseSupply line).good line)

def companyHasLocalProduce (global : CanonGlobal) : Bool :=
  (companySaleLines global).any (fun line => localProduceSale (parseSupply line).good line)

def registeredDomesticSales (global : CanonGlobal) : Bool :=
  let company := global.raw.getObjValD TaxKernel.K.«company».name
  let sales := global.company.sales
  global.entity == .company &&
    (match TaxKernel.K.«consumptionTaxRegistered».readFlag company with | .flag true => true | _ => false) &&
    !sales.isEmpty && sales.all (fun sale => !sale.exported) &&
    (companySaleLines global).all (fun line =>
      let good := (parseSupply line).good
      let sub := TaxKernel.K.«sub».str line
      explicitVatGood good line && ordinaryDomesticSupply line &&
        (good == .clothing || standardLivestockProduct good sub || standardFishProduct good sub || livestockYarn line ||
          (global.year == 2025 && telecomService good sub) ||
          exemptCompanyProduct good sub || licensedEducation good line ||
          localFlourSale good line || localDairySale good line || localProduceSale good line)) &&
    (match company.getObjVal? TaxKernel.K.«inputs».name with | .ok (.arr inputs) => inputs.isEmpty | _ => false) &&
    [global.raw, company].all (fun scope =>
      ordinaryValuation scope && knownGoodsList scope "importedGoods" &&
      sales.all (fun sale => !(strList scope "importedGoods").contains sale.good.name) &&
      ["imported", "export"].all (absentOrFalse scope))

def taxableCompanySales (global : CanonGlobal) : List Supply :=
  (companySaleLines global).toList.filterMap (fun line =>
    let sale := parseSupply line
    if exemptCompanyProduct sale.good (TaxKernel.K.«sub».str line) ||
        licensedEducation sale.good line || localFlourSale sale.good line || localDairySale sale.good line ||
        localProduceSale sale.good line
    then none else some sale)

def consumption : Family :=
  { name := "5111 الضريبة على القيمة المضافة", covers := [.vat],
    run := fun _ g _ =>
      if retailBasket g then
        let total := isum (g.consumption.map (·.amount))
        let standard := (originLines g).filterMap (fun ((spend, facts), line, _) =>
          if standardRatedRetail spend facts line then some spend else none)
        let telecom := g.consumption.filter (fun spend => spend.good == .communication)
        [charge .vat vat.name total id (fun _ => vat.basket standard + telecomVat.basket telecom) (eventTag := some .basket) (bearer := .consumer)
          (statute := basketStatute g)]
      else if registeredDomesticSales g then
        let sales := taxableCompanySales g
        let (telecomSales, ordinarySales) := sales.partition (fun sale => sale.good == .communication)
        let fresh := companyHasProduct g exemptFreshFish
        let bread := companyHasProduct g exemptBread
        let poultry := companyHasProduct g exemptPoultryEggs || companyHasProduct g livePoultry
        let livestock := companyHasProduct g livestockOrMeat
        let flour := companyHasLocalFlour g
        let dairy := companyHasLocalDairy g
        let produce := companyHasLocalProduce g
        let medicines := companyHasProduct g classifiedMedicine
        let clinical := companyHasProduct g clinicalService
        let education := companyHasLicensedEducation g
        let bank := companyHasProduct g bankService
        let finance := companyHasProduct g investmentFinanceService
        let securities := companyHasProduct g providerSecuritiesSale
        let premium := companyHasProduct g licensedPremium
        let agriculture := ((companySaleLines g).toList.filterMap (fun line =>
          agriculturalInputExemption (parseSupply line).good (TaxKernel.K.«sub».str line))).eraseDups
        let standard := "VAT Act 2001 arts. 12–14, 16(2), 22(1) and 34; 19 June 2012 Council order (17%: بتعديل فئة الضريبة إلى ١٧٪), as published in the Taxation Chamber's 2025 laws index"
        let statute := "; ".intercalate ((if ordinarySales.isEmpty then [] else [standard]) ++
          (if telecomSales.isEmpty then [] else [telecomStatute]) ++
          (if companyHasProduct g standardLivestockProduct then [livestockProductClassification] else []) ++
          (if (companySaleLines g).any livestockYarn then [livestockYarnClassification] else []) ++
          (if fresh || companyHasProduct g standardFishProduct then [fishClassification] else []) ++
          (if bread then [breadExemption] else []) ++ (if poultry then [poultryExemption] else []) ++
          (if livestock then [livestockExemption] else []) ++
          (if flour then [localFlourExemption] else []) ++ (if dairy then [localDairyExemption] else []) ++
          (if produce then [naturalProduceExemption] else []) ++
          (if medicines then [medicineExemption] else []) ++ (if clinical then [clinicalExemption] else []) ++
          (if education then [educationExemption] else []) ++
          (if bank then [bankServiceExemption] else []) ++ (if finance then [investmentFinanceExemption] else []) ++
          (if securities then [securitiesExemption] else []) ++
          (if premium then [licensedPremiumExemption] else []) ++ agriculture)
        let label := if bread || poultry || livestock || flour || dairy || produce || medicines || clinical || education ||
            bank || finance || securities || premium || !agriculture.isEmpty then
            "VAT on registered domestic sales (output only; classified lines exempt)"
          else if fresh then "VAT on registered domestic sales (output only; fresh fish exempt)"
          else if !telecomSales.isEmpty then "VAT on registered domestic sales including telecom services (output only)"
          else if sales.all (fun sale => sale.good == .clothing) then
          "VAT on registered domestic clothing sales (output only)"
          else "VAT on registered domestic standard-rated sales (output only)"
        [charge .vat label (isum (sales.map (·.net))) id
          (fun _ => vat.outputTax ordinarySales + telecomVat.outputTax telecomSales)
          (eventTag := some .supplies) (bearer := .consumer) (statute := statute)]
      else [] }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  if registeredDomesticSales g then ["5111 VAT: only output tax is modelled; net settlement, credits and adjustments are not modelled"]
  else if g.entity == .company then ["5111 VAT grade C: business VAT is not modelled"]
  else if g.consumption.isEmpty || retailBasket g then []
  else if (originLines g).any (fun (_, line, _) => !knownRetailPrice line) then
    ["5111 VAT: a household retail line lacks a nonnegative numeric tax-inclusive purchase price; returns and price adjustments are not modelled"]
  else if !ordinaryValuation g.raw || (originLines g).any (fun (_, line, _) => !ordinaryValuation line) then
    ["5111 VAT: the ordinary retail price rule does not cover related-party, non-arm's-length, self-supply or malformed valuation facts; alternative valuation is not modelled"]
  else if g.year == 2025 then
    ["5111 VAT grade C: only ordinary domestic retail clothing and specified livestock hides, wool and hair, classified telecom services, classified human or veterinary medicines and clinical services, selected financial cash services and licensed insurance premiums, bread, poultry eggs, live adult poultry and chicks, fresh, canned and manufactured fish, selected live livestock and raw livestock meat, whole raw local fruit and vegetables, confirmed local flour, selected local dairy and specified agricultural inputs are priced; other classifications, imports and exports are not modelled"]
  else ["5111 VAT grade C: only ordinary domestic retail clothing and specified livestock hides, wool and hair, classified human or veterinary medicines and clinical services, selected financial cash services and licensed insurance premiums, bread, poultry eggs, live adult poultry and chicks, fresh, canned and manufactured fish, selected live livestock and raw livestock meat, whole raw local fruit and vegetables, confirmed local flour, selected local dairy and specified agricultural inputs are priced; other classifications, imports and exports are not modelled"]

-- provenance: statute (VAT Act 2001 art. 14(1) as amended: standard rate 17 % = 1700 bp; telecom services 40 % = 4000 bp, Finance Ministry 10 August 2025 «بنسبة 40% على الخدمات التي يقدمها قطاع الاتصالات»)
#guard vat.standard == 1700
#guard telecomVat.standard == 4000

end SdGlobal

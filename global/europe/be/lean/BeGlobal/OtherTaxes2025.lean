import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/- Read official dated Flemish Tax Code2025July1:
https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-07-01&geannoteerd=false&print=false
2.9.3.0.1: contractprice+charges, minimum marketvalue.
2.9.4.1.1:12%;2.9.4.2.11:qualifiedsolehome2%;2.9.5.0.5:
1867EURcredit up to220k,240k for confirmed statutory locationclass.
2.8.3.0.1/.3 and2.8.4.1.1:registered cash3/7%, immovable
150k/250k/450k progressive3/9/18/27 or10/20/30/40%.
2.1.3.0.1,2.1.4.0.1/.2:ordinaryproperty3.97% statutorycadastral
base plus all supplied applicable provincial/municipal/agglomeration
centimes. Only complete2025July1 one-event/full-interest facts.
Eligibility, cadastral indexing, statutory valuation and localdecisions
are supplied, not inferred. Otherdates/regions/specialcases fall back.
WholeEURpaymentrounding unread; displayfloor retained. Existing peer
estate, listed-security gifts and all income-only output are retained.
-/
namespace BeGlobal.OtherTaxes2025
open Lean TaxKernel TaxKernel.Global

def common (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && TaxKernel.K.«date».str g.raw == "2025-07-01" &&
    TaxKernel.K.«region».str g.raw == "Flanders" && g.disposals.isEmpty &&
    TaxKernel.K.«beOtherTaxCompleteFacts».bool g.raw && TaxKernel.K.«beOtherTaxRules2025Confirmed».bool g.raw

def locationSpecified (g : CanonGlobal) : Bool :=
  match g.raw.getObjValD TaxKernel.K.«bePurchaseHigherThresholdLocationConfirmed».name with | .bool _ => true | _ => false

def purchaseEnabled (g : CanonGlobal) : Bool :=
  let cl := TaxKernel.K.«bePurchaseClassConfirmed».str g.raw
  common g && g.purchases.length == 1 && g.assets.isEmpty && g.transfers.isEmpty &&
    TaxKernel.K.«bePurchaseFullInterestAndFlemishLocationConfirmed».bool g.raw &&
    TaxKernel.K.«bePurchaseOutsideVATConfirmed».bool g.raw &&
    TaxKernel.K.«bePurchasePureSaleFresh2025AgreementAndDeedConfirmed».bool g.raw &&
    TaxKernel.K.«bePurchaseNoSuspensiveConditionsConfirmed».bool g.raw &&
    TaxKernel.K.«bePurchaseNoOtherRatesPortabilityOrReliefsConfirmed».bool g.raw &&
    0 <= TaxKernel.K.«bePurchaseStatutoryMarketValueConfirmed».int g.raw (-1) &&
    0 <= TaxKernel.K.«bePurchasePriceAndChargesConfirmed».int g.raw (-1) &&
    g.purchases.all (fun p => p.price == TaxKernel.K.«bePurchasePriceAndChargesConfirmed».int g.raw &&
      ((cl == "ordinary" && [AssetKind.home, .realEstate, .land].contains p.kind) ||
        (cl == "sole_home" && p.kind == .home && locationSpecified g &&
          TaxKernel.K.«bePurchaseNoOtherWholeHomeOrBuildingLandConfirmed».bool g.raw &&
          TaxKernel.K.«bePurchaseThreeYearResidenceUndertakingConfirmed».bool g.raw &&
          TaxKernel.K.«bePurchaseArticle312301StatementConfirmed».bool g.raw &&
          TaxKernel.K.«bePurchaseAllNaturalBuyersJointWholeOwnershipConfirmed».bool g.raw)))

def purchaseValue (g : CanonGlobal) : Int :=
  max (TaxKernel.K.«bePurchasePriceAndChargesConfirmed».int g.raw) (TaxKernel.K.«bePurchaseStatutoryMarketValueConfirmed».int g.raw)

def purchaseCharge (g : CanonGlobal) : Charge :=
  let reduced := TaxKernel.K.«bePurchaseClassConfirmed».str g.raw == "sole_home"
  let base := purchaseValue g
  let c := charge .transactions "Verkooprecht (Vlaanderen)" base id
    (fun v => v * (if reduced then 200 else 1200) / BP) (event := "purchase 1") (level := .state)
    (statute := "VCF2.9.3.0.1/2.9.4.1.1/2.9.4.2.11/2.9.5.0.5;2025July1confirmed12percent/qualified2percent/1867credit; https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-07-01")
  let limit := if TaxKernel.K.«bePurchaseHigherThresholdLocationConfirmed».bool g.raw then 240000 else 220000
  let credit := if reduced && base <= limit then min c.gross 1867 else 0
  { c with credit := credit, due := pos (c.gross - credit) }

def giftEnabled (g : CanonGlobal) : Bool :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  common g && g.transfers.length == 1 && g.assets.isEmpty && g.purchases.isEmpty &&
    TaxKernel.K.«beGiftRegisteredDeedAndFlemishFiveYearLocationConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftFullOwnershipMarketValueConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftOneDonorOneRecipientOnlyConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftNoPriorThreeYearAcquisitionsConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftNoConditionsLegaciesOrThirdPartyChargesConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftNoDisabilityChildrenBusinessMonumentNatureOrOtherReliefsConfirmed».bool g.raw &&
    TaxKernel.K.«beGiftLegalRelationshipClassConfirmed».bool g.raw &&
    g.transfers.zipIdx.all (fun (t,i) => t.kind == .gift && t.prior.isEmpty &&
      0 <= t.statutoryValue && t.businessValue == 0 &&
      [Relation.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew, .unrelated].contains t.relation &&
      TaxKernel.K.«registered».bool (js.getD i Json.null) &&
      (TaxKernel.K.«assetKind».str (js.getD i Json.null) == "cash" ||
        [some AssetKind.home, some .realEstate, some .land].contains ((TransferX.ofJson (js.getD i Json.null)).assetKind)))

def giftSchedule (g : CanonGlobal) (t : Transfer) : Schedule :=
  let lineal := [Relation.spouse, .child, .grandchild, .parent].contains t.relation
  let j := (TaxKernel.K.«transfers».arr g.raw).getD 0 Json.null
  if TaxKernel.K.«assetKind».str j == "cash" then Schedule.flat (if lineal then 300 else 700)
  else if lineal then Schedule.ofList [(0,300),(150000,900),(250000,1800),(450000,2700)]
  else Schedule.ofList [(0,1000),(150000,2000),(250000,3000),(450000,4000)]

def giftCharges (g : CanonGlobal) : List Charge :=
  g.transfers.map fun t => charge .estate "Schenkbelasting (Vlaanderen)" t.statutoryValue id
    (fun v => divR .down ((giftSchedule g t).ticks v) BP) (event := "gift 1") (level := .state)
    (statute := "VCF2.8.1.0.1/2.8.3.0.1/2.8.3.0.3/2.8.4.1.1;2025July1registeredcash3/7percent/immovableprogressive; https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-07-01")

def propertyEnabled (g : CanonGlobal) : Bool :=
  common g && g.assets.length == 1 && g.transfers.isEmpty && g.purchases.isEmpty &&
    TaxKernel.K.«bePropertyStatutoryTaxableCadastralIncomeConfirmed».bool g.raw &&
    TaxKernel.K.«bePropertyJanuary1OwnerFullYearFullInterestConfirmed».bool g.raw &&
    TaxKernel.K.«bePropertyOrdinaryNoExemptionsOrReductionsConfirmed».bool g.raw &&
    TaxKernel.K.«bePropertyAllLocalSurchargesLegallyApplicableConfirmed».bool g.raw &&
    0 <= TaxKernel.K.«bePropertyProvincialCentimesConfirmed».int g.raw (-1) &&
    0 <= TaxKernel.K.«bePropertyMunicipalCentimesConfirmed».int g.raw (-1) &&
    0 <= TaxKernel.K.«bePropertyAgglomerationCentimesConfirmed».int g.raw (-1) &&
    g.assets.all (fun a => a.kind.isRealEstate && 0 <= a.assessed)

def propertyValue (g : CanonGlobal) : Int :=
  match g.assets.head? with | none => 0 | some a => a.assessed

def propertyAmount (g : CanonGlobal) : Int :=
  let centimes := TaxKernel.K.«bePropertyProvincialCentimesConfirmed».int g.raw +
    TaxKernel.K.«bePropertyMunicipalCentimesConfirmed».int g.raw + TaxKernel.K.«bePropertyAgglomerationCentimesConfirmed».int g.raw
  propertyValue g * 397 * (100 + centimes) / (BP * 100)

def propertyFamily : Family :=
  { name := "4100 Onroerende voorheffing (Vlaanderen2025)", covers := [.propertyRecurrent], run := fun _ g _ =>
      [charge .propertyRecurrent "Onroerende voorheffing (Vlaanderen)" (propertyValue g) id
        (fun _ => propertyAmount g) (event := "asset 1") (level := .local)
        (statute := "VCF2.1.3.0.1/2.1.4.0.1/2.1.4.0.2;2025July1ordinary3.97percent+suppliedlocalcentimes/statutorycadastralbase; https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-07-01")] }

def family (f : Family) : Family :=
  { f with run := fun args g prev =>
      if f.covers.contains .transactions && purchaseEnabled g then [purchaseCharge g]
      else if f.covers.contains .estate && giftEnabled g then f.run args g prev ++ giftCharges g
      else f.run args g prev }

def note (g : CanonGlobal) (s : String) : String :=
  if purchaseEnabled g && s.startsWith "4400 Brussels taken as the reference region" then
    "4400 Flemish ordinary or qualified sole-home sale; statutory value, residence undertaking and location class supplied; other rates and reliefs not evaluated"
  else if giftEnabled g && s.startsWith "4300 inheritance/gift: region, registration" then
    "4300 Flemish registered cash or immovable gift; statutory value and full qualifications supplied; other gifts and reliefs not evaluated"
  else if propertyEnabled g && s.startsWith "4100 Recurrent property tax: not modelled" then
    "4100 Flemish ordinary property; taxable cadastral income and all applicable local centimes supplied; other rates and reliefs not evaluated"
  else s

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && (lawDate.isNone || lawDate == some "2025-07-01") &&
      (purchaseEnabled g || giftEnabled g || propertyEnabled g) then
      let m : GlobalModel := { dm.base with
        families := dm.base.families.map family ++ (if propertyEnabled g then [propertyFamily] else []),
        unsupported := fun args g => (dm.base.unsupported args g).map (note g) }
      { dm with base := m }
    else dm
end BeGlobal.OtherTaxes2025

import TaxKernel.Global2

/- Read held official LandTaxAct2025Jan24 articles9/14/15/16/17/41,
HouseTaxAct2024Jan3 articles3/5/15. URLs:
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340096
https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340102
Land rate:10 per mille first local start value, then15/25/35/45
per mille each five start-values of the excess,55 on the remainder.
Confirmed self-use one-site land within300urban/700nonurban sqm,
effectiveArticle41application,2per mille. Supplied aggregate declared
value/local start, all owner's city land, no excluded land/reliefs.
Confirmed single nationwide self-use house below supplied applicable
local current-value threshold:1 percent. Other house/deed defaults and
all2025income output are retained. Only2025July1 full-year/full-interest
one-object facts; valuation, qualification, local legal decisions and
later chains are not inferred. WholeTWD final floor remains unread.
-/
namespace TwGlobal.Property2025
open Lean TaxKernel TaxKernel.Global

def common (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && strField g.raw "date" == "2025-07-01" &&
    g.assets.length == 1 && g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    boolField g.raw "twOtherTaxCompleteFacts" && boolField g.raw "twOtherTaxRules2025Confirmed" &&
    boolField g.raw "twPropertyFullYearAndInterestConfirmed" && boolField g.raw "twPropertyNoOtherReliefsConfirmed"

def urbanSpecified (g : CanonGlobal) : Bool :=
  match g.raw.getObjValD "twLandUrbanConfirmed" with | .bool _ => true | _ => false

def landEnabled (g : CanonGlobal) : Bool :=
  let cl := strField g.raw "twLandClassConfirmed"
  common g && boolField g.raw "twLandOnlyDeclaredTaxableValueConfirmed" &&
    boolField g.raw "twLandAllOwnerLandInOneCityConfirmed" && boolField g.raw "twLandNoExcludedFarmIndustrialExemptLandConfirmed" &&
    0 < intField g.raw "twLandProgressiveStartValueConfirmed" &&
    g.assets.all (fun a => a.kind == .land && 0 <= a.assessed &&
      a.assessed == intField g.raw "twLandDeclaredAggregateValueConfirmed" &&
      (cl == "general" || (cl == "self_use" && urbanSpecified g &&
        boolField g.raw "twLandArticle9ResidenceNoRentalBusinessConfirmed" &&
        boolField g.raw "twLandArticle17OneSiteOwnerSpouseMinorsConfirmed" &&
        boolField g.raw "twLandArticle41ApplicationEffectiveConfirmed" &&
        0 < (assetAreaM2 g 0) && (assetAreaM2 g 0) <= if boolField g.raw "twLandUrbanConfirmed" then 300 else 700)))

def landValue (g : CanonGlobal) : Int := pos (intField g.raw "twLandDeclaredAggregateValueConfirmed")

def landAmount (g : CanonGlobal) : Int :=
  let v := landValue g
  if strField g.raw "twLandClassConfirmed" == "self_use" then v * 2 / 1000 else
  let s := intField g.raw "twLandProgressiveStartValueConfirmed"
  let x := pos (v - s)
  (min v s * 10 + min x (5 * s) * 15 + min (pos (x - 5 * s)) (5 * s) * 25 +
    min (pos (x - 10 * s)) (5 * s) * 35 + min (pos (x - 15 * s)) (5 * s) * 45 +
    pos (x - 20 * s) * 55) / 1000

def houseEnabled (g : CanonGlobal) : Bool :=
  common g && boolField g.raw "twHouseCurrentBuildingValueConfirmed" &&
    boolField g.raw "twHouseArticle5SelfUseConditionsConfirmed" &&
    boolField g.raw "twHouseSingleNationwideOwnerSpouseMinorChildrenConfirmed" &&
    boolField g.raw "twHouseLocalThresholdLegallyApplicableConfirmed" &&
    g.assets.all (fun a => a.kind == .home && 0 <= a.assessed &&
      a.assessed <= intField g.raw "twHouseLocalOnePercentThresholdConfirmed" (-1))

def houseAmount (g : CanonGlobal) : Int :=
  match g.assets.head? with | none => 0 | some a => pos a.assessed / 100

def landCharge (g : CanonGlobal) : Charge :=
  charge .propertyRecurrent "地價稅" (landValue g) id (fun _ => landAmount g)
    (event := "asset 1") (level := .local)
    (statute := "土地稅法articles9/14/15/16/17/41;2025July1confirmedcityaggregate/start/self-use/effectiveapplication; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340096")

def family (f : Family) : Family :=
  { f with run := fun args g prev =>
      let cs := f.run args g prev
      if landEnabled g then cs ++ [landCharge g] else
      cs.map fun c => if c.oecd == .propertyRecurrent && houseEnabled g then
        { c with
          gross := houseAmount g, credit := 0, due := houseAmount g,
          statute := "房屋稅條例article5(1)1(1);confirmed2025July1singlenationwideself-use/currentvalue/local1percentthreshold; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340102" }
      else c }

def note (g : CanonGlobal) (s : String) : String :=
  if landEnabled g && s.startsWith "地價稅 on land" then
    "地價稅: city aggregate declared value, local start and classification supplied; other land and reliefs not evaluated"
  else if houseEnabled g && s.startsWith "房屋稅: the first home is taken" then
    "房屋稅: single nationwide self-use house and applicable local value threshold supplied; land tax requires separate land facts"
  else s

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && (landEnabled g || houseEnabled g) then
      let m : GlobalModel := { dm.base with
        families := dm.base.families.map (fun f => if f.name == "4100 房屋稅" then family f else f),
        unsupported := fun args g => (dm.base.unsupported args g).map (note g) }
      { dm with base := m }
    else dm
end TwGlobal.Property2025

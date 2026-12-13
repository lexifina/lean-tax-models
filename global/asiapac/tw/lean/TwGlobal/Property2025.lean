import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TwGlobal.FamilyIds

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
Owner extension: HOUSE_2026_REVIEW.md; held official G0340102.html,
SHA256 babe31f596dc5b1aa7e8dec0bdca77128e39840e969ee7f05e6b433ea53a0d44,
amended2024-01-03, consolidation2026-11-13; art25 effective2024-07-01.
Art5(1)1(1):「本人、配偶及未成年子女於全國僅持有一戶房屋，供自住且
房屋現值在一定金額以下者，為其房屋現值百分之一」. The1% rate is
unchanged in2025/2026, not annually indexed. Local legally applicable
threshold and substantive self-use/full-year facts remain supplied.
Only this house relief extends to2026; land scope stays2025. Above the
threshold the ordinary house charge continues. No2026 fact is inferred
from the legacy twOtherTaxRules2025Confirmed key.
-/
namespace TwGlobal.Property2025
open Lean TaxKernel TaxKernel.Global

def common (g : CanonGlobal) : Bool :=
  g.year == 2025 && g.entity == .household && TaxKernel.K.«date».str g.raw == "2025-07-01" &&
    g.assets.length == 1 && g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    TaxKernel.K.«twOtherTaxCompleteFacts».bool g.raw && TaxKernel.K.«twOtherTaxRules2025Confirmed».bool g.raw &&
    TaxKernel.K.«twPropertyFullYearAndInterestConfirmed».bool g.raw && TaxKernel.K.«twPropertyNoOtherReliefsConfirmed».bool g.raw

def urbanSpecified (g : CanonGlobal) : Bool :=
  match g.raw.getObjValD TaxKernel.K.«twLandUrbanConfirmed».name with | .bool _ => true | _ => false

def landEnabled (g : CanonGlobal) : Bool :=
  let cl := TaxKernel.K.«twLandClassConfirmed».str g.raw
  common g && TaxKernel.K.«twLandOnlyDeclaredTaxableValueConfirmed».bool g.raw &&
    TaxKernel.K.«twLandAllOwnerLandInOneCityConfirmed».bool g.raw && TaxKernel.K.«twLandNoExcludedFarmIndustrialExemptLandConfirmed».bool g.raw &&
    0 < TaxKernel.K.«twLandProgressiveStartValueConfirmed».int g.raw &&
    g.assets.all (fun a => a.kind == .land && 0 <= a.assessed &&
      a.assessed == TaxKernel.K.«twLandDeclaredAggregateValueConfirmed».int g.raw &&
      (cl == "general" || (cl == "self_use" && urbanSpecified g &&
        TaxKernel.K.«twLandArticle9ResidenceNoRentalBusinessConfirmed».bool g.raw &&
        TaxKernel.K.«twLandArticle17OneSiteOwnerSpouseMinorsConfirmed».bool g.raw &&
        TaxKernel.K.«twLandArticle41ApplicationEffectiveConfirmed».bool g.raw &&
        0 < (assetAreaM2 g 0) && (assetAreaM2 g 0) <= if TaxKernel.K.«twLandUrbanConfirmed».bool g.raw then 300 else 700)))

def landValue (g : CanonGlobal) : Int := pos (TaxKernel.K.«twLandDeclaredAggregateValueConfirmed».int g.raw)

def landAmount (g : CanonGlobal) : Int :=
  let v := landValue g
  if TaxKernel.K.«twLandClassConfirmed».str g.raw == "self_use" then v * 2 / 1000 else
  let s := TaxKernel.K.«twLandProgressiveStartValueConfirmed».int g.raw
  let x := pos (v - s)
  (min v s * 10 + min x (5 * s) * 15 + min (pos (x - 5 * s)) (5 * s) * 25 +
    min (pos (x - 10 * s)) (5 * s) * 35 + min (pos (x - 15 * s)) (5 * s) * 45 +
    pos (x - 20 * s) * 55) / 1000

def houseCommon (g : CanonGlobal) : Bool :=
  common g ||
    (g.year == 2026 && g.entity == .household && TaxKernel.K.«date».str g.raw == "2026-07-01" &&
      g.assets.length == 1 && g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
      TaxKernel.K.«twOtherTaxCompleteFacts».bool g.raw &&
      TaxKernel.K.«twPropertyFullYearAndInterestConfirmed».bool g.raw &&
      TaxKernel.K.«twPropertyNoOtherReliefsConfirmed».bool g.raw)

/- Ordinary residential use: 房屋稅條例5(1)(1)(4),5(2),6,25.
「其他住家用房屋」 is distinct from 「非住家用房屋」 under5(1)(2).
Local source URLs/version dates/SHA256 and conditions:
owners/TW/RESIDENTIAL_HOUSE_REVIEW.md, residential_house_inputs/sources_taoyuan.json.
Schedules read for both2025-07-01 and2026-07-01. Tainan effective2025-07-01;
other retained municipal schedules effective2024-07-01. Earlier Tainan rate not extended.
Generated via owners/TW/tools/generate_taoyuan_house.py.
-/
def residentialAt (g : CanonGlobal) (i : Nat) : Bool :=
  let raws := (g.raw.getObjValD TaxKernel.K.«assets».name).getArr?.toOption.getD #[]
  match raws[i]? with
  | none => false
  | some j => TaxKernel.K.«twUseCategory».str j == "3.其他非自住住家用房屋" ||
      TaxKernel.K.«twUseCategory».str j == "other_residential"

def hasResidential (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (g.assets.zipIdx.any fun (_, i) => residentialAt g i)

/-- Complete-facts one-asset input declares one nationwide ordinary taxable unit.
An explicit legal nationwide count takes precedence; zero/malformed is unsupported. -/
def residentialCount (g : CanonGlobal) : Int :=
  match g.raw.getObjVal? TaxKernel.K.«twHouseNationwideOtherResidentialCount».name with
  | .error _ => if TaxKernel.K.«twOtherTaxCompleteFacts».bool g.raw && g.assets.length == 1 then 1 else 0
  | .ok j => j.getInt?.toOption.getD 0

/-- Enacted whole-count rates; source words are beside each representation. -/
def residentialRate (region : String) (n : Int) : Option (Int × String) :=
  if n <= 0 then none else
  if ["A", "Taipei", "臺北市"].contains region then
    -- 臺北市房屋稅徵收自治條例4(1)1(4),12, amended2024-11-29:
    -- 二戶以內...百分之三點二;三戶至四戶...三點八;五戶至六戶...四點二;七戶以上...四點八
    some (if n <= 2 then 320 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "臺北市房屋稅徵收自治條例4(1)1(4),12;2024-11-29;effective2024-07-01")
  else if ["E", "Kaohsiung", "高雄市"].contains region then
    -- 高雄市房屋稅徵收自治條例4(1)1(4),10, amended2025-02-10:
    -- 二戶以內...百分之三點二;三戶至四戶...三點八;五戶至六戶...四點二;七戶以上...四點八
    some (if n <= 2 then 320 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "高雄市房屋稅徵收自治條例4(1)1(4),10;2025-02-10;effective2024-07-01")
  else if ["O", "Hsinchu City", "新竹市"].contains region then
    -- 新竹市房屋稅徵收率自治條例2(1)1(4),3, effective2024-07-01:
    -- 一戶...百分之二點六;二至四戶...三點二;五至六戶...三點八;七戶以上...四點八
    some (if n == 1 then 260 else if n <= 4 then 320 else if n <= 6 then 380 else 480,
      "新竹市房屋稅徵收率自治條例2(1)1(4),3;effective2024-07-01")
  else if ["C", "Keelung", "基隆市"].contains region then
    -- 基隆市房屋稅徵收率自治條例2(1)1(4),3, amended2024-12-17:
    -- 一戶以內...百分之二點六;二至四戶...三點二;五至六戶...三點八;七戶以上...四點八
    some (if n == 1 then 260 else if n <= 4 then 320 else if n <= 6 then 380 else 480,
      "基隆市房屋稅徵收率自治條例2(1)1(4),3;2024-12-17;effective2024-07-01")
  else if ["B", "Taichung", "臺中市"].contains region then
    -- 臺中市房屋稅徵收率自治條例3(1)1(4),3(2),5, amended2025-01-13:
    -- 二戶以下...百分之三點二;三戶至四戶...三點八;五戶至六戶...四點二;七戶以上...四點八
    some (if n <= 2 then 320 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "臺中市房屋稅徵收率自治條例3(1)1(4),3(2),5;2025-01-13;effective2024-07-01")
  else if ["D", "Tainan", "臺南市"].contains region then
    -- 臺南市房屋稅徵收率自治條例3(1)1(4),3(3),4, amended2025-12-29:
    -- 二戶以內...百分之二點六;三戶至四戶...三點八;五戶至六戶...四點二;七戶以上...四點八
    -- 第4條: 自中華民國一百十四年七月一日施行; both supported July1 dates qualify.
    some (if n <= 2 then 260 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "臺南市房屋稅徵收率自治條例3(1)1(4),3(3),4;2025-12-29;effective2025-07-01")
  else if ["H", "Taoyuan", "桃園市"].contains region then
    -- 桃園市房屋稅徵收率自治條例2(1)1(4),4, amended2024-12-25:
    -- 二戶以內...百分之三點二;三戶至四戶...三點八;五戶至六戶...四點二;七戶以上...四點八
    some (if n <= 2 then 320 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "桃園市房屋稅徵收率自治條例2(1)1(4),4;2024-12-25;effective2024-07-01")
  else if ["F", "New Taipei", "New Taipei City", "新北市"].contains region then
    -- 新北市房屋稅徵收率自治條例2(1)(4),3, amended2025-02-26:
    -- 二戶以內...百分之三點二;三至四戶...百分之三點八;五至六戶...百分之四點二;七戶以上...百分之四點八
    some (if n <= 2 then 320 else if n <= 4 then 380 else if n <= 6 then 420 else 480,
      "新北市房屋稅徵收率自治條例2(1)(4),3;2025-02-26;effective2024-07-01;https://web.law.ntpc.gov.tw/Scripts/FLAWDAT0202.aspx?fcode=C0030089")
  else if ["I", "Chiayi City", "嘉義市"].contains region then
    -- 嘉義市房屋稅徵收率自治條例2(1)1(4),3, effective2024-07-01:
    -- 持有一戶者，為百分之二點六；持有二戶至四戶者，每戶均為百分之三點二；持有五至六戶者，每戶均為百分之三點八；持有七戶以上者，每戶均為百分之四點八。
    some (if n == 1 then 260 else if n <= 4 then 320 else if n <= 6 then 380 else 480,
      "嘉義市房屋稅徵收率自治條例2(1)1(4),3;effective2024-07-01")
  else if ["J", "Hsinchu County", "新竹縣"].contains region then
    -- 新竹縣房屋稅徵收率自治條例2(1)1(2)4,3, 2024-07-01 府行法字第1130031696號:
    -- 第一級一戶稅率為百分之二點六，第二級二戶至四戶每戶稅率均為百分之三點二，第三級五戶至六戶每戶稅率均為百分之三點八，第四級七戶以上每戶稅率均為百分之四點八。
    some (if n == 1 then 260 else if n <= 4 then 320 else if n <= 6 then 380 else 480,
      "新竹縣房屋稅徵收率自治條例2(1)1(2)4,3;2024-07-01;effective2024-07-01")
  else none

def residentialReady (g : CanonGlobal) : Bool :=
  houseCommon g && residentialAt g 0 &&
    TaxKernel.K.«twHouseCurrentBuildingValueConfirmed».bool g.raw &&
    !TaxKernel.K.«twHouseArticle5SelfUseConditionsConfirmed».bool g.raw &&
    !TaxKernel.K.«twHouseSingleNationwideOwnerSpouseMinorChildrenConfirmed».bool g.raw &&
    g.assets.all (fun a => a.kind == .realEstate && 0 <= a.assessed &&
      (residentialRate a.region (residentialCount g)).isSome)

def residentialCharges (g : CanonGlobal) : List Charge :=
  if !residentialReady g then [] else
  g.assets.zipIdx.filterMap fun (a, i) =>
    match residentialRate a.region (residentialCount g) with
    | none => none
    | some (bp, citation) =>
      some (charge .propertyRecurrent "房屋稅 (其他住家用)" a.assessed id
        (fun v => divR .down (v * bp) BP)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := s!"房屋稅條例5(1)1(4),5(2),6;{citation};year={g.year};nationwide ordinary taxable count={residentialCount g};rate={bp}bp;complete full-year ownership and residual residential classification supplied;existing whole-TWD down-rounding convention"))

def residentialNotes (g : CanonGlobal) : List String :=
  if !hasResidential g then [] else if residentialReady g then
    ["房屋稅: declared ordinary residential category and complete nationwide taxable count; enacted municipal schedule for supplied year. Assessed building value, full year/interest and no other reliefs supplied; fractional TWD uses the existing model convention."]
  else
    ["房屋稅 unsupported: other residential use under 房屋稅條例5(1)1(4); local ordinance or complete nationwide-count/current-value/full-year/classification facts not established. No business-use rate applied."]

def houseEnabled (g : CanonGlobal) : Bool :=
  houseCommon g && TaxKernel.K.«twHouseCurrentBuildingValueConfirmed».bool g.raw &&
    TaxKernel.K.«twHouseArticle5SelfUseConditionsConfirmed».bool g.raw &&
    TaxKernel.K.«twHouseSingleNationwideOwnerSpouseMinorChildrenConfirmed».bool g.raw &&
    TaxKernel.K.«twHouseLocalThresholdLegallyApplicableConfirmed».bool g.raw &&
    g.assets.all (fun a => a.kind == .home && 0 <= a.assessed &&
      a.assessed <= TaxKernel.K.«twHouseLocalOnePercentThresholdConfirmed».int g.raw (-1))

def houseAmount (g : CanonGlobal) : Int :=
  match g.assets.head? with | none => 0 | some a => pos a.assessed / 100

def landCharge (g : CanonGlobal) : Charge :=
  charge .propertyRecurrent "地價稅" (landValue g) id (fun _ => landAmount g)
    (event := "asset 1") (level := .local)
    (statute := "土地稅法articles9/14/15/16/17/41;2025July1confirmedcityaggregate/start/self-use/effectiveapplication; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340096")

def family (f : Family) : Family :=
  { f with run := fun args g prev =>
      let cs := f.run args g prev
      -- A declared residential building is never charged as business premises.
      let cs := cs.filter fun c => !(c.oecd == .propertyRecurrent &&
        (g.assets.zipIdx.any fun (_, i) => residentialAt g i && c.event == s!"asset {i + 1}"))
      let cs := cs ++ residentialCharges g
      if landEnabled g then cs ++ [landCharge g] else
      cs.map fun c => if c.oecd == .propertyRecurrent && houseEnabled g then
        { c with
          tax := "房屋稅 (全國單一自住 1 %)",
          gross := houseAmount g, credit := 0, due := houseAmount g,
          statute := s!"房屋稅條例article5(1)1(1),25;confirmed{g.year}July1singlenationwideself-use/currentvalue/legallyapplicablelocal1percentthreshold; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340102" }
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
    if w.year == g.year && w.eventYear == g.year && (landEnabled g || houseEnabled g || hasResidential g) then
      let wrap (m : GlobalModel) : GlobalModel := { m with
        families := m.families.map (fun f => if f.id == some TwGlobal.FamilyIds.fam4100 then family f else f),
        unsupported := fun args g =>
          ((m.unsupported args g).filter fun s =>
            !(s.startsWith "房屋稅 on business-use buildings" &&
              !(g.assets.zipIdx.any fun (a, i) => a.kind == .realEstate && !residentialAt g i))).map (note g)
          ++ residentialNotes g }
      { dm with base := wrap dm.base, years := dm.years.map wrap }
    else dm
end TwGlobal.Property2025

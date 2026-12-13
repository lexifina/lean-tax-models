import KrGlobal.Place
import KrGlobal.Property
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Property tax with supplied municipal facts, 2025 and 2026

Official versions and original-language extracts: global/owners/KR/sources/property_held_articles.json.
Local Tax Act art. 111(1)1(a), official table alt text: "5,000만원 이하 1,000분의 2",
"5,000만원 초과 1억원 이하 ... 1,000분의3", "1억원 초과 ... 1,000분의5".
Decree art. 109(1)1: "토지 및 건축물: 시가표준액의 100분의 70".
Art. 113(1)1: "해당 지방자치단체 관할구역 ... 토지의 가액을 모두 합한 금액".
Art. 151(1)6: "재산세액(제112조제1항제2호 ... 제외한다)의 100분의 20".
Art. 112(1)2: "과세표준에 1천분의 1.4"; (2): "1천분의 2.3을 초과하지 아니하는 범위".

Every asset needs a named municipality in `region`. `krLandAggregate` declares art.106(1)1
classification, complete holdings for that taxpayer/municipality, and standard property/education rates.
`krUrbanTaxable` declares municipal designation and levy, decree art.111 eligibility, no art.112 exclusion,
and that the computed art.110 base needs no prior-year cap adjustment. The actual adopted rate is supplied
as `krUrbanRateBp` (1..23); absent/zero never selects a rate. These facts must be checked for the rule year.
Land is pooled by owner and municipality. Urban tax is excluded from the education-tax base.
The input profile does not compute reliefs, prior-year tax-burden limits or omitted holdings.
`krFireTaxable` states fire-service benefit, taxable building ownership and no art.145 exemption,
and standard local rates. `krFireMultiplier` supplies the applicable class (1/2/3, act146(3), decree138).
For a home, `krFireBuildingAssessed` must give the building-only assessed value; land is excluded.
Art146(3)1 table: "600만원 이하 10,000분의 4", "600만원 초과 1,300만원 이하 ... 10,000분의5",
"1,300만원 초과 2,600만원 이하 ... 10,000분의6", "2,600만원 초과 3,900만원 이하 ... 10,000분의8",
"3,900만원 초과 6,400만원 이하 ... 10,000분의10", "6,400만원 초과 ... 10,000분의12".
Art146(3)2/2-2: "100분의 200" / "100분의 300"; art146(4) uses the art110 base,
with the house building's separately assessed value times the housing ratio.
-/
namespace KrGlobal.PropertyInputs
open TaxKernel TaxKernel.Global Lean

def records (g : CanonGlobal) : List (Asset × Json) :=
  g.assets.zip ((TaxKernel.K.«assets».arr g.raw).toList)

def aggregateLand (p : Asset × Json) : Bool :=
  p.1.kind == .land && KrGlobal.KrPlace.ofText p.1.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krLandAggregate».bool p.2

def landBase (a : Asset) : Int := divR .down (pos a.statutoryValue * 70) 100

def landCharges (g : CanonGlobal) : List Charge := Id.run do
  let lands := (records g).filter aggregateLand
  let mut seen : List (Nat × String) := []
  let mut result : List Charge := []
  for (a, _) in lands do
    let owner := (a.person, a.region)
    if !seen.contains owner then
      seen := owner :: seen
      let base := isum ((lands.filter fun p => p.1.person == a.person && KrGlobal.KrPlace.ofText p.1.region == KrGlobal.KrPlace.ofText a.region).map fun p => landBase p.1)
      let due := (Schedule.ofList [(0, 20), (50000000, 30), (100000000, 50)]).tax {} base
      let ev := s!"land owner {a.person + 1}, {a.region}"
      result := result ++
        [charge .propertyRecurrent "재산세 (토지, 종합합산)" base id (fun _ => due)
          (event := ev) (level := .local)
          (statute := "지방세법 제106조 제1항 제1호, 제110조, 제111조 제1항 제1호 가목, 제113조 제1항 제1호; 시행령 제109조 제1항 제1호; supplied complete municipal holdings and standard rates"),
         charge .propertyRecurrent "지방교육세 (토지 재산세분, 20 %)" due id (fun b => divR .down (b * 20) 100)
          (event := ev) (level := .local) (statute := "지방세법 제151조 제1항 제6호; supplied standard local rate")]
  return result

def urbanBase (g : CanonGlobal) (a : Asset) : Int :=
  if a.kind == .home then
    match Property.oneHomeValue g with
    | some _ => (Property.oneHomeTax a.statutoryValue).base a
    | none => Property.prop0.base a
  else landBase a

def urbanEligible (p : Asset × Json) : Bool :=
  p.1.kind.isRealEstate && KrGlobal.KrPlace.ofText p.1.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krUrbanTaxable».bool p.2
    && 0 < TaxKernel.K.«krUrbanRateBp».int p.2 && TaxKernel.K.«krUrbanRateBp».int p.2 ≤ 23

def urbanCharges (g : CanonGlobal) : List Charge :=
  ((records g).zipIdx.filter fun (p, _) => urbanEligible p).map fun (p, i) =>
    charge .propertyRecurrent "재산세 도시지역분" (urbanBase g p.1) id
      (fun b => divR .down (b * TaxKernel.K.«krUrbanRateBp».int p.2) BP)
      (event := s!"asset {i + 1}, {p.1.region}") (level := .local)
      (statute := "지방세법 제110조, 제112조 제1항 제2호ㆍ제2항ㆍ제3항; 시행령 제109조ㆍ제111조; supplied municipality, eligible uncapped base and adopted rate; excluded from 제151조 제1항 제6호 education base")

def fireBase (g : CanonGlobal) (p : Asset × Json) : Int :=
  if p.1.kind == .realEstate then landBase p.1
  else if p.1.kind == .home && 0 ≤ TaxKernel.K.«krFireBuildingAssessed».int p.2 (-1) then
    let ratio := if (Property.oneHomeValue g).isSome then Property.oneHomeRatio p.1.statutoryValue else 60
    divR .down (TaxKernel.K.«krFireBuildingAssessed».int p.2 * ratio) 100
  else 0

def fireCharges (g : CanonGlobal) : List Charge :=
  ((records g).zipIdx.filter fun (p, _) =>
    KrGlobal.KrPlace.ofText p.1.region != KrGlobal.KrPlace.unstated && TaxKernel.K.«krFireTaxable».bool p.2 && 0 < fireBase g p &&
      [1, 2, 3].contains (TaxKernel.K.«krFireMultiplier».int p.2)).map fun (p, i) =>
    charge .propertyRecurrent "지역자원시설세 (소방분)" (fireBase g p) id
      (fun b => (Schedule.ofList [(0, 4), (6000000, 5), (13000000, 6), (26000000, 8),
        (39000000, 10), (64000000, 12)]).tax {} b * TaxKernel.K.«krFireMultiplier».int p.2)
      (event := s!"asset {i + 1}, {p.1.region}") (level := .local)
      (statute := "지방세법 제142조 제2항 제3호, 제143조 제3호, 제144조 제3호, 제145조 제2항, 제146조 제3항ㆍ제4항ㆍ제5항; 시행령 제138조; supplied fire benefit, taxable building, standard rates and risk class")

def family : Family :=
  { name := "4100 municipal property inputs", covers := [.propertyRecurrent],
    run := fun _ g _ => if g.year == 2025 || g.year == 2026 then landCharges g ++ urbanCharges g ++ fireCharges g else [] }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++ [family], unsupported := fun args g =>
      let original := m.unsupported args g
      if (records g).any urbanEligible &&
          ((records g).filter fun p => p.1.kind.isRealEstate).all urbanEligible then
        original.filter fun s => !s.startsWith "도시지역분 (지방세법 art. 112"
      else original }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.PropertyInputs

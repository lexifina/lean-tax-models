import JpGlobal.Property
import JpGlobal.TokyoLandClass
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tokyo 2026: ordinary land parcels with prior-year assessment facts

Local Tax Act 349-3-2(2), 702-3(2), supplementary arts. 18(1)-(5), 25(1)-(5):
https://laws.e-gov.go.jp/api/2/law_data/325AC0000000226?asof=2026-07-01&law_full_text_format=xml
Tokyo Tax Ordinance arts. 122, 134(1)(4), 188-27, 188-30 and supplementary
arts. 15-3, 20, 20-3 (2026 text): https://www.reiki.metro.tokyo.lg.jp/
Governor's small non-residential land remission instrument, amended 2026-03-27,
sections 1-6: https://www.tax.metro.tokyo.lg.jp/documents/d/tax/hijyuu2youko
Read texts and exact public-viewer responses: global/othertax/wo3/sources/resume2/.

Explicit parcel interface: region Tokyo denotes the 23 special wards; assessed
is the current registered price; landAreaM2 is the whole ordinary parcel's area.
residential asserts qualifying residential use under art. 349-3-2. Prior bases
are the effective preceding-year bases, including any deemed base carried under
the ordinance's annual cap. smallNonResidentialRelief asserts granted relief
and its owner/application/non-overlap conditions; it is not inferred from area.
That flag controls remission only; ordinary base adjustment uses the supplied
assessment facts independently of a remission grant.

Scope: ordinary commercial parcels with positive area and prior bases, without
a remission grant. Residential parcels and granted commercial remission remain
limited to whole parcels <=200 m2. Commercial burdens
are evaluated independently for fixed and city tax. Annual adjustments and the 110% cap precede the applicable
half city-tax relief or 20% remission. Per-parcel equivalent amounts use yen
flooring (remission rounded up), as the authority's published parcel convention;
this is not an owner's aggregated bill, exemption threshold or bill rounding.
Missing/invalid commercial classification now leaves recurrent land tax uncomputed
with an asset-specific grade-C diagnostic; see TokyoLandClass and its source register.
-/

namespace JpGlobal.Y2026.TokyoProperty
open TaxKernel TaxKernel.Global Lean

def priorEvidence : String :=
  "地方税法 350 (固定資産税 1.4 %) and 702の4 (都市計画税, max 0.3 %) identical in e-Gov texts as of 2025-07-01 and 2026-07-01 (research jp.json entry 10, reviewer C, A)"

/-- FY2026 supplementary18(4)/25(4): "〇・六以上〇・七以下" retains each
prior base;18(5)/25(5): "〇・七を超える", "十分の七" caps it at 70%.
Owned scoped generator: cover/Y26D/generator_inputs/jp_tokyo_ordinary_area.json. -/
def eligible (g : CanonGlobal) (a : Asset) (j : Json) : Bool :=
  let area := TaxKernel.K.«landAreaM2».int j
  let fp := TaxKernel.K.«priorFixedAssetTaxBase».int j
  let cp := TaxKernel.K.«priorCityPlanningTaxBase».int j
  a.kind == .land && TaxKernel.K.«region».str j == "Tokyo" && a.statutoryValue > 0 &&
    area > 0 && fp > 0 && cp > 0 &&
    (TaxKernel.K.«residential».bool j || TokyoLandClass.commercial g.year j) &&
    (area <= 200 || !(TaxKernel.K.«residential».bool j || TaxKernel.K.«smallNonResidentialRelief».bool j))

def annualBase (price prior : Int) (residential city : Bool) : Int :=
  let standard := if residential then price / (if city then 3 else 6) else price
  let ceiling := if residential then standard else standard * 60 / 100
  let adjusted :=
    if !residential && prior * 100 > standard * 70 then standard * 70 / 100
    else if !residential && prior * 100 >= standard * 60 then prior
    else min ceiling (max (standard * 20 / 100) (prior + standard * 5 / 100))
  min adjusted (prior * 110 / 100)

def parcelCharge (a : Asset) (j : Json) (i : Nat) (city : Bool) : Charge :=
  let residential := TaxKernel.K.«residential».bool j
  let prior := intField j (if city then "priorCityPlanningTaxBase" else "priorFixedAssetTaxBase")
  let base := annualBase a.statutoryValue prior residential city
  let initial := base * (if city then 30 else 140) / 10000
  let relief := if residential then (if city then (initial + 1) / 2 else 0)
    else if TaxKernel.K.«smallNonResidentialRelief».bool j then (initial + 4) / 5 else 0
  charge .propertyRecurrent (if city then Property.prop1.name else Property.prop0.name)
    a.statutoryValue (fun _ => base) (fun _ => initial - relief)
    (event := s!"asset {i + 1}") (level := .local)
    (statute := if city then
      "地方税法 702-3; 附則25; 東京都都税条例188-27,188-30,附則20,20-3; 2026 small non-residential remission sections1-6 (parcel equivalent)"
      else "地方税法349-3-2; 附則18; 東京都都税条例122,134,附則15-3; 2026 small non-residential remission sections1-6 (parcel equivalent)")

def charges (g : CanonGlobal) (city : Bool) : List Charge :=
  let raw := TaxKernel.K.«assets».arr g.raw
  let p := if city then Property.prop1 else Property.prop0
  (g.assets.zipIdx.filter fun (a, i) => p.kinds.contains a.kind &&
    !(TokyoLandClass.blocked g.year a (raw[i]?.getD Json.null))).map fun (a, i) =>
    let j := raw[i]?.getD Json.null
    if eligible g a j then parcelCharge a j i city
    else (charge .propertyRecurrent p.name (p.value a) (fun _ => p.base a) (fun _ => p.amount a)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := if city then "地方税法 art. 702-4 (max 0.3 %)" else "地方税法 art. 350 (1)")).citeYear 2026 priorEvidence

def fam0 : Family :=
  { Property.fam0 with run := fun _ g _ => charges g false ++ charges g true }

end JpGlobal.Y2026.TokyoProperty


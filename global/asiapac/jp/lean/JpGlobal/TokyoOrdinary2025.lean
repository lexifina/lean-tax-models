import JpGlobal.Property
import JpGlobal.TokyoLandClass
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tokyo FY2025: ordinary commercial land with effective prior assessment facts

Local Tax Act supplementary18/25(1)-(5), held official asof2025-07-01:
https://laws.e-gov.go.jp/api/2/law_data/325AC0000000226_20250620_507AC0000000074?law_full_text_format=xml
Tokyo Tax Ordinance122,188-27,supplementary15-3(2),20-3(2), explicitly FY2025:
https://www.reiki.metro.tokyo.lg.jp/
Source words, versions, hashes and conditions:
cover/Y26D/sources/jp_tokyo_ordinary2025_read.json.
Generated from cover/Y26D/generator_inputs/jp_tokyo_ordinary2025.json.

Tokyo denotes the23specialwards. This route requires ordinary whole commercial
land, positive current registered price, positive declared area and both positive
effective prior assessed bases, including any deemed bases after the annual cap.
No special base multipliers, mixed/shared allocation or inferred remission.
An asserted remission grant or residential use stays outside this ordinary route.
Per-parcel equivalent yen amounts only; owner aggregation/exemption and bill
rounding are not determined. Existing other-property behavior is preserved.
-/

namespace JpGlobal.TokyoOrdinary2025
open TaxKernel TaxKernel.Global Lean

def eligible (g : CanonGlobal) (a : Asset) (j : Json) : Bool :=
  g.year == 2025 && a.kind == .land && TaxKernel.K.«region».str j == "Tokyo" &&
    a.statutoryValue > 0 && TaxKernel.K.«landAreaM2».int j > 0 &&
    TaxKernel.K.«priorFixedAssetTaxBase».int j > 0 && TaxKernel.K.«priorCityPlanningTaxBase».int j > 0 &&
    !(TaxKernel.K.«residential».bool j || TaxKernel.K.«smallNonResidentialRelief».bool j) &&
    TokyoLandClass.commercial g.year j

/-- Ordinary commercial bands, then the explicitly FY2025 Tokyo annual cap. -/
def annualBase (price prior : Int) : Int :=
  let adjusted :=
    if prior * 100 > price * 70 then price * 70 / 100
    else if prior * 100 >= price * 60 then prior
    else min (price * 60 / 100)
      (max (price * 20 / 100) (prior + price * 5 / 100))
  min adjusted (prior * 110 / 100)

def charges (g : CanonGlobal) (city : Bool) : List Charge :=
  let raw := TaxKernel.K.«assets».arr g.raw
  let p := if city then Property.prop1 else Property.prop0
  (g.assets.zipIdx.filter fun (a, i) => p.kinds.contains a.kind &&
    !(TokyoLandClass.blocked g.year a (raw[i]?.getD Json.null))).map fun (a, i) =>
    let j := raw[i]?.getD Json.null
    if eligible g a j then
      let prior := intField j (if city then "priorCityPlanningTaxBase" else "priorFixedAssetTaxBase")
      let base := annualBase a.statutoryValue prior
      let amount := base * (if city then 30 else 140) / 10000
      charge .propertyRecurrent p.name a.statutoryValue (fun _ => base) (fun _ => amount)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := if city then "地方税法附則25(1)-(5); 東京都都税条例188-27,附則20-3(2); FY2025 ordinary parcel equivalent"
          else "地方税法附則18(1)-(5); 東京都都税条例122,附則15-3(2); FY2025 ordinary parcel equivalent")
    else
      charge .propertyRecurrent p.name (p.value a) (fun _ => p.base a) (fun _ => p.amount a)
        (event := s!"asset {i + 1}") (level := .local)
        (statute := if city then "地方税法 art. 702-4 (max 0.3 %)" else "地方税法 art. 350 (1)")

def fam0 : Family :=
  { Property.fam0 with run := fun _ g _ => charges g false ++ charges g true }

def families : List Family :=
  Property.families.map fun f => if f.name == Property.fam0.name then fam0 else f

end JpGlobal.TokyoOrdinary2025

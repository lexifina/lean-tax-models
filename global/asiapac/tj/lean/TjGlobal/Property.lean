import TjGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tajikistan 2025: tax on real estate of individuals (4100), per m²

Tax Code of the Republic of Tajikistan (2021), edition of 14 May 2025, Tajik original and the Tax Committee's English text
(`world/B05-former-ussr/tj/law/tc_tj_20250514.txt`, `tc_en_20250514.txt`), ch. 48 §1:
* **art. 344**: payers are individuals and legal entities owning or using immovable property; **art. 346 (1)**: base = the
  area occupied (each floor separately); (2) auxiliary premises of individuals 50 %;
* **art. 348 (1) 1)**: residential buildings and their auxiliary buildings, as % of the indicator for calculations per m²
  with the regional coefficient: up to 90 m² 3 %, 90-200 m² 4 %, above 200 m² 6 % (read here as the part of the area in
  each band: the Code does not say whether the whole area takes the band's rate); (2) coefficients 1.0 (Dushanbe) to 0.1;
* State Budget Law 2025 art. 23 (1): indicator for calculations 75 somoni (`budget2025_tj.txt`).
Input: asset `"areaM2"` (floor area) on `home` assets, `region` as in `coef10`. `шаҳри NAME` designates a listed city
territory, `деҳоти NAME` the listed rural territory of its parent district/city; an unknown parent is not group 6.
Arts. 342(1), 355(4): an asset marked `foreign` or with a non-TJ `situs` does not receive a TJ local charge.
Groups 4 and 6 require an identified statutory group. Assets without `areaM2` are not computed
(flagged). Non-residential use (art. 348 (1) 2)-4)), land tax (art. 352) and the art. 347 exemptions are not applied.
-/

namespace TjGlobal.Property
open TaxKernel TaxKernel.Global

/-- Budget Law 2025 art. 23 (1): the indicator for calculations, 75 somoni from 1 January 2025. -/
def indicator : Int := 75

/-- art. 348 (2) regional coefficient in tenths, from the asset `region`: `dushanbe` 1.0; `khujand`, `bokhtar`,
`kulob` 0.8; `group3` 0.6; `group4` 0.4; `group5` 0.3; `group6` 0.2; `group7` 0.1. -/
def coef10 (region : String) : Int :=
  match region with
  | "dushanbe" | "Душанбе" | "group1" => 10
  | "khujand" | "bokhtar" | "kulob" | "Хуҷанд" | "Бохтар" | "Кӯлоб" | "group2" => 8
  | "group3" => 6 | "group4" => 4 | "group5" => 3 | "group6" => 2 | "group7" => 1
  | _ =>
    if region.startsWith "шаҳри " then
      match (region.dropPrefix "шаҳри ").toString with
      | "Душанбе" => 10
      | "Хуҷанд" | "Бохтар" | "Кӯлоб" => 8
      | "Гулистон" | "Бӯстон" | "Истиқлол" | "Истиќлол" | "Истаравшан" | "Исфара" | "Конибодом"
      | "Панҷакент" | "Ваҳдат" | "Ҳисор" | "Турсунзода" | "Роғун" | "Норак" | "Левакант" | "Кӯшониён" | "Хоруғ" => 6
      | _ => 0
    else if region.startsWith "деҳоти " then
      match (region.dropPrefix "деҳоти ").toString with
      | "Истаравшан" | "Гулистон" | "Бӯстон" | "Бўстон" | "Бобоҷон Ғафуров" | "Исфара" | "Конибодом"
      | "Спитамен" | "Ҷаббор Расулов" | "Панҷакент" | "Ваҳдат" | "Рӯдакӣ" | "Турсунзода" | "Шаҳринав"
      | "Ҳисор" | "Ёвон" | "Восеъ" | "Данғара" | "Кӯлоб" | "Фархор" | "Мир Саид Алии Ҳамадонӣ" | "Муъминобод"
      | "Норак" | "Вахш" | "Қубодиён" | "Ҷайҳун" | "Носири Хусрав" | "Панҷ" | "Левакант" | "Хуросон"
      | "Ҷалолиддини Балхӣ" | "Дӯстӣ" | "Шаҳритус" => 3
      | "Роғун" | "Деваштич" | "Айнӣ" | "Кӯҳистони Мастчоҳ" | "Шаҳристон" | "Нуробод" | "Рашт"
      | "Ванҷ" | "Дарвоз" | "Ишкошим" | "Роштқалъа" | "Рӯшон" | "Мурғоб" | "Шуғнон" => 1
      | _ => 0
    else 0

/-- art. 348 (1) 1): residential buildings, % of the indicator per m²: 3 % to 90 m², 4 % from 90 to 200 m², 6 % above
(read as the part of the area in each band), in basis points times m². -/
def resTicks (area : Int) : Int :=
  min (pos area) 90 * 300 + min (pos (area - 90)) 110 * 400 + pos (area - 200) * 600

/-- Annual tax in somoni (down): area bands × indicator × regional coefficient. -/
def realTaxAt (annualIndicator : Int) (region : String) (area : Int) : Int :=
  divR .down (resTicks area * annualIndicator * coef10 region) 100000

def realTax := realTaxAt indicator

private def propertyAsset (g : CanonGlobal) (index : Nat) : Lean.Json :=
  (TaxKernel.K.«assets».arr g.raw).toList.getD index Lean.Json.null

/-- The asset's floor area from the line's raw JSON (`"areaM2"`; 0 when absent), as R5 AZ/GE/DZ. -/
def areaOf (g : CanonGlobal) (i : Nat) : Int := TaxKernel.K.«areaM2».int (propertyAsset g i)

private def domesticLocation (asset : Lean.Json) : Bool :=
  !TaxKernel.K.«foreign».bool asset && match asset.getObjValD TaxKernel.K.«situs».name with
    | .null => true
    | .str country => country.isEmpty || country.toUpper == "TJ"
    | _ => false

private def hasUnlocatedHome (g : CanonGlobal) : Bool :=
  g.entity != .company && g.assets.zipIdx.any fun (holding, index) =>
    holding.kind == .home && !domesticLocation (propertyAsset g index)

def hasFlatProfile (g : CanonGlobal) : Bool :=
  g.entity == .household && TaxKernel.K.«dwelling».str (g.raw.getObjValD TaxKernel.K.«property».name) == "flat"

private def flatPlace (record : Lean.Json) : Option String := do
  let zone ← (record.getObjValD TaxKernel.K.«zone».name).getStr?.toOption <|> (if record.getObjValD TaxKernel.K.«zone».name == .null then some "" else none)
  let locality ← (record.getObjValD TaxKernel.K.«locality».name).getStr?.toOption <|> (if record.getObjValD TaxKernel.K.«locality».name == .null then some "" else none)
  let place := if locality.isEmpty then zone else locality
  guard (coef10 place > 0)
  guard (zone.isEmpty || locality.isEmpty || zone == locality || ((zone.startsWith "group" || locality.startsWith "group") && coef10 zone == coef10 locality))
  return place

private def flatFacts (g : CanonGlobal) : Option (String × Int) := do
  guard (hasFlatProfile g && !g.assets.any (fun holding => holding.kind == .home || holding.kind == .realEstate))
  let record := g.raw.getObjValD TaxKernel.K.«property».name
  let area ← (record.getObjValD TaxKernel.K.«builtArea».name).getInt?.toOption
  guard (0 < area && area < 90 && domesticLocation record)
  guard ([Lean.Json.null, .bool false].contains (record.getObjValD TaxKernel.K.«foreign».name))
  guard ([Lean.Json.null, .arr #[]].contains (record.getObjValD TaxKernel.K.«transfers».name))
  guard ([Lean.Json.null, .str "flat"].contains (record.getObjValD TaxKernel.K.«buildingKind».name))
  guard (record.getObjValD TaxKernel.K.«use».name == .str "residential" ||
    (record.getObjValD TaxKernel.K.«use».name == .null && record.getObjValD TaxKernel.K.«ownerOccupied».name == .bool true))
  let place ← flatPlace record
  return (place, area)

private def flatCharges (g : CanonGlobal) (annualIndicator : Int) (budgetSource : String) : List Charge :=
  match flatFacts g with
  | none => []
  | some (place, area) =>
    [charge .propertyRecurrent "Tax on real estate (residential)" area pos (realTaxAt annualIndicator place)
      (event := "property profile") (level := .local)
      (statute := s!"Tax Code arts. 344-346, 348(1)(1),(2), 354: то 90 метри мураббаъ - 3 фоиз; ordinary full-year residential flat, coefficient {coef10 place}/10; {budgetSource}; personal exemptions under art. 347 are not assessed")]

def realFamily (annualIndicator : Int) (budgetSource : String) : Family :=
  { name := "4100 tax on real estate (Tax Code art. 348)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      flatCharges g annualIndicator budgetSource ++ (g.assets.zipIdx.filterMap fun (a, i) =>
        let ar := areaOf g i
        if ar ≤ 0 || a.kind != .home || coef10 a.region == 0 || !domesticLocation (propertyAsset g i) then none
        else some (charge .propertyRecurrent "Tax on real estate (residential)" ar pos (realTaxAt annualIndicator a.region)
          (event := s!"property {i + 1}") (level := .local)
          (statute := s!"Tax Code 2021 arts. 344-346, 348 (1) 1), (2) (coefficient {coef10 a.region}/10); {budgetSource}"))) }

def realF := realFamily indicator "Budget Law 2025 art. 23 (1)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard realTax "dushanbe" 100 == 232
#guard realTax "kulob" 250 == 606
#guard realTax "group7" 50 == 11

def families : List Family := [realF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.assets.any (fun a => a.kind == .home || a.kind == .realEstate) then ["tax on real estate needs asset areaM2 and a recognised art. 348(2) region (otherwise not computed); part-of-area bands are the model's reading; art. 347 exemptions not applied"] else [])
  ++ (if hasUnlocatedHome g then ["4100: no TJ local charge for a home with foreign or inconsistent situs (Tax Code arts. 342(1), 355(4)); foreign tax is not computed"] else [])
  ++ (if hasFlatProfile g && (flatFacts g).isNone then ["4100: no separate assessment from the flat profile; residential use, domestic locality, full-year holding and a whole floor area below 90 m² are required for this calculation. Profiles alongside building assets are not added a second time (Tax Code arts. 344-348, 354)."] else [])
  ++ (if g.assets.any (fun a => a.kind == .realEstate || a.kind == .land) then ["non-residential real estate (art. 348 (1) 2)-4)) and land tax (arts. 349-352) not computed"] else [])
  ++ (if g.entity == .company then ["real estate and land tax of legal entities not computed"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 motor vehicle tax (Tax Code arts. 357-362) is not computed; no vehicle tax amount is reported"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0

/- 237 m2: bands 90*300 + 110*400 + 37*600 = 93 200 bp-m2; x 78 TJS x coef 10/10 / 100 000 = 726.96 -> 726 (down);
Khujand coef 0.8: 93 200 x 78 x 8 / 100 000 = 581.56 -> 581. -/
-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): art. 348(1)1) "то 90 метри мураббаъ - 3 фоиз; аз 90 то 200 - 4 фоиз; зиёда аз 200 - 6 фоиз"; art. 348(2) coefficients Dushanbe 1, Khujand 0.8; indicator 78 (Budget Law 2026 art. 24(1))
#guard realTaxAt 78 "dushanbe" 237 == 726
#guard realTaxAt 78 "khujand" 237 == 581

end TjGlobal.Property

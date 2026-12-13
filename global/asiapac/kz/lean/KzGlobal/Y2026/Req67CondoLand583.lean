import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2026: Condominium land tax for non-individual owners and non-residential unit owners (art. 583(9))

Sources (Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII, in force 1 January 2026 per art. 848(1)):
* Russian official text: `https://old.adilet.zan.kz/rus/docs/K2500000214`, held copy
  `global/y2026/workB/fetch/kz/tc2025.html.txt`
  (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`;
  matches held DOCX `KZ-TaxCode2025-RU.docx`, SHA-256 `20df3c882be3098ae0010f72320d91723973ade7fc347ffe7653152440b9b03d`).
* Kazakh official text: `https://old.adilet.zan.kz/kaz/docs/K2500000214`
  (fetched 2026-12-04, SHA-256 `8123c7d1ca43b7c24c1bcb2b2548f1eaf7743cccdd07336687b635c4272fb570`;
  matches held DOCX `KZ-TaxCode2025-KK.docx`, SHA-256 `9b0c43b08803cb2599f0f449f17bc1bbba9b12bd630c6f46efad81bbd47e8aff`).

## Provisions (tax year 2026)
* **ст. 571 п. 1, 3, 4 (taxpayers and non-taxpayers)**:
  - Taxpayers hold land plots by ownership, permanent land use, or primary gratuitous temporary land use.
  - Non-taxpayers (п. 3): (1) peasant/farm-household special tax regime on qualifying farm land,
    (2) state institutions and public secondary schools («государственные учреждения и государственные учебные заведения среднего образования»),
    (3) state enterprises of correctional institutions, (4) religious associations.
    Per п. 4, (3) and (4) are taxpayers on land transferred into use, trust management, or lease.
* **ст. 575 (tax base)**: «Налоговой базой для определения земельного налога является площадь земельного участка и (или) земельной доли.» (m²).
* **ст. 577 (settlement land base rates, KZT/m²)**:
  - 30-row table (verified identical in RU and KK official texts): Column 3 (land other than housing fund; e.g. Almaty 28.95, Astana 19.30, Shymkent 9.17)
    and Column 4 (land under housing fund; e.g. Almaty 0.96, Astana 0.96, Shymkent 0.58),
    plus other cities of regional significance (85 % of regional centre col 3; 0.39 KZT/m² col 4) and
    other cities of district significance (75 % of regional centre col 3; 0.19 KZT/m² col 4), Posyolok (0.96 / 0.13), Village (0.48 / 0.09).
* **ст. 582 п. 1–4 (adjustments and coefficients)**:
  - п. 1: local maslikhat may raise or lower art. 577 base rates by up to 50 % (`rateAdjustBp` in `[5000, 15000]`).
  - п. 2: coefficient 0 (`"zero"`) for disability orgs, SEZ priority orgs, investment priority projects, investment agreement parties, SEZ/IZ managers.
  - п. 3: coefficient 0.1 (`"tenth"`) for children's health institutions, state forestry/fish-breeding enterprises, medical-production enterprises,
    qualifying tech parks, qualifying NPOs, social-sphere organisations (art. 15(2)).
  - п. 4: coefficient 0 (п. 2(1)) and 0.1 (п. 3(4)) are lost on leased/commercial-use land unless income goes to the state budget.
* **ст. 583 п. 9 (condominium land tax — bilingual text discrepancy in subpoint 2)**:
  - **Chapeau (RU and KK match)**:
    RU: «9. Земельный участок, являющийся частью объекта кондоминиума, подлежит обложению земельным налогом пропорционально доле каждого
    собственника помещения (части здания), за исключением физического лица – собственника квартиры (жилища), в общем имуществе, являющемся частью
    объекта кондоминиума.»
    KK: «9. Кондоминиум объектісінің бір бөлігі болып табылатын жер учаскесіне, пәтердің (тұрғынжайдың) меншік иесі – жеке тұлғаны қоспағанда,
    кондоминиум объектісінің бір бөлігі болып табылатын ортақ мүліктегі үй-жайдың (ғимараттың бір бөлігінің) әрбір меншік иесінің үлесіне
    пропорционалды түрде жер салығы салынуға жатады.»
    -> Individuals owning a dwelling/apartment are excluded (0 tax); non-individual owners of dwellings and ALL owners (corporate, IE, or individual)
    of non-residential premises are taxed proportionally to their share in the condominium's common property.
  - **Subpoint 1 (dwelling owned by non-individual — RU and KK match)**:
    RU: «1) доле собственника жилища, за исключением физического лица, в общем имуществе, подлежит обложению земельным налогом по базовым ставкам
    налога на земли населенных пунктов, установленным в **графе 4** таблицы статьи 577 настоящего Кодекса;»
    KK: «1) жеке тұлғаны қоспағанда, ортақ мүліктегі тұрғынжай меншік иесінің үлесіне сәйкес келетін жер учаскесінің бір бөлігіне осы Кодекстің
    577-бабында келтірілген кестенің **4-бағанында** белгіленген елді мекендердің жеріне арналған базалық салық мөлшерлемелері бойынша жер салығы
    салынуға жатады;»
    -> Column 4 (housing-fund base rate). See also **ст. 585 п. 3** below.
  - **Subpoint 2 (non-residential premises / part of non-residential building — BILINGUAL DISCREPANCY)**:
    RU: «2) доле собственника нежилого помещения (части здания, не являющегося жилым) в общем имуществе, подлежит обложению земельным налогом по
    базовым ставкам налога на земли населенных пунктов, установленным в **графе 3** таблицы статьи 577 настоящего Кодекса.» -> **Column 3** (non-housing).
    KK: «2) ортақ мүліктегі тұрғын емес үй-жайдың (тұрғын емес ғимараттың бір бөлігінің) меншік иесінің үлесіне сәйкес келетін жер учаскесінің
    бір бөлігіне осы Кодекстің 577-бабы кестесінің **4-бағанында** белгіленген елді мекендердің жеріне арналған базалық салық мөлшерлемелері
    бойынша жер салығы салынуға жатады.» -> **Column 4** (housing-fund rate, 30.16× lower in Almaty: 0.96 vs 28.95 KZT/m²).
    Default is the Russian official text (`statuteLanguage = "ru"` -> Column 3); setting `statuteLanguage = "kk"` / `"kz"` / `"kaz"` or
    `useKazakhText = true` applies the Kazakh official text (Column 4). In both cases an `unsupported` diagnostic records the bilingual discrepancy.
* **ст. 585 п. 2 (partial lease by art. 571(3)(3)-(4) exempt entities)**:
  - RU: «При передаче юридическими лицами, указанными в подпунктах 3) и 4) пункта 3 статьи 571 настоящего Кодекса, в пользование, доверительное
    управление или аренду части здания либо части сооружения земельный налог подлежит исчислению в зависимости от удельного веса площади переданных
    в пользование, доверительное управление или аренду части здания либо части сооружения в общей площади всех зданий, сооружений, находящихся на
    данном земельном участке.» -> `leasedShareBp` (0..10000).
* **ст. 585 п. 3 (legal entity acquiring housing-fund real estate — intra-Code conflict with art. 583(9)(1))**:
  - RU: «В случае приобретения юридическим лицом недвижимого имущества, находящегося в составе жилищного фонда, земельный налог подлежит исчислению
    по базовым ставкам налога на земли населенных пунктов, за исключением земель, занятых жилищным фондом, в том числе строениями и сооружениями
    при нем, установленным статьей 577 настоящего Кодекса.» (KK identical: Column 3 non-housing rates).
  - For corporate-owned condominium dwellings, default applies lex specialis art. 583(9)(1) (Column 4); setting `applyArt585_3 = true` applies
    art. 585(3) (Column 3). In both cases an `unsupported` diagnostic notes the intra-Code tension.
* **ст. 583 п. 2–3, ст. 584 п. 2 (partial-year ownership)**: proportional to actual months held (`monthsHeld`, 0..12, default 12).

## Provision Conditions Coverage
* Taxpayer owner status (`entity == "company"` vs `"household"`, plus `ownerType` override `"company"` / `"individualEntrepreneur"` / `"individual"`): **modelled**.
* Art. 583(9) chapeau exclusion for individual owning a dwelling/apartment: **modelled**.
* Art. 583(9)(1) non-individual dwelling share (Column 4) & art. 585(3) legal-entity housing-fund rule (Column 3 via `applyArt585_3`): **modelled** + `unsupported` notice.
* Art. 583(9)(2) non-residential condominium share (RU Column 3 vs KK Column 4 via `statuteLanguage` / `useKazakhText`): **modelled** + `unsupported` notice.
* Art. 583(9) proportional share in condominium common property (`condoShareBp` / `ownershipShareBp` or exact `unitAreaM2 / totalCondoUnitsAreaM2`): **modelled**.
* Art. 577 30-row settlement base-rate schedule (Cols 3 & 4, incl. regional/district cities): **modelled**.
* Art. 571(3)-(4) non-taxpayer entity exemptions & lease override, plus art. 585(2) proportional leased share (`leasedShareBp`): **input flag**.
* Art. 582(1)-(4) maslikhat ±50 % adjustment, coefficients 0 / 0.1, and lease disqualification: **input flag**.
* Art. 583(2)-(3), art. 584(2) partial-year ownership (`monthsHeld`): **input flag**.
* Art. 573(2) non-taxable land categories, art. 580-581 garages/parking/unused land surcharges, art. 584 advance payment instalments: **not modelled**.

## Inputs (all optional; read from `company` when `entity == "company"`, falling back to top level; read from top level when `entity == "household"`)
Note: does NOT read `company.landPlots` (handled by `Req37Land579`) so there is zero double-counting.
* `condoLandPlots` (or alias `condoUnits`) — Array of condominium land-share objects, each accepting:
  - `unitType` (String, default `"nonResidential"`): `"nonResidential"` / `"condoNonResidential"` / `"commercial"` / `"office"` (art. 583(9)(2)),
    or `"dwelling"` / `"condoDwelling"` / `"residential"` / `"apartment"` (art. 583(9)(1)).
  - `areaM2` (Int, m²): land plot area (either total condominium land plot area multiplied by share, or pre-apportioned share area with default 100 % share).
  - `condoShareBp` / `ownershipShareBp` (Int, default `10000`, clamped `0..10000`): owner's share in common property in basis points.
  - `unitAreaM2` & `totalCondoUnitsAreaM2` (Int, optional): when both > 0, replaces `condoShareBp` with exact `min(unitAreaM2, totalCondoUnitsAreaM2) / totalCondoUnitsAreaM2`.
  - `settlement` (String): key from art. 577 table (`"Almaty"`, `"Astana"`, `"Shymkent"`, ..., `"otherRegionCity"`, `"otherDistrictCity"`, `"Posyolok"`, `"Village"`).
  - `regionalCentre` (String): regional centre key when `settlement` is `"otherRegionCity"` or `"otherDistrictCity"`.
  - `ownerType` (String, optional): `"company"` / `"legalEntity"`, `"individualEntrepreneur"` / `"ie"` / `"ip"`, or `"individual"` / `"person"`.
    Defaults to `"company"` for `entity == "company"`, `"individual"` for `entity == "household"`.
  - `statuteLanguage` (String, default `"ru"`): `"ru"` (RU official text -> Col 3 for art. 583(9)(2)) or `"kk"` / `"kz"` / `"kaz"` (KK official text -> Col 4).
  - `useKazakhText` (Bool, default `false`): alias for `statuteLanguage = "kk"`.
  - `applyArt585_3` (Bool, default `false`): applies art. 585(3) Col 3 instead of art. 583(9)(1) Col 4 for legal-entity-owned dwellings.
  - `rateAdjustBp` (Int, default `10000`, clamped `[5000, 15000]`): art. 582(1) maslikhat adjustment.
  - `landTaxCoefficient` (String, default `""`): `"zero"` (0, art. 582(2)), `"tenth"` (0.1, art. 582(3)), or `""` (1.0).
  - `landCoefLeaseDisqualified` (Bool, default `false`): art. 582(4) lease disqualification of coefficient.
  - `landTaxExemptEntity` (String, default `""`): `"stateInstitution"`, `"publicSecondarySchool"`, `"peasantFarm"`, `"correctionalEnterprise"`, `"religiousAssociation"`.
  - `landLeasedOut` (Bool, default `false`): art. 571(4) full lease override for correctional/religious entities.
  - `leasedShareBp` (Int, optional, clamped `0..10000`): art. 585(2) partial leased building share for correctional/religious entities.
  - `monthsHeld` (Int, default `12`, clamped `0..12`): arts. 583(2)-(3), 584(2) months held in 2026.
* Top-level convenience keys (on `company` or root; synthesized into plots when > 0):
  - `condoNonResidentialAreaM2` (Int, m²), `condoDwellingAreaM2` (Int, m²), `condoLandAreaM2` (Int, m², using `condoUnitType` defaulting to `"nonResidential"`).
  - Defaults: `condoSettlement` / `landSettlement` / `settlement`, `condoRegionalCentre` / `landRegionalCentre` / `regionalCentre`,
    `condoShareBp` / `landOwnershipShareBp`, `condoUnitAreaM2`, `condoTotalUnitsAreaM2`, `condoOwnerType` / `ownerType`,
    `condoStatuteLanguage` / `landStatuteLanguage` / `statuteLanguage`, `useKazakhText`, `condoApplyArt585_3` / `applyArt585_3`,
    `condoRateAdjustBp` / `landRateAdjustBp`, `condoTaxCoefficient` / `landTaxCoefficient`,
    `condoCoefLeaseDisqualified` / `landCoefLeaseDisqualified`, `landTaxExemptEntity`, `landLeasedOut`, `leasedShareBp`,
    `condoMonthsHeld` / `landMonthsHeld`.
-/

namespace KzGlobal.Y2026.Req67CondoLand583
open TaxKernel TaxKernel.Global

def container (g : CanonGlobal) : Lean.Json :=
  if g.entity == .company then
    match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok j => j
    | .error _ => g.raw
  else g.raw

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def strOr (a b : Lean.Json) (ks : List String) : String :=
  match ks with
  | [] => ""
  | k :: rest =>
    let v1 := strField a k
    if v1 != "" then v1
    else
      let v2 := strField b k
      if v2 != "" then v2 else strOr a b rest

def intOr (a b : Lean.Json) (ks : List String) (d : Int) : Int :=
  match ks with
  | [] => d
  | k :: rest =>
    if has a k then intField a k d
    else if has b k then intField b k d
    else intOr a b rest d

def boolOr (a b : Lean.Json) (ks : List String) : Bool :=
  match ks with
  | [] => false
  | k :: rest =>
    if has a k then boolField a k
    else if has b k then boolField b k
    else boolOr a b rest

/-- ст. 577: settlement, tiyn per m² on non-housing settlement land (column 3) and housing-fund land (column 4). -/
def settlementRates : List (String × Int × Int) :=
  [("Almaty", 2895, 96), ("Shymkent", 917, 58), ("Astana", 1930, 96), ("Aktau", 965, 58), ("Aktobe", 675, 58),
   ("Atyrau", 820, 58), ("Zhezkazgan", 820, 58), ("Kokshetau", 579, 58), ("Karaganda", 965, 58), ("Konaev", 917, 58),
   ("Kostanay", 627, 58), ("Kyzylorda", 868, 58), ("Uralsk", 579, 58), ("UstKamenogorsk", 965, 58), ("Pavlodar", 965, 58),
   ("Petropavlovsk", 579, 58), ("Semey", 868, 58), ("Taldykorgan", 917, 58), ("Taraz", 917, 58), ("Turkestan", 779, 39),
   ("AlmatyRegionCity", 675, 39), ("AlmatyRegionDistrictCity", 579, 39), ("AkmolaRegionCity", 579, 39),
   ("AkmolaRegionDistrictCity", 502, 39), ("Posyolok", 96, 13), ("Village", 48, 9)]

/-- ст. 577 rate in ten-thousandths of a tenge per m² (column 4 when `col4`, else column 3). -/
def settlementRate (settlement regCentre : String) (col4 : Bool) : Option Int :=
  match List.lookup settlement settlementRates with
  | some (c3, c4) => some (100 * (if col4 then c4 else c3))
  | none =>
    if settlement == "otherRegionCity" || settlement == "otherDistrictCity" then
      (List.lookup regCentre settlementRates).map fun (c3, _) =>
        if col4 then 100 * (if settlement == "otherRegionCity" then 39 else 19)
        else c3 * (if settlement == "otherRegionCity" then 85 else 75)
    else none

def dwellingTypes : List String := ["dwelling", "condoDwelling", "residential", "apartment"]
def nonResidentialTypes : List String := ["nonResidential", "condoNonResidential", "commercial", "office", ""]

def isDwelling (j : Lean.Json) : Bool :=
  dwellingTypes.contains (TaxKernel.K.«unitType».str j)

def isNonResidential (j : Lean.Json) : Bool :=
  nonResidentialTypes.contains (TaxKernel.K.«unitType».str j)

def resolveOwnerType (entity : EntityKind) (ctx raw j : Lean.Json) : String :=
  let o :=
    let s := TaxKernel.K.«ownerType».str j
    if s != "" then s else strOr ctx raw ["condoOwnerType", "ownerType"]
  if o != "" then o
  else if entity == .company then "company" else "individual"

def isIndividualOwner (owner : String) : Bool :=
  owner == "individual" || owner == "person"

def isLegalEntityOwner (owner : String) : Bool :=
  owner == "company" || owner == "legalEntity" || owner == "corporate"

def useKazakhText (ctx raw j : Lean.Json) : Bool :=
  let pLang := TaxKernel.K.«statuteLanguage».str j
  let cLang := strOr ctx raw ["condoStatuteLanguage", "landStatuteLanguage", "statuteLanguage"]
  let lang := if pLang != "" then pLang else cLang
  if lang == "kk" || lang == "kz" || lang == "kaz" then true
  else if lang == "ru" || lang == "rus" then false
  else if TaxKernel.K.«useKazakhText».hasEntry j then TaxKernel.K.«useKazakhText».bool j
  else boolOr ctx raw ["useKazakhText"]

def useArt585_3 (ctx raw j : Lean.Json) : Bool :=
  if TaxKernel.K.«applyArt585_3».hasEntry j then TaxKernel.K.«applyArt585_3».bool j
  else boolOr ctx raw ["condoApplyArt585_3", "applyArt585_3"]

/-- ст. 582 п. 1: ±50 % maslikhat adjustment (`[5000, 15000]` bp). -/
def condoAdjBp (ctx raw j : Lean.Json) : Int :=
  let v :=
    if TaxKernel.K.«rateAdjustBp».hasEntry j then TaxKernel.K.«rateAdjustBp».int j 10000
    else intOr ctx raw ["condoRateAdjustBp", "landRateAdjustBp"] 10000
  max 5000 (min 15000 v)

/-- ст. 582 п. 2–4: coefficient 0 ("zero"), 0.1 ("tenth"), or 1.0; lost if lease-disqualified under п. 4. -/
def condoCoefTenths (ctx raw j : Lean.Json) : Int :=
  let disq :=
    if TaxKernel.K.«landCoefLeaseDisqualified».hasEntry j then TaxKernel.K.«landCoefLeaseDisqualified».bool j
    else boolOr ctx raw ["condoCoefLeaseDisqualified", "landCoefLeaseDisqualified"]
  if disq then 10
  else
    let c :=
      let p := TaxKernel.K.«landTaxCoefficient».str j
      if p != "" then p else strOr ctx raw ["condoTaxCoefficient", "landTaxCoefficient"]
    match c with
    | "zero" => 0
    | "tenth" => 1
    | _ => 10

/-- ст. 571 п. 3–4 and ст. 585 п. 2: taxable share in bp (0..10000). -/
def taxableShareBp (ctx raw j : Lean.Json) : Int :=
  let e :=
    let s := TaxKernel.K.«landTaxExemptEntity».str j
    if s != "" then s else strOr ctx raw ["landTaxExemptEntity"]
  if ["stateInstitution", "publicSecondarySchool", "peasantFarm"].contains e then 0
  else if ["correctionalEnterprise", "religiousAssociation"].contains e then
    if TaxKernel.K.«leasedShareBp».hasEntry j then max 0 (min 10000 (TaxKernel.K.«leasedShareBp».int j 0))
    else if TaxKernel.K.«leasedShareBp».hasEntry ctx then max 0 (min 10000 (TaxKernel.K.«leasedShareBp».int ctx 0))
    else if TaxKernel.K.«leasedShareBp».hasEntry raw then max 0 (min 10000 (TaxKernel.K.«leasedShareBp».int raw 0))
    else
      let leased :=
        if TaxKernel.K.«landLeasedOut».hasEntry j then TaxKernel.K.«landLeasedOut».bool j
        else boolOr ctx raw ["landLeasedOut"]
      if leased then 10000 else 0
  else 10000

/-- ст. 583 п. 9: owner's proportional share in condominium common property `(num, den)`. -/
def condoShareFrac (ctx raw j : Lean.Json) : Int × Int :=
  let u :=
    if TaxKernel.K.«unitAreaM2».hasEntry j then pos (TaxKernel.K.«unitAreaM2».int j)
    else pos (intOr ctx raw ["condoUnitAreaM2"] 0)
  let tot :=
    if TaxKernel.K.«totalCondoUnitsAreaM2».hasEntry j then pos (TaxKernel.K.«totalCondoUnitsAreaM2».int j)
    else pos (intOr ctx raw ["condoTotalUnitsAreaM2"] 0)
  if u > 0 && tot > 0 then (min u tot, tot)
  else
    let bp :=
      if TaxKernel.K.«condoShareBp».hasEntry j then TaxKernel.K.«condoShareBp».int j 10000
      else if TaxKernel.K.«ownershipShareBp».hasEntry j then TaxKernel.K.«ownershipShareBp».int j 10000
      else intOr ctx raw ["condoShareBp", "landOwnershipShareBp"] 10000
    (max 0 (min 10000 bp), 10000)

/-- ст. 583 п. 2–3, ст. 584 п. 2: months held in 2026 (`0..12`). -/
def condoMonths (ctx raw j : Lean.Json) : Int :=
  let m :=
    if TaxKernel.K.«monthsHeld».hasEntry j then TaxKernel.K.«monthsHeld».int j 12
    else intOr ctx raw ["condoMonthsHeld", "landMonthsHeld"] 12
  max 0 (min 12 m)

def topLevelCondoPlots (ctx raw : Lean.Json) : List Lean.Json :=
  let settlement := strOr ctx raw ["condoSettlement", "landSettlement", "settlement"]
  let regCentre := strOr ctx raw ["condoRegionalCentre", "landRegionalCentre", "regionalCentre"]
  let mkPlot (unitType : String) (area : Int) : Lean.Json :=
    Lean.Json.mkObj
      [ ("unitType", Lean.Json.str unitType),
        ("areaM2", Lean.Json.num area),
        ("settlement", Lean.Json.str settlement),
        ("regionalCentre", Lean.Json.str regCentre) ]
  let nonResArea := pos (intOr ctx raw ["condoNonResidentialAreaM2"] 0)
  let dwellArea := pos (intOr ctx raw ["condoDwellingAreaM2"] 0)
  let genArea := pos (intOr ctx raw ["condoLandAreaM2"] 0)
  let genType :=
    let t := strOr ctx raw ["condoUnitType"]
    if t != "" then t else "nonResidential"
  (if nonResArea > 0 then [mkPlot "nonResidential" nonResArea] else [])
  ++ (if dwellArea > 0 then [mkPlot "dwelling" dwellArea] else [])
  ++ (if genArea > 0 then [mkPlot genType genArea] else [])

def condoItems (g : CanonGlobal) : List Lean.Json :=
  let ctx := container g
  let arr1 :=
    if TaxKernel.K.«condoLandPlots».hasEntry ctx then (TaxKernel.K.«condoLandPlots».arr ctx).toList
    else if TaxKernel.K.«condoUnits».hasEntry ctx then (TaxKernel.K.«condoUnits».arr ctx).toList
    else if g.entity == .company && TaxKernel.K.«condoLandPlots».hasEntry g.raw then (TaxKernel.K.«condoLandPlots».arr g.raw).toList
    else if g.entity == .company && TaxKernel.K.«condoUnits».hasEntry g.raw then (TaxKernel.K.«condoUnits».arr g.raw).toList
    else []
  arr1 ++ topLevelCondoPlots ctx g.raw

/-- Compute condominium land tax (KZT) for one item, or `none` when unitType or settlement is unrecognised. -/
def condoTax (entity : EntityKind) (ctx raw j : Lean.Json) : Option Int :=
  let dwell := isDwelling j
  let nonRes := isNonResidential j
  if !dwell && !nonRes then none
  else
    let owner := resolveOwnerType entity ctx raw j
    if dwell && isIndividualOwner owner then some 0
    else
      let settlement :=
        let s := TaxKernel.K.«settlement».str j
        if s != "" then s else strOr ctx raw ["condoSettlement", "landSettlement", "settlement"]
      let regCentre :=
        let s := TaxKernel.K.«regionalCentre».str j
        if s != "" then s else strOr ctx raw ["condoRegionalCentre", "landRegionalCentre", "regionalCentre"]
      let kk := useKazakhText ctx raw j
      let col4 :=
        if dwell then !(isLegalEntityOwner owner && useArt585_3 ctx raw j)
        else kk
      (settlementRate settlement regCentre col4).map fun rateTenThousandths =>
        let a := pos (TaxKernel.K.«areaM2».int j)
        let adj := condoAdjBp ctx raw j
        let coef := condoCoefTenths ctx raw j
        let (sNum, sDen) := condoShareFrac ctx raw j
        let months := condoMonths ctx raw j
        let taxBp := taxableShareBp ctx raw j
        if a == 0 || coef == 0 || sNum == 0 || months == 0 || taxBp == 0 then 0
        else
          divR .halfUp
            (rateTenThousandths * a * adj * coef * sNum * months * taxBp)
            (10000 * 10000 * 10 * sDen * 12 * 10000)

def condoStatute (entity : EntityKind) (ctx raw j : Lean.Json) : String :=
  let owner := resolveOwnerType entity ctx raw j
  if isDwelling j then
    if isIndividualOwner owner then
      "Налоговый кодекс РК от 18.07.2025 № 214-VIII ст. 583 п. 9 (физическое лицо – собственник квартиры/жилища исключено из обложения)"
    else if isLegalEntityOwner owner && useArt585_3 ctx raw j then
      "Налоговый кодекс РК от 18.07.2025 № 214-VIII ст. 585 п. 3, ст. 577 графа 3 (жилище юридического лица по ставкам нежилищного фонда; ср. ст. 583 п. 9 подп. 1 — графа 4)"
    else
      "Налоговый кодекс РК от 18.07.2025 № 214-VIII ст. 583 п. 9 подп. 1, ст. 577 графа 4 (доля нефизического лица – собственника жилища в кондоминиуме; ст. 582)"
  else if useKazakhText ctx raw j then
    "ҚР Салық кодексі 18.07.2025 № 214-VIII 583-б. 9-т. 2) тармақшасы, 577-б. кестесінің 4-бағаны (қазақша ресми мәтін: кондоминиумдағы тұрғын емес үй-жай үлесі; орысша мәтінде 3-баған көрсетілген)"
  else
    "Налоговый кодекс РК от 18.07.2025 № 214-VIII ст. 583 п. 9 подп. 2, ст. 577 графа 3 (русский официальный текст: доля собственника нежилого помещения в кондоминиуме; в казахском тексте указана графа 4)"

def condoCharges (g : CanonGlobal) : List Charge :=
  let ctx := container g
  (condoItems g).zipIdx.filterMap fun (j, i) =>
    (condoTax g.entity ctx g.raw j).map fun t =>
      let uType := let s := TaxKernel.K.«unitType».str j; if s != "" then s else "nonResidential"
      let (sNum, sDen) := condoShareFrac ctx g.raw j
      let effBase := divR .halfUp (pos (TaxKernel.K.«areaM2».int j) * sNum) sDen
      flatCharge .propertyRecurrent "Земельный налог (доля в кондоминиуме)" t
        (event := s!"condo land share {i + 1} ({uType})")
        (level := .local) (base := effBase)
        (statute := condoStatute g.entity ctx g.raw j)

def family : Family :=
  { name := "4100 земельный налог на долю в кондоминиуме (2026)", covers := [],
    run := fun _ g _ => condoCharges g }

def unsupported (g : CanonGlobal) : List String :=
  let ctx := container g
  let items := condoItems g
  let unknownNotes :=
    (items.filter (fun j => (condoTax g.entity ctx g.raw j).isNone)).map fun j =>
      s!"4100 земельный налог (кондоминиум): unitType {TaxKernel.K.«unitType».str j} / settlement {TaxKernel.K.«settlement».str j} not recognised in ст. 577 / ст. 583 п. 9"
  let bilingualNotes :=
    (items.filter (fun j => isNonResidential j && (condoTax g.entity ctx g.raw j).isSome)).map fun j =>
      if useKazakhText ctx g.raw j then
        "4100 земельный налог (кондоминиум): ст. 583 п. 9 подп. 2 applied under the Kazakh official text (art. 577 col. 4 housing-fund rate for non-residential condominium shares); the Russian official text cites art. 577 col. 3 (non-housing settlement rate)"
      else
        "4100 земельный налог (кондоминиум): ст. 583 п. 9 подп. 2 applied under the Russian official text (art. 577 col. 3 non-housing settlement rate for non-residential condominium shares); the Kazakh official text cites art. 577 col. 4 (housing-fund rate)"
  let conflict585Notes :=
    (items.filter (fun j =>
      isDwelling j && isLegalEntityOwner (resolveOwnerType g.entity ctx g.raw j) &&
      (condoTax g.entity ctx g.raw j).isSome)).map fun j =>
      if useArt585_3 ctx g.raw j then
        "4100 земельный налог (кондоминиум): art. 585(3) (art. 577 col. 3 non-housing rate) applied to legal-entity condominium dwelling; lex specialis art. 583(9)(1) cites art. 577 col. 4"
      else
        "4100 земельный налог (кондоминиум): art. 583(9)(1) (art. 577 col. 4 housing-fund rate) applied to legal-entity condominium dwelling; art. 585(3) prescribes art. 577 col. 3 when a legal entity acquires housing-fund property"
  unknownNotes ++ bilingualNotes ++ conflict585Notes

/-! ## Hand-checked statute guards -/

-- 1. Art. 583(9)(2) bilingual discrepancy on 20 000 m² corporate non-residential condo land share in Almaty:
--    RU (col. 3, 28.95 KZT/m²): 28.95 * 20 000 = 579 000 KZT
--    KK (col. 4,  0.96 KZT/m²):  0.96 * 20 000 =  19 200 KZT  (delta = 559 800 KZT ≈ $1 077/yr)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 20000)]) == some 579000
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 20000), ("statuteLanguage", "kk")]) == some 19200

-- 2. Proportional share in condominium common property (20 % = 2 000 bp of 100 000 m² plot in Almaty = 20 000 m²):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 100000), ("condoShareBp", 2000)]) == some 579000

-- 3. Exact floor-area ratio (300 m² / 1 200 m² = 25 % of 10 000 m² = 2 500 m²) in Astana (19.30 vs 0.96):
--    RU: 19.30 * 2 500 = 48 250 KZT; KK: 0.96 * 2 500 = 2 400 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Astana"), ("areaM2", 10000),
    ("unitAreaM2", 300), ("totalCondoUnitsAreaM2", 1200)]) == some 48250
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Astana"), ("areaM2", 10000),
    ("unitAreaM2", 300), ("totalCondoUnitsAreaM2", 1200), ("useKazakhText", true)]) == some 2400

-- 4. Art. 583(9)(1) corporate dwelling (col. 4) vs art. 585(3) override (col. 3) in Almaty (20 000 m²):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "dwelling"), ("settlement", "Almaty"), ("areaM2", 20000)]) == some 19200
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "dwelling"), ("settlement", "Almaty"), ("areaM2", 20000), ("applyArt585_3", true)]) == some 579000

-- 5. Art. 583(9) chapeau: individual owning a dwelling is exempt (0); individual owning non-residential unit is taxed:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .household (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "dwelling"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 0
#guard condoTax .household (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 28950
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .household (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 1000), ("statuteLanguage", "kk")]) == some 960

-- 6. Regional city (85 % of Kostanay 6.27 = 5.3295 KZT/m² col. 3; 0.39 KZT/m² col. 4) on 1 000 m²:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "otherRegionCity"), ("regionalCentre", "Kostanay"), ("areaM2", 1000)]) == some 5330
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "otherRegionCity"), ("regionalCentre", "Kostanay"), ("areaM2", 1000), ("statuteLanguage", "kk")]) == some 390

-- 7. Art. 582(1) maslikhat ±50 % + arts. 583(2)-(3)/584(2) partial year (6 months):
--    Almaty 20 000 m² * 28.95 * 1.50 * 6/12 = 434 250 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 20000),
    ("rateAdjustBp", 15000), ("monthsHeld", 6)]) == some 434250

-- 8. Art. 582(2)-(4) coefficient 0.1 and lease disqualification:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 20000),
    ("landTaxCoefficient", "tenth")]) == some 57900
#guard condoTax .company (Lean.Json.mkObj []) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 20000),
    ("landTaxCoefficient", "tenth"), ("landCoefLeaseDisqualified", true)]) == some 579000

-- 9. Art. 571(3)-(4) and art. 585(2) religious association partial lease (40 % of 1 000 m² in Almaty = 11 580 KZT):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard condoTax .company (Lean.Json.mkObj [("landTaxExemptEntity", "religiousAssociation")]) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 1000)]) == some 0
#guard condoTax .company (Lean.Json.mkObj [("landTaxExemptEntity", "religiousAssociation")]) (Lean.Json.mkObj [])
  (Lean.Json.mkObj [("unitType", "nonResidential"), ("settlement", "Almaty"), ("areaM2", 1000), ("leasedShareBp", 4000)]) == some 11580

end KzGlobal.Y2026.Req67CondoLand583

-- B6 statute tests: begin (ten-thousandths of a tenge per m², 2026; expected values from the anchored ст. 577 table (KzGlobal/Anchors.lean); not the model's output)
/- ст. 577: Астана 19,30 / 0,96; Шымкент 9,17 / 0,58; Поселки 0,96 / 0,13; row 27: other cities of oblast significance
   85 % of the oblast centre (Караганда 9,65 x 85 % = 8,2025), 0,39 on housing. -/
-- provenance: statute (Налоговый кодекс 2025 ст. 577 rows 2, 3, 9, 27, 29, via anchor anchor_KzGlobal_Y2026_Req67CondoLand583_settlementRates)
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "Astana" "" false == some 193000
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "Astana" "" true == some 9600
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "Shymkent" "" true == some 5800
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "Posyolok" "" false == some 9600
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "otherRegionCity" "Karaganda" false == some 82025
#guard KzGlobal.Y2026.Req67CondoLand583.settlementRate "otherRegionCity" "Karaganda" true == some 3900
-- B6 statute tests: end

import FrGlobal.Other
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# FR 2026: CIBS Chapter 471 — Taxes sur les produits de l'industrie et de l'artisanat & art. A. 471 exclusions

## Official 2026 source (held consolidated Légifrance code)
- Code des impositions sur les biens et services (CIBS), Livre IV, Titre VII, Chapitre Ier
  (`L. 471-1` à `L. 471-58`, `D. 471-4` à `D. 471-109`, `A. 471-1` à `A. 471-105`),
  Légifrance consolidated text (`https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000044595989/`),
  held copy `global/gitlaw/text/france-law/codes/code-des-impositions-sur-les-biens-et-services/@HEAD.txt`,
  SHA-256 `6fec66a4d2190e08863b516f6b427c0f33fe1579dace2a2874d5a2d2d1b8847e`.
- Year in force: **2026**. `L. 471-39` is in force since 1 July 2025 (Loi n° 2025-127 art. 75 I 45°).
  `L. 471-45-1` (Ordonnance n° 2026-671 art. 17) enters into force on 1 January 2027 and does not apply in 2026.
- Rounding: CGI art. 1724 (nearest euro, half-up via `divR .halfUp`).

## Verbatim statutory provisions (2026)
- `L. 471-37`: « Le montant de la taxe à laquelle sont soumis les biens de chacune des catégories mentionnées à
  l'article L. 471-2 est égal au produit du taux mentionné à l'article L. 471-38 propre à cette catégorie par la
  valeur des opérations taxables déterminée dans les conditions prévues à l'article L. 471-39. Toutefois, pour les
  biens des industries des corps gras au sens de l'article L. 471-19, il est égal au produit du tarif mentionné à
  l'article L. 471-38 par la masse de ces biens, exprimée en tonnes. »
- `L. 471-39 1°`: « Pour les livraisons de biens taxables et prestations de services, au prix de ces opérations,
  hors taxe sur la valeur ajoutée, tel qu'il est retenu pour déterminer le chiffre d'affaires de l'entreprise ».
- `L. 471-18`: « Les biens des industries mécaniques s'entendent des biens manufacturés, déterminés par arrêté du
  ministre chargé de l'économie, dont les propriétés techniques et mécaniques constituent l'une des caractéristiques
  essentielles, indépendamment de leur usage ou de leur destination, à l'exception des biens des industries de la
  soudure au sens de l'article L. 471-15, des industries aérauliques et thermiques au sens de l'article L. 471-16 et
  des industries de la construction métallique au sens de l'article L. 471-17. »
- Rates (2026):
  - `A. 471-9` (horlogerie): « 0,19 % »
  - `A. 471-16` (cuir): « 0,145 % »
  - `A. 471-23` (habillement): « 0,0675 % »; `L. 471-40` retail deliveries: « le montant de la taxe est minoré de 40 % »
  - `A. 471-30` (ameublement): « 0,18 % »; `L. 471-41` carpentry/joinery option: base « minoré de 60 % », wood rate if salaried headcount « inférieur à cinquante »
  - `A. 471-38` (bois): « 0,09 % »; `L. 471-41` option: base « minoré de 60 % »
  - `A. 471-43` (béton): « 0,33 % »
  - `A. 471-50` (terre cuite): « 0,38 % »
  - `A. 471-54` (roches): « 0,2 % »; `L. 471-42` + `A. 471-55`: « Sont exonérées » for listed heritage-monument maintenance (non-slate)
  - `A. 471-58` (papier): « 0,04 % »
  - `L. 471-43` & `A. 471-66` (plasturgie et composites): « Jusqu'à 100 [M€] : 0,033 % ; De 100 à 200 : 0,013 % ; A partir de 200 : 0,007 % »
  - `A. 471-76` (fonderie): « 0,1 % »
  - `A. 471-82` (soudure): « 0,09 % »; `L. 471-44` non-import with metallurgical inputs >= 50 % of value: « minoré de 40 % »
  - `A. 471-87` (aérauliques et thermiques): « 0,135 % »
  - `A. 471-92` (construction métallique): « 0,28 % »
  - `A. 471-99` (mécanique): « 0,09 % »; `L. 471-45` non-import salaried headcount « inférieur à onze »: « sont exonérées »; `L. 471-44`: « minoré de 40 % »
  - `A. 471-105` (corps gras): « 0,35 euro par tonne »
- `L. 471-53` non-collection thresholds (non-imports only): « 20 € sur une année civile » (horlogerie, cuir,
  habillement, ameublement-bois, corps gras), « 75 € sur une année civile » (béton/terre cuite/roches),
  « 40 € sur un semestre civil » (papier, plasturgie, soudure/aéraulique/construction métallique/mécanique),
  « 500 € sur un semestre civil » (fonderie).
- Enacted cross-reference discrepancies in `A. 471-96` exclusion clauses:
  1. CPF `25.29.11(p)`, `25.29.12(p)`: « A l'exception des biens des industries de la construction métallique mentionnés à l'article A. 471-89 » (nonexistent; `A. 471-90` lists construction métallique goods).
  2. CPF `25.93.11(p)`, `25.93.12(p)`, `25.93.14`, `25.93.16`, `25.93.17`, `25.93.18`: « biens des industries de la soudure mentionnés à l'article A. 471-79 » (welding definition; `A. 471-80` lists soudure goods).
  3. CPF `27.51.11(p)`: « A l'exception des biens des industries aérauliques et thermiques mentionnés à l'article A. 471-84 » (nonexistent; `A. 471-85` lists aérauliques et thermiques goods).
  4. CPF `27.52.11(p)`, `27.52.12(p)`, `27.52.14(p)`, `27.52.20(p)`: « à l'exception des biens des industries aérauliques et thermiques mentionnés à l'article A. 471-84 » (nonexistent; intended `A. 471-85`).
  5. CPF `28.11.11` à `28.99.52 (partiel)`: « biens des industries de la soudure mentionnés à l'article A. 47180 » (missing hyphen; intended `A. 471-80`).
  6. CPF `30.11.40(p)`: « A l'exception des biens de la construction métallique mentionnés à l'article A. 471-5 » (declaration deadline article; intended `A. 471-90`).
  7. CPF `30.11.50(p)`: « A l'exception des biens de la construction métallique mentionnés à l'article A. 471-85 » (aérauliques et thermiques goods; intended `A. 471-90`).

## Conditions audit
- Taxable entity (company, 2026): modelled (`g.entity == .company && g.year == 2026`).
- Sector classification (`L. 471-2`, `A. 471-*`): input flag (`cibs471Sector`, optional `cibs471Cpf`).
- Taxable base (`L. 471-39`): modelled (`cibs471Base`, defaulting to `company.revenue` / `company.turnover`; `cibs471Tonnes` for `corps_gras`).
- Statutory `L. 471-18` vs literal `A. 471-96` exclusion scope: modelled via `cibs471Cpf`, `cibs471ExcludedByOtherSector`, `cibs471Excluded`, `cibs471ApplyLiteralA471`.
- Sectoral reliefs/exemptions (`L. 471-40`, `L. 471-41`, `L. 471-42`, `L. 471-43`, `L. 471-44`, `L. 471-45`): modelled via input flags.
- Non-collection thresholds (`L. 471-53`): modelled (`cibs471Import`, `cibs471Periods`).
- Territoriality (`L. 471-20` à `L. 471-31`), exports exemption (`L. 471-25`), and customs statistical valuation for imports (`L. 471-39 2°`): input-assumed (supply taxable domestic or import base in `cibs471Base`).

## Input keys (read from `company`, falling back to top-level JSON)
- `cibs471Sector` (String): one of `horlogerie`, `cuir`, `habillement`, `ameublement`, `bois`, `beton`, `terre_cuite`,
  `roches`, `papier`, `plasturgie`, `fonderie`, `soudure`, `aeraulique`, `construction_metallique`, `mecanique`, `corps_gras`.
- `cibs471Base` (Int, EUR, optional): taxable turnover excl. VAT (`L. 471-39`); defaults to `company.revenue` (or `company.turnover`).
- `cibs471Tonnes` (Int, tonnes, optional): taxable mass for `corps_gras` (`L. 471-37` al. 2, `A. 471-105`).
- `cibs471Cpf` (String, optional): CPF rev. 2.1 code (e.g. `"25.29.11"`, `"30.11.40"`, `"30.11.50"`, `"27.51.11"`, `"27.52.11"`, `"25.93.11"`, `"28.29.22"`).
- `cibs471ExcludedByOtherSector` (String, optional): overlapping excluded sector (`fonderie`, `soudure`, `aeraulique`, `construction_metallique`).
- `cibs471Excluded` (Bool, default `false`): boolean indicator that the good falls within a statutory `L. 471-18` / `A. 471-96` exclusion.
- `cibs471ApplyLiteralA471` (Bool, default `false`): `false` applies the statutory `L. 471-18` exclusion; `true` applies the enacted literal cross-references of `A. 471-96` on the 7 affected CPF groups.
- `cibs471Import` (Bool, default `false`): whether operations are imports (excluded from `L. 471-44`, `L. 471-45`, `L. 471-53`).
- `cibs471Employees` (Int, default `-1` = unspecified): salaried headcount under CSS `L. 130-1` for `L. 471-45` (`< 11`) and `L. 471-41` (`< 50`).
- `cibs471Retail` (Bool, default `false`): retail delivery flag for `habillement` (`L. 471-40`, `-40 %`).
- `cibs471WoodInstallOption` (Bool, default `false`): wood/carpentry installation option for `ameublement`/`bois` (`L. 471-41`, `-60 %` base).
- `cibs471HeritageMonument` (Bool, default `false`): heritage-monument maintenance exemption for `roches` (`L. 471-42`, `A. 471-55`).
- `cibs471MetalSharePct` (Int, default `0`): metallurgical-input value share (0–100) for `L. 471-44` (`>= 50` -> `-40 %` on non-import `soudure`/`mecanique`).
- `cibs471Periods` (Int, default `0` = automatic: `1` for annual sectors, `2` for semestrial sectors): number of `L. 471-53` reporting periods in the year.
-/

namespace FrGlobal.Y2026.Req49Cibs471
open TaxKernel TaxKernel.Global

inductive Sector where
  | horlogerie
  | cuir
  | habillement
  | ameublement
  | bois
  | beton
  | terreCuite
  | roches
  | papier
  | plasturgie
  | fonderie
  | soudure
  | aeraulique
  | constructionMetallique
  | mecanique
  | corpsGras
  deriving BEq, Repr

private def trimStr (s : String) : String :=
  let cs := (s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace
  String.ofList cs.reverse

def parseSector (s : String) : Option Sector :=
  match (trimStr s).toLower with
  | "horlogerie" => some .horlogerie
  | "cuir" => some .cuir
  | "habillement" => some .habillement
  | "ameublement" => some .ameublement
  | "bois" => some .bois
  | "beton" => some .beton
  | "terre_cuite" => some .terreCuite
  | "roches" => some .roches
  | "papier" => some .papier
  | "plasturgie" => some .plasturgie
  | "fonderie" => some .fonderie
  | "soudure" => some .soudure
  | "aeraulique" => some .aeraulique
  | "construction_metallique" => some .constructionMetallique
  | "mecanique" => some .mecanique
  | "corps_gras" => some .corpsGras
  | _ => none

def sectorLabel : Sector -> String
  | .horlogerie => "Taxe CIBS 471 — horlogerie, bijouterie-joaillerie, orfèvrerie et arts de la table"
  | .cuir => "Taxe CIBS 471 — cuir, chaussure et maroquinerie"
  | .habillement => "Taxe CIBS 471 — habillement"
  | .ameublement => "Taxe CIBS 471 — ameublement"
  | .bois => "Taxe CIBS 471 — bois"
  | .beton => "Taxe CIBS 471 — béton"
  | .terreCuite => "Taxe CIBS 471 — matériaux de construction en terre cuite"
  | .roches => "Taxe CIBS 471 — roches ornementales et de construction"
  | .papier => "Taxe CIBS 471 — papier"
  | .plasturgie => "Taxe CIBS 471 — plasturgie et composites"
  | .fonderie => "Taxe CIBS 471 — fonderie"
  | .soudure => "Taxe CIBS 471 — soudure"
  | .aeraulique => "Taxe CIBS 471 — industries aérauliques et thermiques"
  | .constructionMetallique => "Taxe CIBS 471 — construction métallique"
  | .mecanique => "Taxe CIBS 471 — industries mécaniques"
  | .corpsGras => "Taxe CIBS 471 — corps gras"

def sectorStatute : Sector -> String
  | .horlogerie => "CIBS L. 471-4, L. 471-37 à L. 471-39, L. 471-53, A. 471-8, A. 471-9 (0,19 %)"
  | .cuir => "CIBS L. 471-5, L. 471-37 à L. 471-39, L. 471-53, A. 471-15, A. 471-16 (0,145 %)"
  | .habillement => "CIBS L. 471-6, L. 471-37 à L. 471-40, L. 471-53, A. 471-21 à A. 471-23 (0,0675 %)"
  | .ameublement => "CIBS L. 471-7, L. 471-37 à L. 471-39, L. 471-41, L. 471-53, A. 471-28 à A. 471-30 (0,18 %)"
  | .bois => "CIBS L. 471-8, L. 471-37 à L. 471-39, L. 471-41, L. 471-53, A. 471-36 à A. 471-38 (0,09 %)"
  | .beton => "CIBS L. 471-9, L. 471-37 à L. 471-39, L. 471-53, A. 471-41 à A. 471-43 (0,33 %)"
  | .terreCuite => "CIBS L. 471-10, L. 471-37 à L. 471-39, L. 471-53, A. 471-49, A. 471-50 (0,38 %)"
  | .roches => "CIBS L. 471-11, L. 471-37 à L. 471-39, L. 471-42, L. 471-53, A. 471-53 à A. 471-55 (0,20 %)"
  | .papier => "CIBS L. 471-12, L. 471-37 à L. 471-39, L. 471-53, A. 471-58 (0,04 %)"
  | .plasturgie => "CIBS L. 471-13, L. 471-37 à L. 471-39, L. 471-43, L. 471-53, A. 471-64 à A. 471-66 (0,033 % / 0,013 % / 0,007 %)"
  | .fonderie => "CIBS L. 471-14, L. 471-37 à L. 471-39, L. 471-53, A. 471-73 à A. 471-76 (0,10 %)"
  | .soudure => "CIBS L. 471-15, L. 471-37 à L. 471-39, L. 471-44, L. 471-53, A. 471-80 à A. 471-82 (0,09 %)"
  | .aeraulique => "CIBS L. 471-16, L. 471-37 à L. 471-39, L. 471-53, A. 471-85 à A. 471-87 (0,135 %)"
  | .constructionMetallique => "CIBS L. 471-17, L. 471-37 à L. 471-39, L. 471-53, A. 471-90 à A. 471-92 (0,28 %)"
  | .mecanique => "CIBS L. 471-18, L. 471-37 à L. 471-39, L. 471-44, L. 471-45, L. 471-53, A. 471-96 à A. 471-99 (0,09 %)"
  | .corpsGras => "CIBS L. 471-19, L. 471-37 à L. 471-38, L. 471-53, A. 471-105 (0,35 €/tonne)"

/-- Normalize a CPF rev. 2.1 code by stripping whitespace and trailing `(p)` markers. -/
def normCpf (cpf : String) : String :=
  let s := trimStr cpf
  if s.endsWith "(p)" then
    let cs := s.toList
    trimStr (String.ofList (cs.take (cs.length - 3)))
  else s

/--
For the 7 CPF groups in CIBS art. A. 471-96 whose enacted exclusion clause carries a mismatched
article cross-reference (`A. 471-89`, `A. 471-79`, `A. 471-84`, `A. 47180`, `A. 471-5`, `A. 471-85`
in place of `A. 471-90`/`A. 471-85`/`A. 471-80`), returns the overlapping sector intended by `L. 471-18`.
-/
def a47196RefMismatchTarget (cpf : String) : Option Sector :=
  let c := normCpf cpf
  if ["25.29.11", "25.29.12", "30.11.40", "30.11.50"].contains c then
    some .constructionMetallique
  else if ["27.51.11", "27.52.11", "27.52.12", "27.52.14", "27.52.20"].contains c then
    some .aeraulique
  else if ["25.93.11", "25.93.12", "25.93.14", "25.93.16", "25.93.17", "25.93.18"].contains c then
    some .soudure
  else if c.startsWith "28." then
    some .soudure
  else
    none

/-- Citation describing the enacted cross-reference discrepancy in CIBS art. A. 471-96 for a CPF code. -/
def a47196RefMismatchNote (cpf : String) : String :=
  let c := normCpf cpf
  if c == "25.29.11" || c == "25.29.12" then
    "CIBS A. 471-96 cites nonexistent A. 471-89 instead of A. 471-90 (construction métallique)"
  else if c == "30.11.40" then
    "CIBS A. 471-96 cites A. 471-5 (filing schedule) instead of A. 471-90 (construction métallique)"
  else if c == "30.11.50" then
    "CIBS A. 471-96 cites A. 471-85 (aéraulique) instead of A. 471-90 (construction métallique)"
  else if c == "27.51.11" || ["27.52.11", "27.52.12", "27.52.14", "27.52.20"].contains c then
    "CIBS A. 471-96 cites nonexistent A. 471-84 instead of A. 471-85 (aéraulique)"
  else if ["25.93.11", "25.93.12", "25.93.14", "25.93.16", "25.93.17", "25.93.18"].contains c then
    "CIBS A. 471-96 cites A. 471-79 (definition) instead of A. 471-80 (soudure)"
  else if c.startsWith "28." then
    "CIBS A. 471-96 cites 'A. 47180' (missing hyphen) instead of A. 471-80 (soudure)"
  else
    ""

/-- Rate per 1,000,000 (parts per million) for flat-rate ad-valorem sectors under CIBS art. A. 471-*. -/
def flatRatePpm : Sector -> Int
  | .horlogerie => 1900            -- A. 471-9:  0,19 %
  | .cuir => 1450                  -- A. 471-16: 0,145 %
  | .habillement => 675            -- A. 471-23: 0,0675 %
  | .ameublement => 1800           -- A. 471-30: 0,18 %
  | .bois => 900                   -- A. 471-38: 0,09 %
  | .beton => 3300                 -- A. 471-43: 0,33 %
  | .terreCuite => 3800            -- A. 471-50: 0,38 %
  | .roches => 2000                -- A. 471-54: 0,20 %
  | .papier => 400                 -- A. 471-58: 0,04 %
  | .plasturgie => 0               -- progressive in `plasturgieGross`
  | .fonderie => 1000              -- A. 471-76: 0,10 %
  | .soudure => 900                -- A. 471-82: 0,09 %
  | .aeraulique => 1350            -- A. 471-87: 0,135 %
  | .constructionMetallique => 2800 -- A. 471-92: 0,28 %
  | .mecanique => 900              -- A. 471-99: 0,09 %
  | .corpsGras => 0                -- specific rate 0,35 €/tonne (A. 471-105)

/-- Progressive calculation for plasturgie et composites (CIBS L. 471-43, A. 471-66). -/
def plasturgieGross (base : Int) : Int :=
  if base ≤ 0 then 0 else
  let t1 := min base 100000000
  let t2 := min (max (base - 100000000) 0) 100000000
  let t3 := max (base - 200000000) 0
  divR .halfUp (t1 * 330 + t2 * 130 + t3 * 70) 1000000

/-- Non-collection threshold per reporting period (EUR) and default periods/year (CIBS L. 471-53). -/
def thresholdPerPeriod (s : Sector) : Int × Int :=
  match s with
  | .horlogerie | .cuir | .habillement | .ameublement | .bois | .corpsGras => (20, 1)
  | .beton | .terreCuite | .roches => (75, 1)
  | .papier | .plasturgie | .soudure | .aeraulique | .constructionMetallique | .mecanique => (40, 2)
  | .fonderie => (500, 2)

structure Cibs471Input where
  sector : Sector
  base : Int
  tonnes : Int := 0
  cpf : String := ""
  excludedBy : Option Sector := none
  excludedFlag : Bool := false
  applyLiteralA471 : Bool := false
  isImport : Bool := false
  employees : Int := -1
  isRetail : Bool := false
  woodInstallOption : Bool := false
  heritageMonument : Bool := false
  metalSharePct : Int := 0
  periods : Int := 0
  deriving Repr

/-- Whether `L. 471-18` / `A. 471-96` excludes the operation from `mecanique`. -/
def isExcludedFromMecanique (inp : Cibs471Input) : Bool :=
  let statutoryOverlap :=
    match inp.excludedBy with
    | some .soudure | some .aeraulique | some .constructionMetallique | some .fonderie => true
    | _ => inp.excludedFlag
  if !statutoryOverlap then false
  else if !inp.applyLiteralA471 then
    -- Statutory reading under CIBS L. 471-18: overlapping goods are excluded from mécanique.
    true
  else
    -- Literal reading of CIBS A. 471-96: mismatched article cross-references fail to exclude the affected CPF goods.
    match a47196RefMismatchTarget inp.cpf, inp.excludedBy with
    | some target, some other => !(target == other)
    | some _, none => !inp.excludedFlag
    | none, _ => true

/-- Compute CIBS Chapter 471 tax due (EUR) for a single sector under 2026 law. -/
def sectorDue (inp : Cibs471Input) : Int :=
  match inp.sector with
  | .corpsGras =>
    if inp.tonnes ≤ 0 then 0 else
    let gross := divR .halfUp (inp.tonnes * 35) 100
    let (thr, defP) := thresholdPerPeriod .corpsGras
    let p := if inp.periods > 0 then inp.periods else defP
    if !inp.isImport && gross ≤ thr * p then 0 else gross
  | s =>
    if inp.base ≤ 0 then 0
    else if s == .roches && inp.heritageMonument then 0
    else if s == .mecanique && isExcludedFromMecanique inp then 0
    else if s == .mecanique && !inp.isImport && 0 ≤ inp.employees && inp.employees < 11 then 0
    else
      let effBase :=
        if (s == .ameublement || s == .bois) && inp.woodInstallOption then
          divR .halfUp (inp.base * 40) 100
        else inp.base
      let rawTax :=
        if s == .plasturgie then plasturgieGross effBase
        else if s == .ameublement && inp.woodInstallOption && 0 ≤ inp.employees && inp.employees < 50 then
          divR .halfUp (effBase * flatRatePpm .bois) 1000000
        else
          divR .halfUp (effBase * flatRatePpm s) 1000000
      let afterReduction :=
        if s == .habillement && inp.isRetail then
          divR .halfUp (rawTax * 60) 100
        else if (s == .soudure || s == .mecanique) && !inp.isImport && inp.metalSharePct ≥ 50 then
          divR .halfUp (rawTax * 60) 100
        else rawTax
      let (thr, defP) := thresholdPerPeriod s
      let p := if inp.periods > 0 then inp.periods else defP
      if !inp.isImport && afterReduction ≤ thr * p then 0 else afterReduction

/--
Compute all CIBS Chapter 471 charges for a 2026 input record.
When `applyLiteralA471` is `true` on an overlapping primary sector (`construction_metallique`,
`aeraulique`, `soudure`) whose CPF code carries a mismatched exclusion cross-reference in `A. 471-96`,
the non-excluded `mecanique` levy (0,09 %, subject to `L. 471-44`, `L. 471-45`, `L. 471-53`) is emitted
alongside the primary sector levy; when `applyLiteralA471` is `false` (statutory `L. 471-18`), only the
primary sector levy applies.
-/
def computeCharges (inp : Cibs471Input) : List Charge :=
  let primaryDue := sectorDue inp
  let primaryBase := if inp.sector == .corpsGras then inp.tonnes else inp.base
  let primaryNote :=
    if inp.sector == .mecanique && inp.applyLiteralA471 && a47196RefMismatchTarget inp.cpf != none then
      sectorStatute .mecanique ++ "; " ++ a47196RefMismatchNote inp.cpf
    else sectorStatute inp.sector
  let primaryList :=
    if primaryDue ≤ 0 then []
    else [flatCharge .excise (sectorLabel inp.sector) primaryDue (base := primaryBase) (statute := primaryNote)]
  let literalOverlapList :=
    if inp.applyLiteralA471 && inp.sector != .mecanique && a47196RefMismatchTarget inp.cpf == some inp.sector then
      let mecInp : Cibs471Input :=
        { inp with sector := .mecanique, excludedBy := some inp.sector, excludedFlag := true }
      let mecDue := sectorDue mecInp
      if mecDue ≤ 0 then []
      else
        [flatCharge .excise (sectorLabel .mecanique) mecDue (base := inp.base)
          (statute := sectorStatute .mecanique ++ "; " ++ a47196RefMismatchNote inp.cpf)]
    else []
  primaryList ++ literalOverlapList

private def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def strField2 (co raw : Lean.Json) (k : String) : String :=
  if hasKey co k then (co.getObjValD k).getStr?.toOption.getD ""
  else (raw.getObjValD k).getStr?.toOption.getD ""

private def intField2 (co raw : Lean.Json) (k : String) (dflt : Int := 0) : Int :=
  if hasKey co k then intField co k dflt
  else if hasKey raw k then intField raw k dflt
  else dflt

private def boolField2 (co raw : Lean.Json) (k : String) (dflt : Bool := false) : Bool :=
  if hasKey co k then boolField co k dflt
  else if hasKey raw k then boolField raw k dflt
  else dflt

def family : Family :=
  { name := "5121 Taxes sur les produits de l'industrie et de l'artisanat (CIBS art. L. 471 / A. 471)",
    covers := [.excise],
    run := fun _ g _ =>
      if g.entity != .company || g.year != 2026 then [] else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let secStr := strField2 co g.raw "cibs471Sector"
      let cpf := strField2 co g.raw "cibs471Cpf"
      let secOpt :=
        match parseSector secStr with
        | some s => some s
        | none =>
          if a47196RefMismatchTarget cpf != none then some .mecanique else none
      match secOpt with
      | none => []
      | some sector =>
        let base :=
          if TaxKernel.K.«cibs471Base».has co then TaxKernel.K.«cibs471Base».int co
          else if TaxKernel.K.«cibs471Base».has g.raw then TaxKernel.K.«cibs471Base».int g.raw
          else if TaxKernel.K.«revenue».has co then TaxKernel.K.«revenue».int co
          else TaxKernel.K.«turnover».int co
        let inp : Cibs471Input :=
          { sector := sector,
            base := base,
            tonnes := intField2 co g.raw "cibs471Tonnes" 0,
            cpf := cpf,
            excludedBy := parseSector (strField2 co g.raw "cibs471ExcludedByOtherSector"),
            excludedFlag := boolField2 co g.raw "cibs471Excluded" false,
            applyLiteralA471 := boolField2 co g.raw "cibs471ApplyLiteralA471" false,
            isImport := boolField2 co g.raw "cibs471Import" false,
            employees := intField2 co g.raw "cibs471Employees" (-1),
            isRetail := boolField2 co g.raw "cibs471Retail" false,
            woodInstallOption := boolField2 co g.raw "cibs471WoodInstallOption" false,
            heritageMonument := boolField2 co g.raw "cibs471HeritageMonument" false,
            metalSharePct := intField2 co g.raw "cibs471MetalSharePct" 0,
            periods := intField2 co g.raw "cibs471Periods" 0 }
        computeCharges inp }

/-! ### Statutory verification guards (2026 CIBS Chapter 471 rates, reliefs, thresholds & A. 471-96 exclusions) -/

-- Example base (5,000,000 EUR): primary sectoral levies
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sectorDue { sector := .constructionMetallique, base := 5000000 } == 14000
#guard sectorDue { sector := .mecanique, base := 5000000 } == 4500
#guard sectorDue { sector := .aeraulique, base := 5000000 } == 6750
#guard sectorDue { sector := .soudure, base := 5000000 } == 4500
#guard sectorDue { sector := .horlogerie, base := 5000000 } == 9500
#guard sectorDue { sector := .cuir, base := 5000000 } == 7250
#guard sectorDue { sector := .habillement, base := 5000000 } == 3375
#guard sectorDue { sector := .habillement, base := 5000000, isRetail := true } == 2025
#guard sectorDue { sector := .ameublement, base := 5000000 } == 9000
#guard sectorDue { sector := .ameublement, base := 5000000, woodInstallOption := true, employees := 60 } == 3600
#guard sectorDue { sector := .ameublement, base := 5000000, woodInstallOption := true, employees := 30 } == 1800
#guard sectorDue { sector := .bois, base := 5000000 } == 4500
#guard sectorDue { sector := .bois, base := 5000000, woodInstallOption := true } == 1800
#guard sectorDue { sector := .beton, base := 5000000 } == 16500
#guard sectorDue { sector := .terreCuite, base := 5000000 } == 19000
#guard sectorDue { sector := .roches, base := 5000000 } == 10000
#guard sectorDue { sector := .roches, base := 5000000, heritageMonument := true } == 0
#guard sectorDue { sector := .papier, base := 5000000 } == 2000
#guard sectorDue { sector := .fonderie, base := 5000000 } == 5000
#guard sectorDue { sector := .corpsGras, base := 0, tonnes := 10000 } == 3500

-- Plasturgie progressive annual brackets (L. 471-43, A. 471-66)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sectorDue { sector := .plasturgie, base := 5000000 } == 1650
#guard sectorDue { sector := .plasturgie, base := 100000000 } == 33000
#guard sectorDue { sector := .plasturgie, base := 200000000 } == 46000
#guard sectorDue { sector := .plasturgie, base := 300000000 } == 53000

-- Mechanical & welding reliefs (L. 471-44, L. 471-45)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sectorDue { sector := .mecanique, base := 5000000, employees := 10 } == 0
#guard sectorDue { sector := .mecanique, base := 5000000, employees := 11 } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, employees := 10, isImport := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, metalSharePct := 50 } == 2700
#guard sectorDue { sector := .mecanique, base := 5000000, metalSharePct := 50, isImport := true } == 4500
#guard sectorDue { sector := .soudure, base := 5000000, metalSharePct := 50 } == 2700

-- L. 471-53 non-collection thresholds (non-imports vs imports)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sectorDue { sector := .mecanique, base := 88000 } == 0     -- 79 EUR <= 80 EUR (40 EUR * 2 semestres)
#guard sectorDue { sector := .mecanique, base := 90000 } == 81    -- 81 EUR > 80 EUR
#guard sectorDue { sector := .mecanique, base := 88000, isImport := true } == 79
#guard sectorDue { sector := .fonderie, base := 1000000 } == 0    -- 1000 EUR <= 1000 EUR (500 EUR * 2 semestres)
#guard sectorDue { sector := .fonderie, base := 1001000 } == 1001

-- L. 471-18 statutory exclusion vs literal A. 471-96 cross-reference mismatch on affected CPF codes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "30.11.40", excludedBy := some .constructionMetallique, applyLiteralA471 := false } == 0
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "30.11.40", excludedBy := some .constructionMetallique, applyLiteralA471 := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "30.11.50(p)", excludedBy := some .constructionMetallique, applyLiteralA471 := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "25.29.11", excludedBy := some .constructionMetallique, applyLiteralA471 := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "27.51.11", excludedBy := some .aeraulique, applyLiteralA471 := false } == 0
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "27.51.11", excludedBy := some .aeraulique, applyLiteralA471 := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "25.93.11", excludedBy := some .soudure, applyLiteralA471 := true } == 4500
#guard sectorDue { sector := .mecanique, base := 5000000, cpf := "28.29.22", excludedBy := some .soudure, applyLiteralA471 := true } == 4500

-- Combined charge count & totals on primary overlapping sector (`construction_metallique`, CPF 30.11.40, 5M EUR):
-- statutory L. 471-18: [14,000]; literal A. 471-96: [14,000, 4,500] (total 18,500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeCharges { sector := .constructionMetallique, base := 5000000, cpf := "30.11.40", applyLiteralA471 := false }).map (·.due) == [14000]
#guard (computeCharges { sector := .constructionMetallique, base := 5000000, cpf := "30.11.40", applyLiteralA471 := true }).map (·.due) == [14000, 4500]

/-! Pins for the plasturgie bands and the L. 471-53 thresholds (hand arithmetic). -/
-- provenance: statute (CIBS L. 471-43 bands 100 M€ / 200 M€; A. 471-66 rates 0,033 % / 0,013 % / 0,007 %; tax rounded to the euro, half up)
-- 250 000 000: 100 M x 0,033 % = 33 000; 100 M x 0,013 % = 13 000; 50 M x 0,007 % = 3 500; total 49 500.
#guard plasturgieGross 250000000 == 49500
-- 100 003 845: 33 000 + 3 845 x 0,013 % = 33 000,49985 -> 33 000.
#guard plasturgieGross 100003845 == 33000
-- 100 003 847: 33 000 + 3 847 x 0,013 % = 33 000,50011 -> 33 001.
#guard plasturgieGross 100003847 == 33001
-- 200 007 143: 33 000 + 13 000 + 7 143 x 0,007 % = 46 000,50001 -> 46 001.
#guard plasturgieGross 200007143 == 46001
-- 200 007 141: 46 000 + 7 141 x 0,007 % = 46 000,49987 -> 46 000.
#guard plasturgieGross 200007141 == 46000
-- provenance: statute (CIBS L. 471-53: "ne sont pas acquittées ... pour lesquelles le montant n'excède pas" 20 € per year horlogerie, 75 € per year roches, 40 € per semester plasturgie, 500 € per semester fonderie)
-- horlogerie 11 000 x 0,19 % = 20,90 -> 21 > 20, due 21.
#guard sectorDue { sector := .horlogerie, base := 11000 } == 21
-- roches 37 500 x 0,20 % = 75, not above 75: 0; 37 750 x 0,20 % = 75,50 -> 76 > 75: 76.
#guard sectorDue { sector := .roches, base := 37500 } == 0
#guard sectorDue { sector := .roches, base := 37750 } == 76
-- plasturgie 245 455 x 0,033 % = 81,00 -> 81 > 2 x 40 = 80: 81.
#guard sectorDue { sector := .plasturgie, base := 245455 } == 81
-- fonderie 1 001 000 x 0,10 % = 1 001 > 2 x 500 = 1 000: 1 001.
#guard sectorDue { sector := .fonderie, base := 1001000 } == 1001

end FrGlobal.Y2026.Req49Cibs471

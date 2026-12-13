import EsGlobal.Y2026.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# ES 2026: ERD 150 % accelerated intangible amortisation (LIS Ley 27/2014 art. 103.5)

## Official statutory sources (central Spain, Impuesto sobre Sociedades; no sub-national CIT)
1. **Ley 27/2014, de 27 de noviembre, del Impuesto sobre Sociedades (LIS)**, consolidated text:
   - URL: `https://www.boe.es/buscar/act.php?id=BOE-A-2014-12328`
   - Version date: `Última actualización publicada el 21/11/2026` (in force for tax year 2026)
   - SHA-256 of fetched text: `2ccb00bb40dbce823240af24ea7ab54726d01fe0e3010934fe60c6c18416abd7`
   - Also held at `europe/es/law/lis.html` (version 02/09/2026, SHA-256 `142c545c9a7af9b70e9406ce6e744004c7b4306447e29af539eb9fa79b327b2e`).
2. **Ley 27/2014 (original text as published 28/11/2014)**, for repealed art. 13.3 wording:
   - URL: `https://www.boe.es/buscar/act.php?id=BOE-A-2014-12328&p=20141128&tn=1`
   - Version date: `Texto inicial publicado el 28/11/2014`
   - SHA-256 of fetched text: `d5e128374e9e326268aa96bd03cb8e62c931ba2d2aa24b83d3f156a763a6f4fa`

## Operative statutory text (tax year 2026)
- **LIS art. 103.5** (unamended since 2014; cross-references repealed art. 13.3):
  «Los elementos del inmovilizado intangible a que se refiere el apartado 3 del artículo 13 de esta Ley, adquiridos en el
  período impositivo en el que se cumplan las condiciones del artículo 101 de esta Ley, podrán deducirse en un 150 por
  ciento del importe que resulte de aplicar dicho apartado.»
- **Original LIS art. 13.3** (repealed for periods starting on/after 1.1.2016 by Ley 22/2015 DF 5.2, BOE-A-2015-8147):
  «Será deducible el precio de adquisición del activo intangible de vida útil indefinida, incluido el correspondiente a
  fondos de comercio, con el límite anual máximo de la veinteava parte de su importe.»
- **LIS art. 12.2** (amended by Ley 22/2015 DF 5.1, effective from 1.1.2016, unchanged in 2026):
  «El inmovilizado intangible se amortizará atendiendo a su vida útil. Cuando la misma no pueda estimarse de manera
  fiable, la amortización será deducible con el límite anual máximo de la veinteava parte de su importe. La amortización
  del fondo de comercio será deducible con el límite anual máximo de la veinteava parte de su importe.»
- **LIS art. 101** (ERD scope, unchanged in 2026):
  - Art. 101.1: «importe neto de la cifra de negocios habida en el período impositivo inmediato anterior sea inferior a
    10 millones de euros»; excludes `entidad patrimonial` (art. 5.2).
  - Art. 101.3: Art. 42 CCom group turnover aggregation.
  - Art. 101.4: 3-year grace period if entity/group crossed 10,000,000 EUR after qualifying as ERD in the crossing
    period and the 2 preceding periods.
- **LIS DT 35.ª** (amended by Ley 22/2015 DF 5.3): excludes intangibles (including goodwill) acquired in periods
  beginning before 1.1.2015 from art. 42 CCom group entities.
- **LIS DT 44.ª 2** (2026 CIT rates, already modelled in `EsGlobal.Y2026.Corporate`): microempresa (< 1M) 19 % / 21 %,
  ERD (1M..10M) 23 %, general / entidad patrimonial 25 %.

## Input keys (on `company.erdIntangibleAmort` JSON object; silent when absent)
- `cost` (Int, EUR): acquisition cost of the intangible asset. If omitted or `≤ 0`, falls back to
  `company.acquiredIntangiblesCost`.
- `assetKind` (String, default `"unreliableLife"`): `"goodwill"`, `"unreliableLife"`, or `"finiteLife"`.
  For `"goodwill"` and `"unreliableLife"`, the ordinary annual deduction under art. 12.2 is 1/20 (5 %).
  For `"finiteLife"`, ordinary annual amortisation is `cost / usefulLifeYears` (or `cost * normalRateBp / 10000`).
- `usefulLifeYears` (Int, optional): useful life in years for `"finiteLife"` intangibles (art. 12.2).
- `normalRateBp` (Int, optional): explicit ordinary annual amortisation rate in basis points (e.g. `500` = 5 %,
  `2000` = 20 %); overrides the default rate when `> 0`.
- `normalAmortAlreadyDeducted` (Bool, default `true`): when `true`, ordinary 100 % annual amortisation is already
  reflected in `company.profit` or via `company.acquiredIntangiblesCost` (`EsGlobal.CxeConcepts`), so art. 103.5 adds
  only the incremental 50 % (`full150 - normalAmort`). When `false`, deducts the full 150 % (`normalAmort * 3 / 2`).
- `strictCitation` (Bool, default `false`): when `false`, reads art. 103.5's unamended reference to repealed art. 13.3
  as pointing to successor art. 12.2 and grants the 150 % deduction. When `true`, applies the literal text of art. 103.5
  as in force in 2026: since art. 13.3 was repealed by Ley 22/2015 DF 5.2, the art. 103.5 incremental deduction is 0 EUR.
- `priorTurnover` (Int, optional): prior-period net turnover (`cifra de negocios`, art. 101.1). Defaults to
  `company.turnover` if `> 0`, else `company.revenue` if `> 0`, else `0`.
- `groupTurnover` (Int, optional): art. 42 CCom group net turnover (art. 101.3); combined as `max priorTurnover groupTurnover`.
- `erdGracePeriod` (Bool, default `false`): art. 101.4 3-year grace period after crossing 10,000,000 EUR.
- `acquiredInErdPeriod` (Bool, default `true`): art. 103.5 requirement that the asset was acquired in a period meeting art. 101.
- `usedInEconomicActivity` (Bool, default `true`): asset used in an economic activity (art. 103 / art. 101.1).
- `pre2015GroupAcquisition` (Bool, default `false`): LIS DT 35.ª exclusion (pre-1.1.2015 art. 42 group acquisition).
- `entidadPatrimonial` (Bool, default `false`): art. 101.1 / art. 5.2 exclusion (also checked via `company.flags`).
-/

namespace EsGlobal.Y2026.Req51ErdIntangible
open TaxKernel TaxKernel.Global EsGlobal.Y2026.Corporate Lean

/-- LIS art. 101.1 ERD net-turnover threshold (EUR, strictly less than 10,000,000). -/
def erdTurnoverLimit : Int := 10000000

/-- LIS art. 12.2 / former art. 13.3 ordinary annual deduction denominator (1/20 = 5 %). -/
def ordinaryGoodwillDen : Int := 20

/-- LIS art. 103.5 accelerated multiplier: 150 % (= 3 / 2 of the ordinary deduction). -/
def erdMultiplierPct : Int := 150

/-- The intangible's class for LIS art. 12.2 (L057, reviewer D4 2026-12-12: was a String compared with `"finiteLife"`; a
value outside the list is `other`, amortised as before like `unreliableLife`, and its text is kept for the statute
line). -/
inductive ErdAssetKind where
  | goodwill | unreliableLife | finiteLife | other (text : String)
  deriving Repr, BEq, Inhabited

def ErdAssetKind.ofString : String → ErdAssetKind
  | "goodwill" => .goodwill | "unreliableLife" => .unreliableLife | "finiteLife" => .finiteLife | s => .other s

def ErdAssetKind.name : ErdAssetKind → String
  | .goodwill => "goodwill" | .unreliableLife => "unreliableLife" | .finiteLife => "finiteLife" | .other s => s

instance : ToString ErdAssetKind := ⟨ErdAssetKind.name⟩

structure Config where
  cost : Int
  assetKind : ErdAssetKind
  usefulLifeYears : Int
  normalRateBp : Int
  normalAmortAlreadyDeducted : Bool
  strictCitation : Bool
  priorTurnover : Int
  groupTurnover : Int
  erdGracePeriod : Bool
  acquiredInErdPeriod : Bool
  usedInEconomicActivity : Bool
  pre2015GroupAcquisition : Bool
  entidadPatrimonial : Bool
  missingFiniteLife : Bool
  deriving Repr, Inhabited

private def companyJson (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Json.null

def parseConfig? (g : CanonGlobal) : Option Config :=
  if g.entity != .company || g.year != 2026 then none else
  let co := companyJson g
  match co.getObjVal? TaxKernel.K.«erdIntangibleAmort».name with
  | .ok cfg =>
    if cfg.isNull then none else
    let rawCost := TaxKernel.K.«cost».int cfg 0
    let cost := if rawCost > 0 then rawCost else max (TaxKernel.K.«acquiredIntangiblesCost».int co 0) 0
    let kind := ErdAssetKind.ofString (TaxKernel.K.«assetKind».str cfg "unreliableLife")
    let life := TaxKernel.K.«usefulLifeYears».int cfg 0
    let rateBp := TaxKernel.K.«normalRateBp».int cfg 0
    let ownTurnover :=
      if TaxKernel.K.«priorTurnover».has cfg then max (TaxKernel.K.«priorTurnover».int cfg 0) 0
      else if g.company.turnover > 0 then g.company.turnover
      else max (TaxKernel.K.«revenue».int co 0) 0
    let grpTurnover := max (TaxKernel.K.«groupTurnover».int cfg 0) 0
    let patrimonial := g.company.flags.contains "entidadPatrimonial" || TaxKernel.K.«entidadPatrimonial».bool cfg false
    let missingFinite := kind == .finiteLife && life ≤ 0 && rateBp ≤ 0
    some
      { cost := cost
        assetKind := kind
        usefulLifeYears := life
        normalRateBp := rateBp
        normalAmortAlreadyDeducted := TaxKernel.K.«normalAmortAlreadyDeducted».bool cfg true
        strictCitation := TaxKernel.K.«strictCitation».bool cfg false
        priorTurnover := ownTurnover
        groupTurnover := grpTurnover
        erdGracePeriod := TaxKernel.K.«erdGracePeriod».bool cfg false
        acquiredInErdPeriod := TaxKernel.K.«acquiredInErdPeriod».bool cfg true
        usedInEconomicActivity := TaxKernel.K.«usedInEconomicActivity».bool cfg true
        pre2015GroupAcquisition := TaxKernel.K.«pre2015GroupAcquisition».bool cfg false
        entidadPatrimonial := patrimonial
        missingFiniteLife := missingFinite }
  | .error _ => none

/-- Effective turnover for the LIS art. 101.1 / 101.3 threshold test. -/
def effectiveTurnover (c : Config) : Int :=
  max c.priorTurnover c.groupTurnover

/-- LIS art. 101 ERD eligibility: not `entidad patrimonial` (art. 101.1, art. 5.2) and either
prior/group net turnover < 10,000,000 EUR (art. 101.1, 101.3) or within the 3-year grace period (art. 101.4). -/
def isErdEligible (c : Config) : Bool :=
  !c.entidadPatrimonial && (effectiveTurnover c < erdTurnoverLimit || c.erdGracePeriod)

/-- Ordinary annual intangible amortisation under LIS art. 12.2 (EUR, rounded down to whole euros). -/
def normalAnnualAmort (c : Config) : Int :=
  if c.cost ≤ 0 then 0
  else if c.normalRateBp > 0 then divR .down (c.cost * c.normalRateBp) BP
  else if c.assetKind == .finiteLife && c.usefulLifeYears > 0 then divR .down c.cost c.usefulLifeYears
  else divR .down c.cost ordinaryGoodwillDen

/-- Incremental deductible base adjustment granted by LIS art. 103.5 (EUR).
Returns 0 when ineligible, when `cost ≤ 0`, or when `strictCitation = true` (art. 13.3 repealed by Ley 22/2015 DF 5.2). -/
def deductibleAdjustment (c : Config) : Int :=
  if c.cost ≤ 0 || !isErdEligible c || !c.acquiredInErdPeriod || !c.usedInEconomicActivity || c.pre2015GroupAcquisition then 0
  else if c.strictCitation then 0
  else
    let norm := normalAnnualAmort c
    let full150 := divR .down (norm * erdMultiplierPct) 100
    if c.normalAmortAlreadyDeducted then pos (full150 - norm) else full150

/-- Exact 2026 CIT reduction (EUR) computed against the same `CorpRegime` applied by `EsGlobal.Y2026.Corporate`. -/
def citSaving (g : CanonGlobal) (extraDed : Int) : Int :=
  if extraDed ≤ 0 then 0 else
  let co := (withRelatedInterest g).company
  let regime := if co.flags.contains "entidadPatrimonial" then citPatrimonial26 else citFor26 co.turnover
  let taxBefore := regime.citTax co
  let taxAfter := regime.citTax { co with exemptIncome := co.exemptIncome + extraDed }
  pos (taxBefore - taxAfter)

private def statuteNote (c : Config) (norm extraDed saving : Int) : String :=
  if c.entidadPatrimonial then
    "LIS art. 103.5, art. 101.1 and art. 5.2: entidad patrimonial excluded from ERD intangible amortisation (0 EUR)"
  else if !isErdEligible c then
    s!"LIS art. 103.5 and art. 101.1/101.3: effective turnover {effectiveTurnover c} EUR >= 10,000,000 EUR without art. 101.4 grace period (not ERD; 0 EUR)"
  else if !c.acquiredInErdPeriod then
    "LIS art. 103.5: intangible asset not acquired in a period meeting art. 101 conditions (0 EUR)"
  else if !c.usedInEconomicActivity then
    "LIS art. 103 and art. 101.1: intangible asset not used in an economic activity (0 EUR)"
  else if c.pre2015GroupAcquisition then
    "LIS DT 35.ª (Ley 22/2015 DF 5.3): pre-1.1.2015 art. 42 CCom group acquisition excluded from art. 12.2 / art. 103.5 (0 EUR)"
  else if c.strictCitation then
    "LIS art. 103.5 (strictCitation=true): literal text references art. 13.3, repealed from 1.1.2016 by Ley 22/2015 DF 5.2 (replaced by art. 12.2); accelerated deduction 0 EUR"
  else
    let mode := if c.normalAmortAlreadyDeducted then "incremental +50 % over ordinary art. 12.2" else "full 150 %"
    s!"LIS (Ley 27/2014) art. 103.5 (150 % ERD intangible amortisation; statutory ref. to repealed art. 13.3 mapped to successor art. 12.2), art. 101 (ERD < 10M EUR), DT 44.ª 2 (2026 rates): kind={c.assetKind}, ordinary={norm} EUR, {mode} deduction={extraDed} EUR, CIT reduction={saving} EUR"

set_option linter.unusedVariables false in
def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match parseConfig? g with
  | none => []
  | some c =>
    if c.cost ≤ 0 then [] else
    let norm := normalAnnualAmort c
    let extraDed := deductibleAdjustment c
    let saving := citSaving g extraDed
    [flatCharge .cit "Impuesto sobre Sociedades: amortización acelerada inmovilizado intangible ERD (art. 103.5)" (-saving)
      (event := "year") (level := .central) (base := extraDed)
      (statute := statuteNote c norm extraDed saving)]

def family : Family :=
  { name := "1200 ERD intangible amortisation (LIS art. 103.5, 2026)", covers := [], run := charges }

def unsupported (g : CanonGlobal) : List String :=
  match parseConfig? g with
  | none => []
  | some c =>
    (if c.strictCitation then
      ["1200 LIS art. 103.5 (strictCitation=true): literal statutory cross-reference points to repealed art. 13.3 (Ley 22/2015 DF 5.2); accelerated deduction set to 0 EUR (ordinary art. 12.2 remains applicable)"]
     else [])
    ++ (if c.missingFiniteLife then
      ["1200 LIS art. 12.2 / art. 103.5: finiteLife requested without usefulLifeYears or normalRateBp; defaulted to 1/20 (5 %) unreliable-life ceiling"]
     else [])

/-! ## Verification guards (2026) -/

private def lineOf (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

-- 1. Bare example line (no erdIntangibleAmort key): completely silent
private def bareEx : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd103\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"ES_erd103\",\"country\":\"ES\",\"year\":2026,\"revenue\":5000000,\"profit\":500000},\"household\":{\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] bareEx []).isEmpty
#guard (unsupported bareEx).isEmpty

-- 2. 2025 line is silent (2026 only)
private def ex2025 : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd103_25\",\"country\":\"ES\",\"year\":2025,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] ex2025 []).isEmpty

-- 3. ERD (turnover 5M, 23% CIT in 2026), goodwill/unreliableLife cost 1,200,000:
--    ordinary art. 12.2 = 60,000 (5%), 150% = 90,000 (7.5%), incremental +50% = 30,000 -> CIT saving = 23% * 30,000 = 6,900
private def erdGoodwill : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_gw\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"assetKind\":\"goodwill\"}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdGoodwill []).map (·.due) == [-6900]

-- 4. Same ERD case with strictCitation=true (literal repealed art. 13.3): 0 EUR deduction and note emitted
private def erdStrict : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_strict\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"assetKind\":\"goodwill\",\"strictCitation\":true}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdStrict []).map (·.due) == [0]
#guard !(unsupported erdStrict).isEmpty

-- 5. Full 150% deduction when normalAmortAlreadyDeducted=false: 90,000 * 23% = 20,700
private def erdFull150 : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_full\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"normalAmortAlreadyDeducted\":false}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdFull150 []).map (·.due) == [-20700]

-- 6. Finite-life intangible (cost 300,000, usefulLifeYears 5 -> normal 60,000, +50% = 30,000 -> 23% = 6,900)
private def erdFinite : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_fin\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":300000,\"assetKind\":\"finiteLife\",\"usefulLifeYears\":5}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdFinite []).map (·.due) == [-6900]

-- 7. Example shape using "revenue": 5000000 (turnover omitted -> microempresa 19%/21% in Corporate, ERD eligible via revenue < 10M):
--    profit 500,000 -> 470,000 (entirely in 21% bracket): saving = 21% * 30,000 = 6,300
private def erdRevenue : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_rev\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"revenue\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdRevenue []).map (·.due) == [-6300]

-- 8. Microempresa 19%/21% bracket kink: turnover 500,000, profit 60,000 -> 30,000:
--    10,000 * 21% + 20,000 * 19% = 2,100 + 3,800 = 5,900
private def erdMicroKink : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_erd_kink\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":500000,\"profit\":60000,\"erdIntangibleAmort\":{\"cost\":1200000}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] erdMicroKink []).map (·.due) == [-5900]

-- 9. Exact 10M boundary (art. 101.1: must be strictly < 10M) -> ineligible (0)
private def nonErd10M : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_nonerd\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":10000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] nonErd10M []).map (·.due) == [0]

-- 10. Art. 101.4 grace period at 10M turnover (general 25% CIT rate -> 25% * 30,000 = 7,500)
private def grace10M : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_grace\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":10000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"erdGracePeriod\":true}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] grace10M []).map (·.due) == [-7500]

-- 11. Art. 101.3 art. 42 CCom group turnover >= 10M -> ineligible (0)
private def grpInelig : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_grp\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"groupTurnover\":10000000}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] grpInelig []).map (·.due) == [0]

-- 12. Entidad patrimonial (art. 101.1 / art. 5.2) excluded even with grace period -> 0
private def patInelig : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_pat\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"flags\":[\"entidadPatrimonial\"],\"erdIntangibleAmort\":{\"cost\":1200000,\"erdGracePeriod\":true}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] patInelig []).map (·.due) == [0]

-- 13. DT 35.ª pre-2015 group acquisition and non-ERD acquisition period -> 0
private def dt35Inelig : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_dt35\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"pre2015GroupAcquisition\":true}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] dt35Inelig []).map (·.due) == [0]

private def nonErdAcq : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_acq\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"erdIntangibleAmort\":{\"cost\":1200000,\"acquiredInErdPeriod\":false}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] nonErdAcq []).map (·.due) == [0]

-- 14. Cost fallback to company.acquiredIntangiblesCost
private def fallbackCost : CanonGlobal :=
  lineOf "{\"schema\":\"global/2.0\",\"id\":\"ES_fb\",\"country\":\"ES\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":5000000,\"profit\":500000,\"acquiredIntangiblesCost\":1200000,\"erdIntangibleAmort\":{}}}"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] fallbackCost []).map (·.due) == [-6900]

end EsGlobal.Y2026.Req51ErdIntangible

-- B6 statute tests: begin (euros; expected values by arithmetic from the anchored values (EsGlobal/Anchors.lean) and the quoted LIS articles; not the model's output)
/- LIS art. 101.1: reduced-size company if the prior period's net turnover (of the group, art. 101.3) is below 10 000 000:
   9 999 999 eligible; 10 000 000 not; group 10 000 000 not. LIS art. 12.2: goodwill deducted at one twentieth a year:
   cost 1 000 000 -> 50 000; art. 103.5: 150 % of that for a reduced-size company: 75 000, of which 25 000 beyond the
   ordinary deduction already taken. -/
-- provenance: statute (LIS art. 101.1, via anchor anchor_A11_EsGlobal_Y2026_erdTurnoverLimit; art. 12.2 "la veinteava parte", via anchor anchor_A11_EsGlobal_Y2026_ordinaryGoodwillDen; art. 103.5 150 %, via anchor anchor_EsGlobal_Y2026_Req51ErdIntangible_erdMultiplierPct)
#guard EsGlobal.Y2026.Req51ErdIntangible.isErdEligible { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with priorTurnover := 9999999 } == true
#guard EsGlobal.Y2026.Req51ErdIntangible.isErdEligible { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with priorTurnover := 10000000 } == false
#guard EsGlobal.Y2026.Req51ErdIntangible.isErdEligible { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with priorTurnover := 5000000, groupTurnover := 10000000 } == false
#guard EsGlobal.Y2026.Req51ErdIntangible.normalAnnualAmort { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with cost := 1000000, assetKind := .goodwill } == 50000
#guard EsGlobal.Y2026.Req51ErdIntangible.deductibleAdjustment { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with cost := 1000000, assetKind := .goodwill, priorTurnover := 5000000, acquiredInErdPeriod := true, usedInEconomicActivity := true } == 75000
#guard EsGlobal.Y2026.Req51ErdIntangible.deductibleAdjustment { (default : EsGlobal.Y2026.Req51ErdIntangible.Config) with cost := 1000000, assetKind := .goodwill, priorTurnover := 5000000, acquiredInErdPeriod := true, usedInEconomicActivity := true, normalAmortAlreadyDeducted := true } == 25000
-- B6 statute tests: end

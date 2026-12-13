import BeGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Belgium (Flemish Region / Vlaams Gewest), tax year 2026:
# Registration duty (`verkooprecht`) and portability (`meeneembaarheid`) credit & refund

## Official statutory sources (held & verified)
1. **Vlaamse Codex Fiscaliteit (VCF)**, consolidated version 2026-07-01:
   - URL: `https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2026-07-01&geannoteerd=false&print=false`
   - SHA256 (fetched text): `c6764f6ad8c673e35c10a3e6755737c09f75079bf5cf3f84f1f58bf4bbd0f639`
   - Provisions in force for 2026:
     - **VCF art. 2.9.3.0.1** (taxable base): higher of agreed price plus charges and market value (`verkoopwaarde`).
     - **VCF art. 2.9.4.1.1** (01/01/2022–...): «Het verkooprecht bedraagt 12 %.»
     - **VCF art. 2.9.4.2.11 § 1 lid 1** (01/01/2026–...): «In afwijking van artikel 2.9.4.1.1 bedraagt het verkooprecht 2 % voor overeenkomsten houdende zuivere aankoop van volle eigendom, waarbij uitsluitend door een of meer natuurlijke personen samen en gelijktijdig de geheelheid volle eigendom van een woning wordt verkregen om er hun hoofdverblijfplaats te vestigen.»
     - **VCF art. 2.9.4.2.11 § 1 lid 2** (01/01/2026–...): «In afwijking van het eerste lid bedraagt het tarief 6% voor overeenkomsten houdende zuivere aankoop waarvan de authentieke akte uiterlijk op 31 december 2023 is verleden, als de verkrijger opteert voor de vermindering, vermeld in artikel 2.9.5.0.1, of de ontheffing, vermeld in artikel 3.6.0.0.6, § 3.»
     - **VCF art. 2.9.4.2.11 § 6** (01/01/2026–...): «Het tarief, vermeld in paragraaf 1, eerste lid, kan niet gecombineerd worden met de vermindering, vermeld in artikel 2.9.5.0.1, of de ontheffing, vermeld in artikel 3.6.0.0.6, § 3.»
     - **VCF art. 2.9.5.0.5 § 1** (01/01/2025–...): «Als er voor alle verkrijgers toepassing wordt gemaakt van het verlaagde tarief, vermeld in artikel 2.9.4.2.11, §1, eerste lid, en als de totale belastbare grondslag van het onroerend goed niet hoger is dan 220.000 euro, wordt er een rechtenvermindering toegestaan van 1867 euro op het totaal van de op de aankoop berekende rechten.» (EUR 240,000 for `kernsteden` and `Vlaamse Rand rond Brussel` per lid 4 & art. 1.1.0.0.2 lid 12, 8°-9°; prorated by ownership share and capped at due duty).
     - **VCF art. 2.9.5.0.1** (01/01/2022–..., portability by deduction / `meeneembaarheid door verrekening`):
       - Lid 1: «In geval van zuivere aankoop van een tot bewoning aangewend of bestemd onroerend goed waarvan de authentieke akte uiterlijk op 31 december 2023 wordt verleden door een natuurlijke persoon om er zijn hoofdverblijfplaats te vestigen, wordt zijn wettelijk aandeel in de belastingen ... verschuldigd waren op de aankoop van de woning waarvan de authentieke akte voor 1 januari 2022 werd verleden ... in mindering gebracht van zijn wettelijk aandeel in de belastingen, verschuldigd op de nieuwe aankoop, op voorwaarde dat de authentieke akte van de nieuwe aankoop is verleden binnen twee jaar na de datum van het verlijden van de authentieke akte ...»
       - Lid 3: «De registratiebelasting, betaald voor de verkrijging van een onroerend goed dat niet in het Vlaamse Gewest ligt, alsook de aanvullende rechten die om om het even welke reden op een aankoop zijn geheven, zijn van de vermindering, overeenkomstig de bepalingen van dit artikel, uitgesloten.»
       - Lid 4: «De vermindering overeenkomstig de bepalingen van dit artikel levert in geen geval grond voor een teruggave op.»
       - Lid 5 (chain carryover — enacted cross-reference): cites «het derde of het vijfde lid van dit artikel» (literally 3rd = non-Flemish/additional duties exclusion and 5th = chain paragraph itself, instead of 4th = non-refund rule and 6th = indexed cap) and «artikel 3.6.0.0.6, § 3, derde of vijfde lid».
       - Lid 6 (indexed cap — enacted cross-reference): «Het in mindering te brengen bedrag, verkregen met toepassing van het eerste of het vierde lid, kan nooit meer bedragen dan 12.500 euro.» (literally cites 1st or 4th lid, omitting 5th lid chain carryover; indexed annually on 1 January, rounded down to the lower EUR 500; applicable year is the year of the new purchase authentic deed; prorated by ownership fraction in the new property).
     - **VCF art. 3.6.0.0.6 § 3** (30/12/2022–..., portability by refund / `meeneembaarheid door teruggave` — active in 2026 for building plots within the 5-year window):
       - Lid 1: pure sale/partition by natural person of Flemish dwelling acquired by authentic deed `< 2022-01-01` (primary residence within 18 months before new purchase), where new primary residence or building plot was acquired by authentic deed `<= 2023-12-31`, and resale/partition authentic deed is executed «binnen twee jaar, of vijf jaar in geval van de aankoop van een bouwgrond, na de datum van het verlijden van de authentieke akte van de nieuwe aankoop.»
       - Lid 2: excludes non-Flemish property and `aanvullende rechten`.
       - Lid 3: refund cannot exceed taxpayer's legal share of ordinary registration duty on the prior dwelling / plot.
       - Lid 4 (chain carryover — enacted cross-reference): adds prior unrefunded duty from «het derde of het vijfde lid van deze paragraaf» and prior uncredited duty from «artikel 2.9.5.0.1, derde of vijfde lid» (same off-by-one reference to art. 2.9.5.0.1).
       - Lid 5 (indexed cap): «Het terug te geven bedrag, dat verkregen is met toepassing van het eerste of het vierde lid, kan nooit meer bedragen dan 12.500 euro.» Indexed annually on 1 January; applicable year is «het jaar waarin het recht op teruggave ontstaat» (the year of the resale/partition deed = 2026); prorated by ownership fraction in the new property.
2. **Vlaamse Belastingdienst (Vlaanderen.be)**, official guidance *"Meeneembaarheid van het verkooprecht"* (indexed 2026 cap):
   - URL: `https://www.vlaanderen.be/belastingen-en-begroting/vlaamse-belastingen/registratiebelasting/verkooprecht/verminderingen-van-het-verkooprecht/meeneembaarheid-van-het-verkooprecht`
   - Version fetched: 2026-12-04T12:38Z; SHA256: `afbf9fa6459014280e6b77984faabda2a2085b9cd76b7fe22f95cc7e01bcfd6d`
   - Verbatim 2026 figure: «Het in mindering te brengen bedrag kan nooit meer bedragen dan 16.000 euro (2026; 15.500 euro in 2025); dit bedrag wordt jaarlijks geïndexeerd.»
   - Official annual indexed caps: 2026 = EUR 16,000; 2025 = EUR 15,500; 2024 = EUR 15,000; 2023 = EUR 14,500; 2022/2021 = EUR 13,000; 2020/2019 = EUR 12,500.

## Sub-national scope
- Federated region: **Flemish Region (`Vlaams Gewest`)**, `Level.state`.
- Municipal tier (for art. 2.9.5.0.5 § 1 lid 4 modest-home threshold EUR 240,000 vs EUR 220,000): `kernsteden` and `Vlaamse Rand rond Brussel` municipalities (input flag `coreCityOrRand`).

## Statutory conditions & modelling status
- Natural person (`natuurlijke persoon`): **modelled** (`g.entity == .household`).
- Flemish Region location of new & prior property: **modelled** (`region` / `newPropertyInFlanders` / `priorPropertyInFlanders`).
- Prior acquisition authentic deed `< 2022-01-01`: **modelled** (`priorDeedYear < 2022`).
- New acquisition authentic deed `<= 2023-12-31`: **modelled** (`newDeedYear <= 2023`; returns EUR 0 portability credit for 2026 new purchase deeds).
- Resale/partition window (2 years before new purchase for `verrekening`; 2 years for dwelling or 5 years for building plot after new purchase for `teruggave`): **modelled** (`priorSaleYear`, `newDeedYear`, `isBuildingPlot`, optional `withinDeadline` override).
- Exclusion of `aanvullende rechten`: **modelled** (`priorAdditionalDuties` subtracted from `priorDutyPaid`).
- Bar on combining 2% sole-home rate with portability (art. 2.9.4.2.11 § 6): **modelled** (`soleOwnHome` / `usedSoleHomeRate`).
- Ownership-fraction proration of indexed cap and modest-home credit: **modelled** (`ownershipShareBp`, 0..10000).
- Non-refund ceiling of art. 2.9.5.0.1 lid 4 (`verrekening` cannot yield negative due): **modelled** (`refundable := false`).
- Refund mechanism of art. 3.6.0.0.6 § 3 (`teruggave`): **modelled** (`refundable := true`, capped at `newDutyPaid`, prior eligible pool, and prorated indexed cap).
- Enacted cross-reference wording in art. 2.9.5.0.1 lids 5–6 and art. 3.6.0.0.6 § 3 lid 4: **modelled** via input flag `strictCitation` (default `false` = administrative/purposive application; `true` = literal enacted paragraph citations).
- Primary residence occupancy (18-month prior window / 2- or 5-year domicile commitment; 3-year & 1-year uninterrupted domicile for 2026 2% sole-home rate): **input flags** (`priorPrimaryResidence18m`, `newPrimaryResidenceCommitted`, `soleOwnHome`).
- Suspensive condition registration-date deferral (art. 2.9.5.0.1 lid 2), formal deed attestations (art. 3.6.0.0.6 § 3 lid 6), and 5-year claim filing period (art. 3.6.0.0.6 § 3 lid 1): **not modelled** (caller attests via `withinDeadline` / eligibility flags).

## Input keys (on top-level or `household` JSON under object `"beFlemishPortability"`, or flat `"beFlemish*"` keys)
- `mode`: `"verrekening"` | `"teruggave"` (inferred if omitted: `"verrekening"` when `purchasePrice > 0` or `marketValue > 0`, else `"teruggave"`).
- `purchasePrice`, `marketValue` (Int, EUR): purchase price + charges and market value (art. 2.9.3.0.1).
- `soleOwnHome` (Bool, default `false`): 2% sole own home rate (art. 2.9.4.2.11 § 1 lid 1, 2026).
- `coreCityOrRand` (Bool, default `false`): EUR 240,000 modest-home threshold (art. 2.9.5.0.5 § 1 lid 4).
- `electTransitional6Pct` (Bool, default `false`): transitional 6% rate for deeds `<= 2023` opting for portability (art. 2.9.4.2.11 § 1 lid 2).
- `rateBp` (Int, optional): explicit rate in basis points if overriding statutory rate (`1200` / `200` / `600`).
- `ownershipShareBp` (Int, default `10000`): taxpayer's acquired fraction in new property (basis points, `0..10000`).
- `priorDutyPaid` (Int, default `0`): taxpayer's legal share of registration duty paid on prior Flemish residence/plot.
- `priorAdditionalDuties` (Int, default `0`): portion of `priorDutyPaid` consisting of excluded `aanvullende rechten`.
- `priorChainCarryover295` (Int, default `0`): prior uncredited portability carryover from an earlier art. 2.9.5.0.1 transaction.
- `priorChainCarryover360` (Int, default `0`): prior unrefunded portability carryover from an earlier art. 3.6.0.0.6 § 3 transaction.
- `newDutyPaid` (Int, default `0`): taxpayer's legal share of registration duty paid on the new property (for `"teruggave"`).
- `priorDeedYear` (Int, default `2019`): year of authentic purchase deed of prior primary residence.
- `newDeedYear` (Int, default `2026` in `"verrekening"`, `2023` in `"teruggave"`): year of authentic purchase deed of new property.
- `priorSaleYear` (Int, default `2026` in `"teruggave"`, `2025` in `"verrekening"`): year of authentic resale/partition deed of prior home.
- `isBuildingPlot` (Bool, default `false`): new property is a `bouwgrond` (5-year resale window under art. 3.6.0.0.6 § 3 lid 1).
- `withinDeadline` (Bool, optional): explicit exact-date deadline override.
- `priorPropertyInFlanders` (Bool, default `true`): prior residence situated in the Flemish Region.
- `newPropertyInFlanders` (Bool, optional): new property situated in the Flemish Region (defaults from `region`).
- `usedSoleHomeRate` (Bool, default `false`): whether the incompatible sole-home rate (art. 2.9.4.2.11 § 1 lid 1) was applied.
- `priorPrimaryResidence18m` (Bool, default `true`): prior dwelling served as taxpayer's primary residence.
- `newPrimaryResidenceCommitted` (Bool, default `true`): new property acquired to establish primary residence.
- `strictCitation` (Bool, default `false`): apply literal enacted paragraph citations in art. 2.9.5.0.1 lids 5–6 and art. 3.6.0.0.6 § 3 lid 4.
-/

namespace BeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

private def jObj? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => match v with | .obj _ => some v | _ => none
  | _ => none

private def jInt? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (if n.exponent == 0 then n.mantissa else n.mantissa * (10 ^ n.exponent))
  | _ => none

private def jBool? (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def jStr? (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def isFlemishRegion (r : String) : Bool :=
  let u := r.toUpper
  u == "VLG" || u == "BE-VLG" || u == "FLANDERS" || u == "VLAANDEREN" || u == "FLEMISH" || u == "VLAAMS GEWEST"

/-- Official Vlaamse Belastingdienst indexed portability caps (EUR), rounded down to the lower EUR 500
per VCF art. 2.9.5.0.1 lid 6 and art. 3.6.0.0.6 § 3 lid 5. 2026 cap = EUR 16,000. -/
def flemishPortabilityCap (year : Int) : Int :=
  if year >= 2026 then 16000
  else if year == 2025 then 15500
  else if year == 2024 then 15000
  else if year == 2023 then 14500
  else if year >= 2021 then 13000
  else 12500

/-- L057 (reviewer D5 2026-12-12): how the prior duty is carried over (VCF art. 2.9.5.0.1 `verrekening` or art. 3.6.0.0.6 § 3
`teruggave`), from `mode` / `beFlemishPortabilityMode` (lower-cased) or inferred; was a String compared with
"teruggave". Any other text is `other`, computed as `verrekening` (as before). -/
inductive PortabilityMode where
  | verrekening | teruggave | other (text : String)
  deriving Repr, BEq, Inhabited
def PortabilityMode.ofString : String → PortabilityMode
  | "verrekening" => .verrekening | "teruggave" => .teruggave | s => .other s

structure FlemishPortabilityInput where
  mode : PortabilityMode
  purchasePrice : Int
  marketValue : Int
  soleOwnHome : Bool
  coreCityOrRand : Bool
  electTransitional6Pct : Bool
  rateBpOpt : Option Int
  ownershipShareBp : Int
  priorDutyPaid : Int
  priorAdditionalDuties : Int
  priorChainCarryover295 : Int
  priorChainCarryover360 : Int
  newDutyPaid : Int
  priorDeedYear : Int
  newDeedYear : Int
  priorSaleYear : Int
  isBuildingPlot : Bool
  withinDeadlineOpt : Option Bool
  priorPropertyInFlanders : Bool
  newPropertyInFlanders : Bool
  usedSoleHomeRate : Bool
  priorPrimaryResidence18m : Bool
  newPrimaryResidenceCommitted : Bool
  strictCitation : Bool
  deriving Repr, BEq

private def lookupObj (g : CanonGlobal) : Option Json :=
  match jObj? g.raw "beFlemishPortability" with
  | some o => some o
  | none => jObj? g.household.raw "beFlemishPortability"

private def flatInt (g : CanonGlobal) (k : String) : Option Int :=
  match jInt? g.raw k with
  | some v => some v
  | none => jInt? g.household.raw k

private def flatStr (g : CanonGlobal) (k : String) : Option String :=
  match jStr? g.raw k with
  | some v => some v
  | none => jStr? g.household.raw k

private def flatBool (g : CanonGlobal) (k : String) : Option Bool :=
  match jBool? g.raw k with
  | some v => some v
  | none => jBool? g.household.raw k

def parseFlemishPortability? (g : CanonGlobal) : Option FlemishPortabilityInput :=
  if g.year != 2026 || g.entity != .household then none else
  let hhRegion :=
    let r1 := TaxKernel.K.«region».str g.household.raw
    if r1 != "" then r1 else TaxKernel.K.«region».str g.raw
  let defaultInFlanders := hhRegion == "" || isFlemishRegion hhRegion
  match lookupObj g with
  | some o =>
    let purchasePrice := max 0 ((jInt? o "purchasePrice").getD 0)
    let marketValue := max 0 ((jInt? o "marketValue").getD 0)
    let newDutyPaid := max 0 ((jInt? o "newDutyPaid").getD 0)
    let modeRaw := (jStr? o "mode").getD ""
    let mode :=
      if modeRaw != "" then modeRaw.toLower
      else if purchasePrice > 0 || marketValue > 0 then "verrekening"
      else "teruggave"
    let objRegion := (jStr? o "region").getD ""
    let newInFl :=
      match jBool? o "newPropertyInFlanders" with
      | some b => b
      | none => if objRegion != "" then isFlemishRegion objRegion else defaultInFlanders
    let shareRaw := (jInt? o "ownershipShareBp").getD 10000
    let shareBp := min 10000 (max 0 shareRaw)
    let soleOwnHome := (jBool? o "soleOwnHome").getD false
    let newDeedYear := (jInt? o "newDeedYear").getD (if mode == "teruggave" then 2023 else 2026)
    let priorSaleYear := (jInt? o "priorSaleYear").getD (if mode == "teruggave" then 2026 else 2025)
    some {
      mode := PortabilityMode.ofString mode
      purchasePrice := purchasePrice
      marketValue := marketValue
      soleOwnHome := soleOwnHome
      coreCityOrRand := (jBool? o "coreCityOrRand").getD false
      electTransitional6Pct := (jBool? o "electTransitional6Pct").getD false
      rateBpOpt := jInt? o "rateBp"
      ownershipShareBp := shareBp
      priorDutyPaid := max 0 ((jInt? o "priorDutyPaid").getD 0)
      priorAdditionalDuties := max 0 ((jInt? o "priorAdditionalDuties").getD 0)
      priorChainCarryover295 := max 0 ((jInt? o "priorChainCarryover295").getD 0)
      priorChainCarryover360 := max 0 ((jInt? o "priorChainCarryover360").getD 0)
      newDutyPaid := newDutyPaid
      priorDeedYear := (jInt? o "priorDeedYear").getD 2019
      newDeedYear := newDeedYear
      priorSaleYear := priorSaleYear
      isBuildingPlot := (jBool? o "isBuildingPlot").getD false
      withinDeadlineOpt := jBool? o "withinDeadline"
      priorPropertyInFlanders := (jBool? o "priorPropertyInFlanders").getD true
      newPropertyInFlanders := newInFl
      usedSoleHomeRate := (jBool? o "usedSoleHomeRate").getD soleOwnHome
      priorPrimaryResidence18m := (jBool? o "priorPrimaryResidence18m").getD true
      newPrimaryResidenceCommitted := (jBool? o "newPrimaryResidenceCommitted").getD true
      strictCitation := (jBool? o "strictCitation").getD false
    }
  | none =>
    let hasFlat :=
      (flatInt g "beFlemishPurchasePrice").isSome ||
      (flatInt g "beFlemishMarketValue").isSome ||
      (flatStr g "beFlemishPortabilityMode").isSome ||
      (flatInt g "beFlemishPriorDutyPaid").isSome ||
      (flatInt g "beFlemishNewDutyPaid").isSome
    if !hasFlat then none else
    let purchasePrice := max 0 ((flatInt g "beFlemishPurchasePrice").getD 0)
    let marketValue := max 0 ((flatInt g "beFlemishMarketValue").getD 0)
    let modeRaw := (flatStr g "beFlemishPortabilityMode").getD ""
    let mode :=
      if modeRaw != "" then modeRaw.toLower
      else if purchasePrice > 0 || marketValue > 0 then "verrekening"
      else "teruggave"
    let shareBp := min 10000 (max 0 ((flatInt g "beFlemishOwnershipShareBp").getD 10000))
    let soleOwnHome := (flatBool g "beFlemishSoleOwnHome").getD false
    some {
      mode := PortabilityMode.ofString mode
      purchasePrice := purchasePrice
      marketValue := marketValue
      soleOwnHome := soleOwnHome
      coreCityOrRand := (flatBool g "beFlemishCoreCityOrRand").getD false
      electTransitional6Pct := (flatBool g "beFlemishElectTransitional6Pct").getD false
      rateBpOpt := flatInt g "beFlemishRateBp"
      ownershipShareBp := shareBp
      priorDutyPaid := max 0 ((flatInt g "beFlemishPriorDutyPaid").getD 0)
      priorAdditionalDuties := max 0 ((flatInt g "beFlemishPriorAdditionalDuties").getD 0)
      priorChainCarryover295 := max 0 ((flatInt g "beFlemishPriorChainCarryover295").getD 0)
      priorChainCarryover360 := max 0 ((flatInt g "beFlemishPriorChainCarryover360").getD 0)
      newDutyPaid := max 0 ((flatInt g "beFlemishNewDutyPaid").getD 0)
      priorDeedYear := (flatInt g "beFlemishPriorDeedYear").getD 2019
      newDeedYear := (flatInt g "beFlemishNewDeedYear").getD (if mode == "teruggave" then 2023 else 2026)
      priorSaleYear := (flatInt g "beFlemishPriorSaleYear").getD (if mode == "teruggave" then 2026 else 2025)
      isBuildingPlot := (flatBool g "beFlemishIsBuildingPlot").getD false
      withinDeadlineOpt := flatBool g "beFlemishWithinDeadline"
      priorPropertyInFlanders := (flatBool g "beFlemishPriorPropertyInFlanders").getD true
      newPropertyInFlanders := (flatBool g "beFlemishNewPropertyInFlanders").getD defaultInFlanders
      usedSoleHomeRate := (flatBool g "beFlemishUsedSoleHomeRate").getD soleOwnHome
      priorPrimaryResidence18m := (flatBool g "beFlemishPriorPrimaryResidence18m").getD true
      newPrimaryResidenceCommitted := (flatBool g "beFlemishNewPrimaryResidenceCommitted").getD true
      strictCitation := (flatBool g "beFlemishStrictCitation").getD false
    }

structure FlemishPortabilityResult where
  taxableBase : Int
  taxpayerBase : Int
  rateBp : Int
  grossDuty : Int
  credit : Int
  refundable : Bool
  due : Int
  proratedCap : Int
  modestHomeCredit : Int
  portabilityEligible : Bool
  notes : List String
  deriving Repr, BEq

def computeFlemishPortability (inp : FlemishPortabilityInput) : FlemishPortabilityResult :=
  let priorEligible := max 0 (inp.priorDutyPaid - inp.priorAdditionalDuties)
  if !inp.newPropertyInFlanders then
    { taxableBase := 0, taxpayerBase := 0, rateBp := 0, grossDuty := 0, credit := 0,
      refundable := false, due := 0, proratedCap := 0, modestHomeCredit := 0,
      portabilityEligible := false,
      notes := ["4400 Vlaamse registratiebelasting / meeneembaarheid: new property outside Flemish Region; VCF art. 2.9.5.0.1 / art. 3.6.0.0.6 § 3 inapplicable"] }
  else if inp.mode == PortabilityMode.teruggave then
    let capYear := inp.priorSaleYear
    let proratedCap := (flemishPortabilityCap capYear * inp.ownershipShareBp) / 10000
    let maxWindow : Int := if inp.isBuildingPlot then 5 else 2
    let deadlineOk :=
      match inp.withinDeadlineOpt with
      | some b => b
      | none => inp.priorSaleYear >= inp.newDeedYear && inp.priorSaleYear - inp.newDeedYear <= maxWindow
    let eligible :=
      inp.priorPropertyInFlanders &&
      inp.priorPrimaryResidence18m &&
      inp.newPrimaryResidenceCommitted &&
      !inp.usedSoleHomeRate &&
      inp.priorDeedYear < 2022 &&
      inp.newDeedYear <= 2023 &&
      deadlineOk
    let chainAdded :=
      if inp.strictCitation then
        -- VCF art. 3.6.0.0.6 § 3 lid 4 literally cites art. 2.9.5.0.1 lids 3 or 5 (not 4 or 6),
        -- while citing art. 3.6.0.0.6 § 3 lids 3 or 5 verbatim.
        inp.priorChainCarryover360
      else
        inp.priorChainCarryover360 + inp.priorChainCarryover295
    let pool := priorEligible + chainAdded
    let refund :=
      if !eligible then 0
      else min (min pool inp.newDutyPaid) proratedCap
    let mutNotes : List String :=
      (if !inp.priorPropertyInFlanders then
        ["4400 VCF art. 3.6.0.0.6 § 3 lid 2: prior property outside Flemish Region excluded from meeneembaarheid refund"]
       else []) ++
      (if inp.priorChainCarryover295 > 0 then
        ["4400 VCF art. 3.6.0.0.6 § 3 lid 4 cross-reference note: enacted text cites art. 2.9.5.0.1, derde of vijfde lid (non-Flemish exclusion / chain paragraph) rather than vierde of zesde lid (non-refund / cap); strictCitation=" ++ toString inp.strictCitation]
       else []) ++
      (if !eligible && inp.newDeedYear <= 2023 && !inp.isBuildingPlot && inp.priorSaleYear - inp.newDeedYear > 2 then
        ["4400 VCF art. 3.6.0.0.6 § 3 lid 1: 2-year resale window for a dwelling expired; only 5-year building-plot window remains open in 2026"]
       else [])
    { taxableBase := inp.newDutyPaid, taxpayerBase := inp.newDutyPaid, rateBp := 0,
      grossDuty := 0, credit := refund, refundable := true, due := -refund,
      proratedCap := proratedCap, modestHomeCredit := 0,
      portabilityEligible := eligible, notes := mutNotes }
  else
    -- Mode "verrekening": Flemish verkooprecht (VCF art. 2.9.4.1.1 / 2.9.4.2.11) +
    -- art. 2.9.5.0.5 § 1 modest-home credit OR art. 2.9.5.0.1 portability deduction
    let taxableBase := max inp.purchasePrice inp.marketValue
    let taxpayerBase := (taxableBase * inp.ownershipShareBp + 5000) / 10000
    let rateBp :=
      match inp.rateBpOpt with
      | some r => max 0 r
      | none =>
        if inp.electTransitional6Pct && inp.newDeedYear <= 2023 then 600
        else if inp.soleOwnHome then 200
        else 1200
    let grossDuty := (taxpayerBase * rateBp + 5000) / 10000
    let soleRate2Pct := inp.soleOwnHome && !(inp.electTransitional6Pct && inp.newDeedYear <= 2023) && rateBp == 200
    let modestLimit : Int := if inp.coreCityOrRand then 240000 else 220000
    let modestCredit :=
      if soleRate2Pct && taxableBase > 0 && taxableBase <= modestLimit then
        min grossDuty ((1867 * inp.ownershipShareBp + 5000) / 10000)
      else 0
    let capYear := inp.newDeedYear
    let proratedCap := (flemishPortabilityCap capYear * inp.ownershipShareBp) / 10000
    let deadlineOk :=
      match inp.withinDeadlineOpt with
      | some b => b
      | none => inp.newDeedYear >= inp.priorSaleYear && inp.newDeedYear - inp.priorSaleYear <= 2
    let portEligible :=
      inp.priorPropertyInFlanders &&
      inp.priorPrimaryResidence18m &&
      inp.newPrimaryResidenceCommitted &&
      !soleRate2Pct &&
      !inp.usedSoleHomeRate &&
      inp.priorDeedYear < 2022 &&
      inp.newDeedYear <= 2023 &&
      deadlineOk
    let portCredit :=
      if !portEligible then 0
      else if inp.strictCitation then
        -- Literal enacted VCF art. 2.9.5.0.1 lids 5-6:
        -- lid 5 cites art. 2.9.5.0.1 lids 3/5 (not 4/6) and art. 3.6.0.0.6 § 3 lids 3/5;
        -- lid 6 caps only "het eerste of het vierde lid", omitting lid 5 chain carryovers.
        if inp.priorChainCarryover360 > 0 then
          min (priorEligible + inp.priorChainCarryover360) grossDuty
        else
          min (min priorEligible proratedCap) grossDuty
      else
        let pool := priorEligible + inp.priorChainCarryover295 + inp.priorChainCarryover360
        min (min pool proratedCap) grossDuty
    let totalCredit := if soleRate2Pct then modestCredit else portCredit
    let mutNotes : List String :=
      (if inp.newDeedYear > 2023 && inp.priorDutyPaid > 0 then
        ["4400 VCF art. 2.9.5.0.1 lid 1: meeneembaarheid door verrekening applies only to new purchase authentic deeds executed on or before 2023-12-31; credit is EUR 0 for 2026 purchase deeds"]
       else []) ++
      (if !inp.priorPropertyInFlanders && inp.priorDutyPaid > 0 then
        ["4400 VCF art. 2.9.5.0.1 lid 3: prior property outside Flemish Region excluded from meeneembaarheid"]
       else []) ++
      (if (inp.priorChainCarryover295 > 0 || inp.priorChainCarryover360 > 0) && inp.newDeedYear <= 2023 then
        ["4400 VCF art. 2.9.5.0.1 lids 5-6 cross-reference note: lid 5 cites derde/vijfde lid instead of vierde/zesde lid and lid 6 caps eerste/vierde lid, omitting lid 5 chain carryover; strictCitation=" ++ toString inp.strictCitation]
       else [])
    { taxableBase := taxableBase, taxpayerBase := taxpayerBase, rateBp := rateBp,
      grossDuty := grossDuty, credit := totalCredit, refundable := false,
      due := grossDuty - totalCredit, proratedCap := proratedCap,
      modestHomeCredit := modestCredit, portabilityEligible := portEligible,
      notes := mutNotes }

def flemishPortabilityFamily : Family :=
  { name := "4400 Vlaams verkooprecht & meeneembaarheid (VCF art. 2.9.5.0.1 / 3.6.0.0.6 § 3)",
    covers := [.transactions],
    run := fun _ g _ =>
      match parseFlemishPortability? g with
      | none => []
      | some inp =>
        let r := computeFlemishPortability inp
        if !inp.newPropertyInFlanders then []
        else if inp.mode == PortabilityMode.teruggave then
          [charge .transactions
            "Vlaams verkooprecht — meeneembaarheid door teruggave (VCF art. 3.6.0.0.6 § 3)"
            r.taxpayerBase id (fun _ => 0)
            (credit := r.credit)
            (refundable := true)
            (event := "transfer")
            (level := .state)
            (statute := s!"VCF art. 3.6.0.0.6 § 3 (consolidated 2026-07-01) & Vlaamse Belastingdienst 2026 cap EUR {flemishPortabilityCap inp.priorSaleYear}; prorated cap EUR {r.proratedCap}; priorDeed={inp.priorDeedYear}, newDeed={inp.newDeedYear}, resale={inp.priorSaleYear}, plot={inp.isBuildingPlot}, strictCitation={inp.strictCitation}")]
        else
          [charge .transactions
            "Vlaams verkooprecht & meeneembaarheid door verrekening (VCF art. 2.9.4.1.1 / 2.9.4.2.11 / 2.9.5.0.1)"
            r.taxpayerBase id (fun _ => r.grossDuty)
            (credit := r.credit)
            (refundable := false)
            (event := "transfer")
            (level := .state)
            (statute := s!"VCF arts. 2.9.3.0.1, 2.9.4.1.1 (12%), 2.9.4.2.11 (2% sole home 2026 / 6% transitional <=2023), 2.9.5.0.5 § 1 (EUR 1,867 modest home <=220k/240k), 2.9.5.0.1 (meeneembaarheid <=2023-12-31); rateBp={r.rateBp}, proratedCap={r.proratedCap}, strictCitation={inp.strictCitation}")] }

def flemishPortabilityUnsupported (g : CanonGlobal) : List String :=
  match parseFlemishPortability? g with
  | none => []
  | some inp => (computeFlemishPortability inp).notes

-- Unit verification guards (#guard)
private def mkInp
    (mode : String := "verrekening") (price : Int := 0) (mkt : Int := 0)
    (sole : Bool := false) (core : Bool := false) (trans6 : Bool := false)
    (shareBp : Int := 10000) (priorDuty : Int := 0) (priorAdd : Int := 0)
    (carry295 : Int := 0) (carry360 : Int := 0) (newDuty : Int := 0)
    (priorYr : Int := 2019) (newYr : Int := 2026) (saleYr : Int := 2026)
    (plot : Bool := false) (inFlPrior : Bool := true) (inFlNew : Bool := true)
    (usedSole : Bool := false) (strict : Bool := false) : FlemishPortabilityInput :=
  { mode := PortabilityMode.ofString mode, purchasePrice := price, marketValue := mkt,
    soleOwnHome := sole, coreCityOrRand := core, electTransitional6Pct := trans6,
    rateBpOpt := none, ownershipShareBp := shareBp,
    priorDutyPaid := priorDuty, priorAdditionalDuties := priorAdd,
    priorChainCarryover295 := carry295, priorChainCarryover360 := carry360,
    newDutyPaid := newDuty, priorDeedYear := priorYr, newDeedYear := newYr,
    priorSaleYear := saleYr, isBuildingPlot := plot, withinDeadlineOpt := none,
    priorPropertyInFlanders := inFlPrior, newPropertyInFlanders := inFlNew,
    usedSoleHomeRate := usedSole, priorPrimaryResidence18m := true,
    newPrimaryResidenceCommitted := true, strictCitation := strict }

-- 1. 2026 general verkooprecht 12% on EUR 350,000, art. 2.9.5.0.1 credit = 0 (post-2023 sunset)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (price := 350000) (priorDuty := 20000) (newYr := 2026) (saleYr := 2025))).due == 42000
#guard (computeFlemishPortability (mkInp (price := 350000) (priorDuty := 20000) (newYr := 2026) (saleYr := 2025))).credit == 0

-- 2. 2026 sole own home 2% on EUR 350,000 -> EUR 7,000; modest home <= 220,000 -> 2% - 1,867
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (price := 350000) (sole := true) (newYr := 2026))).due == 7000
#guard (computeFlemishPortability (mkInp (price := 200000) (sole := true) (newYr := 2026))).due == 2133
#guard (computeFlemishPortability (mkInp (price := 230000) (sole := true) (core := true) (newYr := 2026))).due == 2733
#guard (computeFlemishPortability (mkInp (price := 230000) (sole := true) (core := false) (newYr := 2026))).due == 4600

-- 3. 2026 live teruggave (VCF art. 3.6.0.0.6 § 3): 2022/2023 building plot, prior home sold in 2026, cap EUR 16,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (priorDuty := 20000) (newDuty := 24000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := true))).due == -16000
-- 50% ownership share proration -> EUR 8,000
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (shareBp := 5000) (priorDuty := 20000) (newDuty := 12000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := true))).due == -8000
-- Dwelling (not building plot) sold in 2026 after 2023 deed (3 yrs > 2 yrs) -> EUR 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (priorDuty := 20000) (newDuty := 24000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := false))).due == 0
-- Aanvullende rechten excluded (20,000 gross - 8,000 additional = 12,000 eligible < 16,000 cap)
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (priorDuty := 20000) (priorAdd := 8000) (newDuty := 24000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := true))).due == -12000
-- Chain carryover from prior art. 2.9.5.0.1: purposive includes it (10k + 6k = 16k); strictCitation excludes it (10k)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (priorDuty := 10000) (carry295 := 6000) (newDuty := 24000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := true) (strict := false))).due == -16000
#guard (computeFlemishPortability (mkInp (mode := "teruggave") (priorDuty := 10000) (carry295 := 6000) (newDuty := 24000) (priorYr := 2018) (newYr := 2023) (saleYr := 2026) (plot := true) (strict := true))).due == -10000

-- 4. Transitional <=2023 verrekening (VCF art. 2.9.5.0.1): cap EUR 14,500 in 2023;
--    chain carryover from art. 3.6.0.0.6 § 3 under strictCitation=true bypasses lid 6 cap (capped only by gross duty lid 4)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeFlemishPortability (mkInp (price := 400000) (trans6 := true) (priorDuty := 18000) (carry360 := 10000) (priorYr := 2018) (newYr := 2023) (saleYr := 2022) (strict := false))).credit == 14500
#guard (computeFlemishPortability (mkInp (price := 400000) (trans6 := true) (priorDuty := 18000) (carry360 := 10000) (priorYr := 2018) (newYr := 2023) (saleYr := 2022) (strict := true))).credit == 24000

end BeGlobal.Y2026

import RoTax.Basic
import TaxKernel.Global2
import TaxKernel.Keys
import RoGlobal.Y2026.TableAnchorsLand

/-!
# Romania 2026: local land tax and historical monument built-footprint exemption (Codul fiscal art. 463, art. 464 alin. (2) lit. m), art. 464 alin. (3), art. 465)

## Primary statutory authority (verified held official copy, in force tax year 2026)
- Act: Legea nr. 227/2015 privind Codul fiscal (consolidated 2026-11-22 on Portal Legislativ)
- Official URL: https://legislatie.just.ro/Public/DetaliiDocument/171282
- Held official copy: global/y2026/research/src/ro/codfiscal_171282_20261122.html
- SHA256: 94caae61ffb20d9f037aefe57df7dabe769da19fa9bf2b2113a6bea988be6b80
- Rounding norm: HG nr. 1/2016 Normele metodologice de aplicare a Legii nr. 227/2015, Titlul IX pct. 11 lit. n)
  (exact halves / 50 bani rounded up to the next integer RON).

## Verbatim provisions (2026)
- Art. 463 alin. (1):
  "Orice persoană care are în proprietate teren situat în România datorează pentru acesta un impozit anual,
  exceptând cazurile în care în prezentul titlu se prevede altfel."
- Art. 463 alin. (2) (Legea nr. 239/2025 art. XII pct. 34, eff. 01-01-2026):
  Public-domain land leased/concessioned/given in administration or use to non-public entities owes `taxa pe teren`
  under conditions similar to `impozitul pe teren`.
- Art. 464 alin. (2) lit. m) (Legea nr. 239/2025 art. XII pct. 36, M.Of. 1160/15.12.2025, eff. 01-01-2026):
  "(2) Consiliile locale/Consiliul General al Municipiului București pot/poate hotărî să acorde scutirea sau
  reducerea impozitului/taxei pe teren datorat/datorate pentru: ...
  m) suprafețele construite ale terenurilor aferente clădirilor clasate ca monumente istorice, de arhitectură sau
  arheologice, prevăzute la art. 456 alin. (2) lit. t), indiferent de titularul dreptului de proprietate sau de
  administrare, cu excepția terenurilor care sunt folosite pentru activități economice."
- Broken cross-reference in force in 2026 — Art. 456 alin. (2) (rewritten by Legea nr. 239/2025 art. XII pct. 24,
  M.Of. 1160/15.12.2025, eff. 01-01-2026, and supplemented by OUG nr. 89/2025 art. VI pct. 2, M.Of. 1203/24.12.2025,
  eff. 01-01-2026):
  Art. 456 alin. (2) contains letters a) through ș) only (lit. r) covers monuments without a renovated facade during
  renovation works + 2 years; lit. s) covers monuments with a renovated facade for 2 years; lit. ș) covers
  non-monument protected-zone buildings for 2 years). There is NO art. 456 alin. (2) lit. t) in force in 2026.
- Art. 464 alin. (3) (OUG nr. 78/2025 art. I pct. 1, M.Of. 1172/17.12.2025, eff. 01-01-2026):
  "Scutirea sau reducerea se aplică persoanelor care dețin documente justificative ce sunt depuse la organul fiscal
  local în termenul stabilit prin hotărârea consiliului local/Consiliului General al Municipiului București și care
  și-au îndeplinit obligația de plată a impozitului/taxei pentru anul fiscal anterior în termenele prevăzute de lege,
  începând cu data de 1 ianuarie a anului fiscal următor celui în care a fost emisă hotărârea consiliului
  local/Consiliului General al Municipiului București."
- Art. 465 alin. (2) (intravilan, terenuri cu construcții — statutory lei/ha table, subject to art. 491(1) annual
  indexation and art. 489(2) local surcharge up to 100% by local council resolution):
  Zone A: Rank 0 8282-20706, I 6878-17194, II 6042-15106, III 5236-13090, IV 711-1788, V 569-1422;
  Zone B: Rank 0 6878-17194, I 5199-12998, II 4215-10538, III 3558-8894, IV 569-1422, V 427-1068;
  Zone C: Rank 0 5199-12998, I 3558-8894, II 2668-6670, III 1690-4226, IV 427-1068, V 284-710;
  Zone D: Rank 0 3558-8894, I 1690-4226, II 1410-3526, III 984-2439, IV 278-696, V 142-356.
- Art. 465 alin. (7) row 1 (Legea nr. 239/2025 art. XII pct. 39, eff. 01-01-2026; extravilan, teren cu construcții):
  60-83 lei/ha multiplied by the art. 457 alin. (6) correction coefficient (Rank 0..V x Zone A..D: 2.60 down to 0.90).
- Art. 466 alin. (1): annual land tax is owed by the owner on 31 December of the previous fiscal year.
- Art. 467 alin. (2): optional early-payment bonus (`bonificație`) up to 10% set by local council resolution for
  full payment by 31 March.

## Conditions modelled
1. Situs & prior-year ownership (art. 463(1)-(2), art. 466(1)): `inRomania` (Bool, default `true`),
   `ownedPreviousDec31` (Bool, default `true`), `isPublicDomainTax` (Bool, default `false` for `impozit pe teren`,
   `true` for `taxa pe teren` on public-domain land).
2. Owner/administrator neutrality (art. 464(2)(m)): applies to both households/individuals and companies.
3. Built-upon footprint limitation (`suprafețele construite`): exemption/reduction applies ONLY to `builtAreaSqm`
   (clamped to `[0, totalAreaSqm]`); unbuilt area (`totalAreaSqm - builtAreaSqm`) remains fully taxable.
4. Historical/architectural/archaeological monument status: `isHistoricalMonument` (Bool, default `false`).
5. Economic-activity exclusion (`cu excepția terenurilor care sunt folosite pentru activități economice`):
   `usedForEconomicActivity` (Bool, default `false`) and optional `economicUsePct` (Int 0..100). If
   `usedForEconomicActivity == true` and `economicUsePct` is omitted, 100% is excluded from relief.
6. Local council discretionary resolution (art. 464(2), art. 489^1): `councilExemptionGranted` (Bool, default `false`)
   and `councilReductionPct` (Int 0..100, default `100` when granted).
7. Procedural and prior-year payment prerequisites (art. 464(3)): `docsSubmittedOnTime` (Bool, default `true`),
   `priorYearTaxPaidOnTime` (Bool, default `true`), `resolutionPriorYear` (Bool, default `true`).
8. Repealed `art. 456(2)(t)` cross-reference (`art456RefMode` input flag):
   - `"strict_repealed"` (default, literal 2026 text): because `art. 456(2)(t)` does not exist in 2026, the
     cross-reference fails and 0 relief is granted; an explicit statutory note is emitted.
   - `"teleological_grant"`: applies the local council exemption/reduction to listed monuments despite the
     repealed `art. 456(2)(t)` citation (enables exact side-by-side quantification of the drafting fault).
   - `"analogous_456_2_r_s"`: applies relief only when `within456rsWindow == true` (active 2026 art. 456(2)(r)/(s)
     facade-renovation window).
9. Optional art. 467(2) early-payment bonus: `earlyPaymentBonusPct` (Int 0..10, default `0`).
10. Not modelled: municipal 5% aggregate exemption budget cap (art. 489^1), mandatory art. 464(1) / (2^4)-(2^6)
    exemptions (e.g. disability/mountain-area reductions), intravilan non-built agricultural land tables (art. 465(4)-(5)).

## New input keys (all optional; absent => zero charges, existing lines unchanged)
- Top-level (or inside `household` / `company`) `roLandParcels`: array of parcel objects:
  - `id` (String, optional label)
  - `municipality` (String, optional sub-national place name)
  - `location` (String, default `"intravilan"`; `"extravilan"` uses art. 465(7) x art. 457(6))
  - `rank` (String, default `"0"`; `"0"`, `"I"`, `"II"`, `"III"`, `"IV"`, `"V"`)
  - `zone` (String, default `"A"`; `"A"`, `"B"`, `"C"`, `"D"`)
  - `totalAreaSqm` (Int, m²; alias `areaSqm`; defaults to `builtAreaSqm` if omitted)
  - `builtAreaSqm` (Int, m² built-upon footprint; clamped to `[0, totalAreaSqm]`; defaults to `totalAreaSqm` if omitted)
  - `rateLeiPerHa` (Int, optional explicit local council rate in RON/ha; fallback `localRates.landTax.rate`, else
    statutory art. 465(2)/(7) table bound selected by `tableBound`: `"min"` (default), `"max"`, or `"mid"`)
  - `inRomania` (Bool, default `true`)
  - `ownedPreviousDec31` (Bool, default `true`)
  - `isPublicDomainTax` (Bool, default `false`)
  - `isHistoricalMonument` (Bool, default `false`)
  - `usedForEconomicActivity` (Bool, default `false`)
  - `economicUsePct` (Int 0..100, optional; defaults to 100 if `usedForEconomicActivity == true`, else 0)
  - `councilExemptionGranted` (Bool, default `false`)
  - `councilReductionPct` (Int 0..100, default `100`)
  - `docsSubmittedOnTime` (Bool, default `true`)
  - `priorYearTaxPaidOnTime` (Bool, default `true`)
  - `resolutionPriorYear` (Bool, default `true`)
  - `art456RefMode` (String, default `"strict_repealed"`; `"teleological_grant"` | `"analogous_456_2_r_s"`)
  - `within456rsWindow` (Bool, default `false`; used only when `art456RefMode == "analogous_456_2_r_s"`)
  - `earlyPaymentBonusPct` (Int 0..10, default `0`; art. 467(2))
-/

namespace RoGlobal.Y2026.Req87MonumentLandTax
open Lean TaxKernel TaxKernel.Global

private def pos (x : Int) : Int := if x > 0 then x else 0

private def clamp (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

/-- HG nr. 1/2016 Titlul IX pct. 11 lit. n): exact halves (50 bani) round up to the next integer RON. -/
def roundHalfUp (numerator denominator : Int) : Int :=
  if denominator ≤ 0 || numerator ≤ 0 then 0
  else (2 * numerator + denominator) / (2 * denominator)

private def intOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (n.mantissa * (10 : Int) ^ 0 / (10 : Int) ^ n.exponent)
  | _ => none

private def boolFld (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def strFld (j : Json) (k : String) (d : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def trimWs (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

private def normUpper (s : String) : String := (trimWs s).toUpper
private def normLower (s : String) : String := (trimWs s).toLower

/-- Statutory art. 465 alin. (2) table (lei/ha, min and max) for intravilan `terenuri cu construcții`. -/
def art465_2Rows : List ((String × String) × (Int × Int)) := [
  (("A", "0"), (8282, 20706)),
  (("A", "I"), (6878, 17194)),
  (("A", "II"), (6042, 15106)),
  (("A", "III"), (5236, 13090)),
  (("A", "IV"), (711, 1788)),
  (("A", "V"), (569, 1422)),
  (("B", "0"), (6878, 17194)),
  (("B", "I"), (5199, 12998)),
  (("B", "II"), (4215, 10538)),
  (("B", "III"), (3558, 8894)),
  (("B", "IV"), (569, 1422)),
  (("B", "V"), (427, 1068)),
  (("C", "0"), (5199, 12998)),
  (("C", "I"), (3558, 8894)),
  (("C", "II"), (2668, 6670)),
  (("C", "III"), (1690, 4226)),
  (("C", "IV"), (427, 1068)),
  (("C", "V"), (284, 710)),
  (("D", "0"), (3558, 8894)),
  (("D", "I"), (1690, 4226)),
  (("D", "II"), (1410, 3526)),
  (("D", "III"), (984, 2439)),
  (("D", "IV"), (278, 696)),
  (("D", "V"), (142, 356))]

-- provenance: statute (expected table parsed from the official source law/cf_20261211.txt (Codul fiscal consolidated 11.12.2026, legislatie.just.ro;
-- sha256 in RoGlobal/Y2026/TableAnchorsLand.lean); parser the build tools)
/-- All 24 cells (zones A-D x ranks 0-V, lei/ha min and max) are Codul fiscal art. 465 alin. (2) as printed in the 2026 consolidated text. -/
theorem art465_2Rows_matches_source : art465_2Rows = RoTableAnchors.expectedArt465_2 := by
  decide +kernel

/-- Lookup of the normalised zone and rank in `art465_2Rows`; any other pair reads as zone A, rank 0 (as before). -/
def art465_2Range (zone rank : String) : Int × Int :=
  (art465_2Rows.lookup (normUpper zone, normUpper rank)).getD (8282, 20706)

/-- Statutory art. 457 alin. (6) correction coefficients (in hundredths) used by art. 465 alin. (7) for extravilan. -/
def art457_6Rows : List ((String × String) × Int) := [
  (("A", "0"), 260),
  (("A", "I"), 250),
  (("A", "II"), 240),
  (("A", "III"), 230),
  (("A", "IV"), 110),
  (("A", "V"), 105),
  (("B", "0"), 250),
  (("B", "I"), 240),
  (("B", "II"), 230),
  (("B", "III"), 220),
  (("B", "IV"), 105),
  (("B", "V"), 100),
  (("C", "0"), 240),
  (("C", "I"), 230),
  (("C", "II"), 220),
  (("C", "III"), 210),
  (("C", "IV"), 100),
  (("C", "V"), 95),
  (("D", "0"), 230),
  (("D", "I"), 220),
  (("D", "II"), 210),
  (("D", "III"), 200),
  (("D", "IV"), 95),
  (("D", "V"), 90)]

-- provenance: statute (expected table parsed from the official source law/cf_20261211.txt (Codul fiscal consolidated 11.12.2026, legislatie.just.ro;
-- sha256 in RoGlobal/Y2026/TableAnchorsLand.lean); parser the build tools)
/-- All 24 correction coefficients (zones A-D x ranks 0-V, in hundredths) are Codul fiscal art. 457 alin. (6) as printed in the 2026 consolidated text. -/
theorem art457_6Rows_matches_source : art457_6Rows = RoTableAnchors.expectedArt457_6 := by
  decide +kernel

/-- Lookup of the normalised zone and rank in `art457_6Rows`; any other pair reads as zone A, rank 0 (as before). -/
def art457_6CoeffHundredths (zone rank : String) : Int :=
  (art457_6Rows.lookup (normUpper zone, normUpper rank)).getD 260

/-- Statutory art. 465 alin. (7) row 1 (`Teren cu construcții`, Legea 239/2025 art. XII pct. 39, 2026) range in lei/ha. -/
def art465_7BuiltRange : Int × Int := (60, 83)

private def localRatesLandTax (raw : Json) : Option Int :=
  match raw.getObjVal? TaxKernel.K.«localRates».name with
  | .ok lr =>
    match lr.getObjVal? TaxKernel.K.«landTax».name with
    | .ok lt => intOpt lt "rate"
    | _ => none
  | _ => none

private def parcelsOf (g : CanonGlobal) : List Json :=
  let getArr (j : Json) : List Json :=
    match j.getObjVal? TaxKernel.K.«roLandParcels».name with
    | .ok (.arr a) => a.toList
    | _ => []
  let top := getArr g.raw
  if !top.isEmpty then top else
  let hh := match g.raw.getObjVal? TaxKernel.K.«household».name with | .ok h => getArr h | _ => []
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => getArr c | _ => []
  hh ++ co

/-- How the repealed cross-reference to art. 456 alin. (2) lit. t) is read (module doc, item 8): `strict_repealed` (the
reference points nowhere, no relief), `teleological_grant`, `analogous_456_2_r_s`. L057 (reviewer D4 2026-12-12): was a
String matched on literals; a value outside the list is `other`, which allows no relief (as before) and is named in
the statute line. -/
inductive Art456RefMode where
  | strictRepealed | teleologicalGrant | analogous456rs | other (text : String)
  deriving Repr, BEq, Inhabited

def Art456RefMode.ofString : String → Art456RefMode
  | "strict_repealed" => .strictRepealed | "teleological_grant" => .teleologicalGrant
  | "analogous_456_2_r_s" => .analogous456rs | s => .other s

def Art456RefMode.name : Art456RefMode → String
  | .strictRepealed => "strict_repealed" | .teleologicalGrant => "teleological_grant"
  | .analogous456rs => "analogous_456_2_r_s" | .other s => s

instance : ToString Art456RefMode := ⟨Art456RefMode.name⟩

structure ParcelResult where
  taxable : Bool
  isExtravilan : Bool
  isPublicDomainTax : Bool
  totalAreaSqm : Int
  builtAreaSqm : Int
  rateLeiPerHa : Int
  rateFromTable : Bool
  coeffHundredths : Int
  gross : Int
  exemptionRelief : Int
  bonusRelief : Int
  due : Int
  refFaultTriggered : Bool
  art456RefMode : Art456RefMode
  municipality : String
  rank : String
  zone : String
  deriving BEq, Repr

/-- Exact 2026 parcel land tax and art. 464 alin. (2) lit. m) exemption calculation. -/
def evalParcel (fallbackRate : Option Int) (p : Json) : ParcelResult :=
  let inRo := boolFld p "inRomania" true
  let owned := boolFld p "ownedPreviousDec31" true
  let isPubTax := boolFld p "isPublicDomainTax" false
  let loc := normLower (strFld p "location" "intravilan")
  let isExtra := loc == "extravilan"
  let rank := normUpper (strFld p "rank" "0")
  let zone := normUpper (strFld p "zone" "A")
  let muni := strFld p "municipality" ""
  let builtOpt := intOpt p "builtAreaSqm"
  let totalRaw := match intOpt p "totalAreaSqm" with
    | some v => v
    | none => match intOpt p "areaSqm" with
      | some v => v
      | none => builtOpt.getD 0
  let totalArea := pos totalRaw
  let builtArea := clamp (builtOpt.getD totalArea) 0 totalArea
  let (rMin, rMax) := if isExtra then art465_7BuiltRange else art465_2Range zone rank
  let (rate, fromTbl) :=
    match intOpt p "rateLeiPerHa" with
    | some r => (pos r, false)
    | none =>
      match fallbackRate with
      | some r => (pos r, false)
      | none =>
        match normLower (strFld p "tableBound" "min") with
        | "max" => (rMax, true)
        | "mid" => ((rMin + rMax) / 2, true)
        | _     => (rMin, true)
  let coeff := if isExtra then art457_6CoeffHundredths zone rank else 100
  let refMode := Art456RefMode.ofString (normLower (strFld p "art456RefMode" "strict_repealed"))
  if !inRo || (!owned && !isPubTax) || totalArea == 0 || rate == 0 then
    { taxable := false, isExtravilan := isExtra, isPublicDomainTax := isPubTax,
      totalAreaSqm := totalArea, builtAreaSqm := builtArea, rateLeiPerHa := rate,
      rateFromTable := fromTbl, coeffHundredths := coeff,
      gross := 0, exemptionRelief := 0, bonusRelief := 0, due := 0,
      refFaultTriggered := false, art456RefMode := refMode,
      municipality := muni, rank := rank, zone := zone }
  else
    -- Gross tax: intravilan = area * rate / 10,000; extravilan = area * rate * coeff / 1,000,000
    let grossNum := if isExtra then totalArea * rate * coeff else totalArea * rate
    let grossDen : Int := if isExtra then 1000000 else 10000
    let grossTax := roundHalfUp grossNum grossDen
    -- Art. 464(2)(m) & art. 464(3) eligibility
    let isMonument := boolFld p "isHistoricalMonument" false
    let usedEcon := boolFld p "usedForEconomicActivity" false
    let econPct := match intOpt p "economicUsePct" with
      | some v => clamp v 0 100
      | none => if usedEcon then 100 else 0
    let nonEconShare := 100 - econPct
    let councilGranted := boolFld p "councilExemptionGranted" false
    let redPct := if councilGranted then clamp (intOpt p "councilReductionPct" |>.getD 100) 0 100 else 0
    let docsOk := boolFld p "docsSubmittedOnTime" true
    let priorPaidOk := boolFld p "priorYearTaxPaidOnTime" true
    let resPriorOk := boolFld p "resolutionPriorYear" true
    let within456rs := boolFld p "within456rsWindow" false
    let substantiveOk :=
      isMonument && councilGranted && redPct > 0 && builtArea > 0 && nonEconShare > 0
      && docsOk && priorPaidOk && resPriorOk
    let refAllows :=
      match refMode with
      | .teleologicalGrant => true
      | .analogous456rs => within456rs
      | _ => false -- "strict_repealed": art. 456 alin. (2) lit. t) does not exist in 2026
    let faultTriggered := substantiveOk && !refAllows
    let afterExempt :=
      if substantiveOk && refAllows then
        -- Exact taxable fraction after removing (builtArea * nonEconShare * redPct / 10,000)
        let netAreaScaled := totalArea * 10000 - builtArea * nonEconShare * redPct
        let netNum := if isExtra then netAreaScaled * rate * coeff else netAreaScaled * rate
        let netDen := grossDen * 10000
        roundHalfUp netNum netDen
      else grossTax
    let exemptRelief := pos (grossTax - afterExempt)
    let bonusPct := clamp (intOpt p "earlyPaymentBonusPct" |>.getD 0) 0 10
    let dueAfterBonus :=
      if bonusPct > 0 && afterExempt > 0 then
        afterExempt - roundHalfUp (afterExempt * bonusPct) 100
      else afterExempt
    let bonusRelief := pos (afterExempt - dueAfterBonus)
    { taxable := true, isExtravilan := isExtra, isPublicDomainTax := isPubTax,
      totalAreaSqm := totalArea, builtAreaSqm := builtArea, rateLeiPerHa := rate,
      rateFromTable := fromTbl, coeffHundredths := coeff,
      gross := grossTax, exemptionRelief := exemptRelief, bonusRelief := bonusRelief,
      due := dueAfterBonus, refFaultTriggered := faultTriggered, art456RefMode := refMode,
      municipality := muni, rank := rank, zone := zone }

/-- Charges for all supplied `roLandParcels`; returns `[]` when absent. -/
def charges (g : CanonGlobal) : List Charge :=
  let ps := parcelsOf g
  if ps.isEmpty then [] else
  let fbRate := localRatesLandTax g.raw
  (List.range ps.length).foldl (fun acc i =>
    let p := ps.getD i Json.null
    let r := evalParcel fbRate p
    if !r.taxable then acc else
    let pid := strFld p "id" s!"parcel{i + 1}"
    let label := if r.isPublicDomainTax then "Taxa pe teren" else "Impozit pe teren"
    let placeNote := if r.municipality == "" then s!"rang {r.rank}, zona {r.zone}"
      else s!"{r.municipality}, rang {r.rank}, zona {r.zone}"
    let baseArt := if r.isExtravilan then "art. 465 alin. (7), art. 457 alin. (6)" else "art. 465 alin. (2)"
    let refNote :=
      if r.refFaultTriggered then
        "; art. 464 alin. (2) lit. m) scutire neaplicată în lectura literală 2026 (trimitere la art. 456 alin. (2) lit. t) abrogat/inexistent după Legea 239/2025)"
      else if r.exemptionRelief > 0 then
        s!"; art. 464 alin. (2) lit. m), alin. (3) scutire/reducere suprafață construită monument istoric ({r.art456RefMode})"
      else ""
    let totalCredit := r.exemptionRelief + r.bonusRelief
    acc ++ [{ oecd := .propertyRecurrent
              tax := s!"{label} ({placeNote})"
              event := s!"land:{pid}"
              level := .local
              bearer := .entity
              base := r.totalAreaSqm
              relieved := if r.gross > 0 then roundHalfUp (r.totalAreaSqm * r.due) r.gross else 0
              gross := r.gross
              credit := totalCredit
              due := r.due
              statute := s!"Legea 227/2015 (Codul fiscal, 2026) art. 463, {baseArt}, art. 466 alin. (1){refNote}; HG 1/2016 Titlul IX pct. 11 lit. n)" }]) []

/-- Statutory cross-reference and local-rate notes; returns `[]` when no `roLandParcels` are supplied. -/
def unsupported (g : CanonGlobal) : List String :=
  let ps := parcelsOf g
  if ps.isEmpty then [] else
  let fbRate := localRatesLandTax g.raw
  let evals := ps.map (evalParcel fbRate)
  let hasFault := evals.any (fun r => r.refFaultTriggered)
  let hasTeleo := evals.any (fun r => r.exemptionRelief > 0 && r.art456RefMode == .teleologicalGrant)
  let hasTableFallback := evals.any (fun r => r.taxable && r.rateFromTable)
  (if hasFault then
    ["4100 2026 art. 464 alin. (2) lit. m): local council exemption/reduction for built-upon land under listed historical, architectural or archaeological monuments cross-references art. 456 alin. (2) lit. t), which does not exist in force in 2026 after art. 456 alin. (2) was rewritten to letters a)-ș) by Legea 239/2025 art. XII pct. 24 and OUG 89/2025 art. VI pct. 2. Under the literal 2026 text (default art456RefMode=\"strict_repealed\"), 0 exemption is applied; use art456RefMode=\"teleological_grant\" (or \"analogous_456_2_r_s\" with within456rsWindow=true) for comparative readings."]
   else [])
  ++ (if hasTeleo then
    ["4100 2026 art. 464 alin. (2) lit. m): evaluated under art456RefMode=\"teleological_grant\", applying the local council resolution to the non-economic built-upon footprint notwithstanding the broken cross-reference to non-existent art. 456 alin. (2) lit. t). Municipal 5% aggregate exemption ceiling (art. 489^1) is not verified by parcel inputs."]
   else [])
  ++ (if hasTableFallback then
    ["4100 2026 art. 465 alin. (2)/(7)/(9): explicit municipality rateLeiPerHa was not supplied; statutory unindexed table bound (tableBound) was used. Under art. 491(1) and art. 489(2), actual 2026 local council resolutions may index art. 465(2) rates and add up to 100% surcharges."]
   else [])

/-- Standalone 2026 charge family (`covers := []` so `covered`/`notModelled` remain unchanged on all existing lines). -/
def family : Family :=
  { name := "4100 Impozit/taxa pe teren — terenuri cu construcții și scutirea locală monumente istorice (art. 463, 464 alin. (2) lit. m), 465)"
    covers := []
    run := fun _ g _ => charges g }

-- Unit guards (exact 2026 statutory arithmetic)
private def mkP (fs : List (String × Json)) : Json := Json.mkObj fs

-- 1. Bucharest Rank 0 Zone A monument (250 m² built = total, 18,000 lei/ha -> gross 450 RON):
--    strict literal 2026 text (broken art. 456(2)(t) ref) -> 0 exemption, 450 RON due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("rank", toJson "0"), ("zone", toJson "A"),
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true)
  ]); r.gross == 450 && r.exemptionRelief == 0 && r.due == 450 && r.refFaultTriggered)

-- 2. Same parcel under teleological_grant -> 450 RON relief, 0 RON due (quantifies 450 RON/yr drafting fault)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("rank", toJson "0"), ("zone", toJson "A"),
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 450 && r.exemptionRelief == 450 && r.due == 0 && !r.refFaultTriggered)

-- 3. Built-footprint limit (`suprafețele construite`): 500 m² total, 250 m² built -> only 250 m² exempt (450 due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("totalAreaSqm", toJson (500 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 900 && r.exemptionRelief == 450 && r.due == 450)

-- 4. Economic-activity exclusion (100% economic) -> 0 exemption even under teleological_grant
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("usedForEconomicActivity", toJson true), ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 450 && r.exemptionRelief == 0 && r.due == 450)

-- 5. Partial economic use (40% economic, 60% non-economic) -> 270 relief, 180 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("usedForEconomicActivity", toJson true), ("economicUsePct", toJson (40 : Int)),
    ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 450 && r.exemptionRelief == 270 && r.due == 180)

-- 6. Art. 464(3) prior-year tax unpaid -> 0 exemption
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("priorYearTaxPaidOnTime", toJson false), ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 450 && r.exemptionRelief == 0 && r.due == 450)

-- 7. No local council resolution -> 0 exemption
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("builtAreaSqm", toJson (250 : Int)),
    ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson false),
    ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 450 && r.exemptionRelief == 0 && r.due == 450)

-- 8. Extravilan art. 465(7) x art. 457(6): Rank II Zone B (coeff 2.30), 80 lei/ha, 10,000 m² total, 5,000 m² built
--    gross = 184 RON; teleological_grant -> 92 relief, 92 due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("location", toJson "extravilan"), ("rank", toJson "II"), ("zone", toJson "B"),
    ("totalAreaSqm", toJson (10000 : Int)), ("builtAreaSqm", toJson (5000 : Int)),
    ("rateLeiPerHa", toJson (80 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("art456RefMode", toJson "teleological_grant")
  ]); r.gross == 184 && r.exemptionRelief == 92 && r.due == 92)

-- 9. Analogous art. 456(2)(r)/(s) mode: false -> 0 relief; true -> full 450 relief
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r1 := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("art456RefMode", toJson "analogous_456_2_r_s"), ("within456rsWindow", toJson false)
  ]); let r2 := evalParcel none (mkP [
    ("totalAreaSqm", toJson (250 : Int)), ("rateLeiPerHa", toJson (18000 : Int)),
    ("isHistoricalMonument", toJson true), ("councilExemptionGranted", toJson true),
    ("art456RefMode", toJson "analogous_456_2_r_s"), ("within456rsWindow", toJson true)
  ]); r1.due == 450 && r1.refFaultTriggered && r2.due == 0 && !r2.refFaultTriggered)

-- 10. Statutory table fallback (Rank 0 Zone A max = 20,706 lei/ha) + HG 1/2016 half-up rounding:
--     250 m² * 20,706 / 10,000 = 517.65 -> rounds to 518 RON
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (let r := evalParcel none (mkP [
    ("rank", toJson "0"), ("zone", toJson "A"),
    ("totalAreaSqm", toJson (250 : Int)), ("tableBound", toJson "max")
  ]); r.rateLeiPerHa == 20706 && r.rateFromTable && r.gross == 518 && r.due == 518)

end RoGlobal.Y2026.Req87MonumentLandTax

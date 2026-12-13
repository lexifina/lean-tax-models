import ChGlobal.Y2026.Cantons
import TaxKernel.Keys

/-!
# Switzerland 2026: Valais (VS) cantonal wealth tax schedule (SGS 642.1, Art. 58–60)


Sub-national level and place: Canton of Valais / Kanton Wallis (`CH-VS`), cantonal level (`level := .state`), tax year 2026.

## Official statutory sources (in force 2026-01-01)
1. **German official text (held copy)**: `exchange/law/CH/ch_vs_stg_642_1_current_2026.json`
   - Canonical URL: `https://lex.vs.ch/app/de/texts_of_law/642.1`
   - Statute: Steuergesetz (StG) des Kantons Wallis (SGS 642.1), Version 3446 (`version_uid: 5e8ded0291871ff9fbbda86705ed1dda`),
     Beschlussdatum 2024-09-12, in force since `2026-01-01`.
   - SHA-256: `55b20bf9a87b88212e98f4f5a3b0e3a4d463ab57dff8e6214886310fb91cf51f`.
2. **French official text (fetched 2026-12-04)**: `https://lex.vs.ch/api/fr/texts_of_law/642.1`
   - Canonical URL: `https://lex.vs.ch/app/fr/texts_of_law/642.1`
   - Statute: Loi fiscale (LF) du canton du Valais (RS/VS 642.1), Version 3446, in force since `2026-01-01`.
   - SHA-256 (fetched response): `53c99b7c0800405222bbc97cd3be56e71640f0b24eb0d649266d6d526d776da8`.
3. **Cantonal Steuerfuss / coefficient (2026)**: ESTV official 2026 simple-rate table
   (`jobs/mfx09/estv_simple_rates2026.json.gz`, CantonID 24 / VS, Sion): `FortuneRateCanton = 100` (100%, Art. 237 StG VS default).

## Operative statutory text (2026)
- **Art. 58 Abs. 1 StG VS (Passiven)**:
  "Schulden, für die ein Steuerpflichtiger allein haftet, werden in vollem Umfange berücksichtigt..."
- **Art. 59 Abs. 1 StG VS (Steuerabzüge)** (not indexed under Art. 236 StG VS):
  "Für die Steuerberechnung werden vom Reinvermögen abgezogen:
   a) für Ehepaare sowie für Personen, die Anspruch auf den Kinderabzug nach Artikel 31 Absatz 1 Buchstabe b StG haben: 90'000 Franken;
   abis) bei Personen, die in einem Konkubinat leben, wird der unter Buchstabe a vorgesehene Gesamtabzug von 90'000 Franken je zur Hälfte unter diesen aufgeteilt;
   b) für andere Personen: 45'000 Franken."
- **Art. 60 Abs. 1 StG VS (Steuersätze — Vollsatz on entire taxable wealth)**:
  "Die Vermögenssteuer beträgt:" 25 brackets from `1'000 bis 10'000` (`1.0‰`, Steuer `10`) up to `1'901'000 bis 2'000'000` (`3.0‰`, Steuer `6'000`)
  and `2'001'000 und mehr` (`3.0‰`).
  Bilingual text discrepancy on class `1'601'000 bis 1'700'000` / `Fr. 1'601'000 à 1'700'000`:
  - German text: `2.85` per mille, Steuer `4'845` (`1'700'000 × 2.85‰ = 4'845`).
  - French text: `2.8` per mille, Produit de l'impôt `Fr. 4'845` (internal contradiction: `1'700'000 × 2.8‰ = 4'760 ≠ 4'845`).
- **Art. 60 Abs. 2 StG VS (Rounding)**:
  DE: "Restbeträge von weniger als Franken 1000 fallen für die Festsetzung des steuerbaren Vermögens ausser Betracht."
  FR: "Les fractions inférieures à 1'000 francs sont abandonnées."

## Conditions checklist
| Statutory condition | Status |
|---|---|
| Canton of Valais residence (`CH-VS` / `VS`) | Modelled (`Cantons.canton g == "VS"`) |
| Natural person / household (`entity == .household`) | Modelled |
| Debt deduction (Art. 58 Abs. 1) | Modelled (`assets[].value - assets[].debt`, or `wealth` net of explicit `debt`/`debts`) |
| Art. 59 Abs. 1 lit. a (`90'000` married or qualifying child under Art. 31(1)(b)) | Modelled (`household.married || !household.children.isEmpty`) |
| Art. 59 Abs. 1 lit. a^bis (concubinage split `45'000` each) | Input flag (`concubinage` / `vsConcubinage`) |
| Art. 59 Abs. 1 lit. b (`45'000` other taxpayers) | Modelled |
| Art. 59 Abs. 3 (partial-year / partial liability proration) | Not modelled (full-year resident assumed) |
| Art. 60 Abs. 1 bilingual rate (`2.85‰` DE default vs `2.80‰` FR literal) | Input flag (`vsTextLanguage` / `textLanguage`: `"de"` default, `"fr"` literal FR rate) |
| Art. 60 Abs. 2 (`CHF 1'000` floor rounding) | Modelled (`toMultiple .down 1000`) |
| Art. 237 cantonal Steuerfuss adjustment (±20% by Grand Council decree; 2026 = 100%) | Input flag (`vsCantonSteuerfussPct`, default `100`) |
| Art. 179 municipal wealth tax (municipal coefficient 1.0–1.5) & church tax | Not modelled (cantonal schedule only; noted in `unsupported`) |

## Input keys read
- Existing keys: `region` / `canton` (via `Cantons.canton`), `household.adults[].wealth`, `household.wealth`, `wealth`,
  `household.debt` / `household.debts`, `assets` (`value - debt` fallback when explicit `wealth` is absent),
  `household.married`, `household.children`, `chTaxableFortune` (already-deducted taxable wealth override).
- Optional new input keys (on top-level or `household`):
  - `vsTextLanguage` (alias `textLanguage`): `"de"` (default: `2.85‰` on `1'601'000..1'700'000`, matching statutory `4'845` column) or `"fr"` (`2.80‰` literal French text rate).
  - `vsCantonSteuerfussPct`: integer percentage for Art. 237 cantonal multiplier (default `100`).
  - `vsConcubinage` (alias `concubinage`): boolean for Art. 59 Abs. 1 lit. a^bis half-deduction (`45'000`).
-/

namespace ChGlobal.Y2026.Req89VsWealth
open TaxKernel TaxKernel.Global Lean

private def intKey (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok v => (v.getInt?).toOption.getD 0
  | .error _ => 0

private def boolKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok v => (v.getBool?).toOption.getD false
  | .error _ => false

private def strKey (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok v => (v.getStr?).toOption.getD ""
  | .error _ => ""

private def adultsJson (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs => xs.toList
  | _ => []

/-- True when the caller explicitly selects the French statutory text (`2.8‰` on 1'601'000..1'700'000). -/
def useFrenchText (g : CanonGlobal) : Bool :=
  let s := [strKey g.raw "vsTextLanguage", strKey g.household.raw "vsTextLanguage",
            strKey g.raw "textLanguage", strKey g.household.raw "textLanguage"].find? (· != "")
  match s with
  | some v => v.toLower == "fr" || v.toLower == "french"
  | none => false

/-- Cantonal wealth tax multiplier in percent (Art. 237 StG VS; 2026 official ESTV value: 100%). -/
def cantonSteuerfussPct (g : CanonGlobal) : Int :=
  let p := intKey g.raw "vsCantonSteuerfussPct"
  let p := if p > 0 then p else intKey g.household.raw "vsCantonSteuerfussPct"
  if p > 0 then p else 100

/-- Net wealth (Reinvermögen) before Art. 59 deduction: explicit `wealth` inputs (adults + household + top-level, less explicit debts) or fallback to `assets` (`value - debt`). -/
def netWealth (g : CanonGlobal) : Int :=
  let adultWealth := sumInts ((adultsJson g).map (fun a => intKey a "wealth"))
  let hhWealth := intKey g.household.raw "wealth"
  let topWealth := intKey g.raw "wealth"
  let stated := adultWealth + hhWealth + topWealth
  if stated > 0 then
    let explicitDebt :=
      sumInts ((adultsJson g).map (fun a => intKey a "debt" + intKey a "debts")) +
      intKey g.household.raw "debt" + intKey g.household.raw "debts" +
      intKey g.raw "debt" + intKey g.raw "debts"
    pos (stated - explicitDebt)
  else if !g.assets.isEmpty then
    pos (sumInts (g.assets.map (fun a => a.value - a.debt)))
  else
    0

/-- Direct taxable wealth override (`chTaxableFortune`), if supplied. -/
def directTaxableWealth (g : CanonGlobal) : Int :=
  let v := intKey g.raw "chTaxableFortune"
  if v > 0 then v else intKey g.household.raw "chTaxableFortune"

/-- Art. 59 Abs. 1 StG VS personal wealth tax deduction (CHF). -/
def art59Deduction (married : Bool) (hasChildren : Bool) (concubinage : Bool) : Int :=
  if concubinage then 45000
  else if married || hasChildren then 90000
  else 45000

/-- Taxable wealth after Art. 59 Abs. 1 deduction and Art. 60 Abs. 2 CHF 1'000 floor rounding. -/
def taxableWealth (g : CanonGlobal) : Int :=
  let direct := directTaxableWealth g
  if direct > 0 then
    toMultiple .down 1000 direct
  else
    let concub := boolKey g.raw "vsConcubinage" || boolKey g.household.raw "vsConcubinage" ||
                  boolKey g.raw "concubinage" || boolKey g.household.raw "concubinage"
    let ded := art59Deduction g.household.married (!g.household.children.isEmpty) concub
    toMultiple .down 1000 (pos (netWealth g - ded))

/-- Art. 60 Abs. 1 StG VS full-rate (Vollsatz) schedule in units of `1 / 100'000` (i.e. `100` = `1.00‰`, `285` = `2.85‰`).
    Applied to the entire `taxable` wealth (already rounded down to multiples of CHF 1'000 per Art. 60 Abs. 2).
    When `frenchText = true`, class `1'601'000..1'700'000` uses the literal French statutory rate `2.80‰` (`280`)
    instead of the German statutory rate `2.85‰` (`285`, which matches the `4'845` tax column in both texts). -/
def ratePer100k (frenchText : Bool) (taxable : Int) : Int :=
  if taxable < 1000 then 0
  else if taxable <= 10000 then 100
  else if taxable <= 20000 then 120
  else if taxable <= 30000 then 130
  else if taxable <= 50000 then 150
  else if taxable <= 100000 then 170
  else if taxable <= 200000 then 190
  else if taxable <= 300000 then 200
  else if taxable <= 400000 then 210
  else if taxable <= 500000 then 220
  else if taxable <= 600000 then 226
  else if taxable <= 700000 then 232
  else if taxable <= 800000 then 238
  else if taxable <= 900000 then 244
  else if taxable <= 1000000 then 250
  else if taxable <= 1100000 then 255
  else if taxable <= 1200000 then 260
  else if taxable <= 1300000 then 265
  else if taxable <= 1400000 then 270
  else if taxable <= 1500000 then 275
  else if taxable <= 1600000 then 280
  else if taxable <= 1700000 then if frenchText then 280 else 285
  else if taxable <= 1800000 then 290
  else if taxable <= 1900000 then 295
  else 300

/-- Cantonal wealth tax due in whole CHF (half-up rounding) for a given rounded taxable wealth. -/
def cantonTax (frenchText : Bool) (steuerfussPct : Int) (taxable : Int) : Int :=
  let t := toMultiple .down 1000 (pos taxable)
  let r := ratePer100k frenchText t
  divR .halfUp (t * r * steuerfussPct) 10000000

/-- True when this charge family applies to the input line. -/
def enabled (g : CanonGlobal) : Bool :=
  g.entity == .household &&
  ChGlobal.Y2026.Cantons.canton g == "VS" &&
  (netWealth g > 0 || directTaxableWealth g > 0)

def charges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if !enabled g then []
  else if prev.any (fun c => c.oecd == .wealth && c.level == .state) then []
  else
    let fr := useFrenchText g
    let pct := cantonSteuerfussPct g
    let nw := if directTaxableWealth g > 0 then directTaxableWealth g else netWealth g
    let base := taxableWealth g
    let due := cantonTax fr pct base
    let langNote :=
      if base >= 1601000 && base <= 1700000 then
        if fr then " [FR text 2.8‰; DE text 2.85‰]" else " [DE text 2.85‰; FR text 2.8‰]"
      else ""
    [charge .wealth "Vermögenssteuer Kanton Wallis (Art. 60 Abs. 1 StG VS)" nw (fun _ => base) (fun _ => due)
      (event := "31 December 2026") (level := .state)
      (statute := s!"StG/LF VS (SGS 642.1) Art. 58, 59 Abs. 1, 60 Abs. 1–2 (2026); Steuerfuss Kanton {pct}% (Art. 237; ESTV 2026){langNote}")]

set_option linter.unusedVariables false in
def family : Family :=
  { name := "4200 Vermögenssteuer Kanton Wallis (SGS 642.1 Art. 60 Abs. 1)",
    covers := [.wealth],
    run := fun _ g prev => charges g prev }

def unsupported (g : CanonGlobal) : List String :=
  if !enabled g then []
  else
    let base := taxableWealth g
    let muniNote :=
      ["VS 2026 wealth: cantonal schedule only (SGS 642.1 Art. 59–60, 100% cantonal multiplier); municipal wealth tax (Art. 179, municipal coefficient 1.0–1.5), church tax, partial-year proration (Art. 59 Abs. 3) and statutory asset valuation not modelled"]
    let mismatchNote :=
      if base >= 1601000 && base <= 1700000 then
        ["VS 2026 wealth Art. 60(1) bilingual text discrepancy on class CHF 1'601'000–1'700'000: German text states 2.85‰ (matching 4'845 tax column in both texts; default), French text states 2.8‰ (pass vsTextLanguage=\"fr\" to select literal French rate)"]
      else []
    muniNote ++ mismatchNote

/-! ## Guards -/

-- 1. Verify every single statutory upper-bound tax figure in Art. 60 Abs. 1 StG VS (DE table, 100% Steuerfuss)
private def art60UpperBounds : List (Int × Int) :=
  [(10000, 10), (20000, 24), (30000, 39), (50000, 75), (100000, 170),
   (200000, 380), (300000, 600), (400000, 840), (500000, 1100), (600000, 1356),
   (700000, 1624), (800000, 1904), (900000, 2196), (1000000, 2500), (1100000, 2805),
   (1200000, 3120), (1300000, 3445), (1400000, 3780), (1500000, 4125), (1600000, 4480),
   (1700000, 4845), (1800000, 5220), (1900000, 5605), (2000000, 6000)]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard art60UpperBounds.all (fun (u, want) => cantonTax false 100 u == want)

-- provenance: statute (expected values = numbers printed in the in-force text: StG VS Art. 60 Abs. 1, SGS 642.1 version 3446 in force from 1.1.2026, law/vs_stg_642-1_v3446_2026_20261127.txt + ARCHIVE_INDEX)
/-- StG VS (SGS 642.1) Art. 60 Abs. 1, version 3446 in force from 1 January 2026 (lex.vs.ch): the upper limit of each wealth class and
the "Steuer" printed for it, the 24 classes 1'000 bis 10'000 ... 1'901'000 bis 2'000'000; "2'001'000 und mehr 3.0" per mille.
Private definition: anchored here, not in Anchors.lean; with it the guard above checks `cantonTax` against the statute. -/
theorem anchor_ChGlobal_Y2026_Req89VsWealth_art60UpperBounds :
    art60UpperBounds = [(10000, 10), (20000, 24), (30000, 39), (50000, 75), (100000, 170), (200000, 380), (300000, 600), (400000, 840), (500000, 1100), (600000, 1356), (700000, 1624), (800000, 1904), (900000, 2196), (1000000, 2500), (1100000, 2805), (1200000, 3120), (1300000, 3445), (1400000, 3780), (1500000, 4125), (1600000, 4480), (1700000, 4845), (1800000, 5220), (1900000, 5605), (2000000, 6000)] ∧
    cantonTax false 100 2500000 = 2500000 * 3 / 1000 := by
  decide

-- 2. Verify top open bracket (> 2'000'000 at 3.0‰) and sub-1'000 floor (Art. 60 Abs. 2)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cantonTax false 100 2500000 == 7500
#guard cantonTax false 100 999 == 0
#guard cantonTax false 100 1999 == 1

-- 3. Verify bilingual mismatch on class 1'601'000..1'700'000 (DE 2.85‰ vs FR 2.80‰)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cantonTax false 100 1700000 == 4845 && cantonTax true 100 1700000 == 4760
#guard cantonTax false 100 1605000 == 4574 && cantonTax true 100 1605000 == 4494
-- Adjacent brackets match in both languages
#guard cantonTax false 100 1600000 == 4480 && cantonTax true 100 1600000 == 4480
#guard cantonTax false 100 1701000 == 4933 && cantonTax true 100 1701000 == 4933

-- 4. Verify prompt example CH_vs60 end-to-end (single, age 55, wages 100'000, wealth 1'650'000 -> taxable 1'605'000)
private def mkVsExample (extra : List (String × Json) := []) : CanonGlobal :=
  let baseFields : List (String × Json) := [("id", "CH_vs60"), ("country", "CH"), ("year", (2026 : Nat)),
                         ("region", "CH-VS"),
                         ("adults", Json.arr #[Json.mkObj [("age", (55 : Nat)), ("wages", (100000 : Nat)),
                                                           ("wealth", (1650000 : Nat))]])]
  let hh := Json.mkObj (baseFields ++ extra)
  let root := Json.mkObj [("schema", "global/2.0"), ("id", "CH_vs60"), ("country", "CH"),
                          ("year", (2026 : Nat)), ("entity", "household"), ("household", hh)]
  match parseGlobal root with
  | .ok g => g
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cs := charges (mkVsExample) []
  cs.length == 1 && cs.head!.base == 1650000 && cs.head!.relieved == 1605000 && cs.head!.due == 4574

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cs := charges (mkVsExample [("vsTextLanguage", "fr")]) []
  cs.length == 1 && cs.head!.base == 1650000 && cs.head!.relieved == 1605000 && cs.head!.due == 4494

-- 5. Married couple gets Art. 59 Abs. 1 lit. a 90'000 deduction (1'650'000 - 90'000 = 1'560'000 -> 2.8‰ = 4'368)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cs := charges (mkVsExample [("married", true)]) []
  cs.length == 1 && cs.head!.base == 1650000 && cs.head!.relieved == 1560000 && cs.head!.due == 4368

-- 6. Non-VS household or zero-wealth VS household produces no charges (zero regression)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let hh := Json.mkObj [("id", "zh"), ("region", "CH-ZH"),
                        ("adults", Json.arr #[Json.mkObj [("age", (55 : Nat)), ("wealth", (1650000 : Nat))]])]
  let root := Json.mkObj [("schema", "global/2.0"), ("id", "zh"), ("country", "CH"),
                          ("year", (2026 : Nat)), ("entity", "household"), ("household", hh)]
  match parseGlobal root with
  | .ok g => (charges g []).isEmpty
  | .error _ => false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let hh := Json.mkObj [("id", "vs0"), ("region", "CH-VS"),
                        ("adults", Json.arr #[Json.mkObj [("age", (55 : Nat)), ("wages", (100000 : Nat))]])]
  let root := Json.mkObj [("schema", "global/2.0"), ("id", "vs0"), ("country", "CH"),
                          ("year", (2026 : Nat)), ("entity", "household"), ("household", hh)]
  match parseGlobal root with
  | .ok g => (charges g []).isEmpty
  | .error _ => false

end ChGlobal.Y2026.Req89VsWealth

-- B6 statute tests: begin (CHF, 2026; expected values by arithmetic from the anchored deduction (ChGlobal/Anchors.lean) and the Loi fiscale VS; not the model's output)
/- Loi fiscale VS art. 59 al. 1: 90 000 off for couples and persons with the child deduction, 45 000 otherwise (and for
   cohabitants); art. 60 al. 2: taxable wealth rounded down to 1 000. Deposits of 500 500:
   single: 455 500 -> 455 000; married: 410 500 -> 410 000; single with a child: 410 000; cohabitant with a child: 455 000. -/
-- provenance: statute (Loi fiscale VS art. 59 al. 1, via anchor anchor_ChGlobal_Y2026_Req89VsWealth_art59Deduction; art. 60 al. 2)
#guard ChGlobal.Y2026.Req89VsWealth.taxableWealth { id := "v", year := 2026, household := { id := "v" }, assets := [{ kind := .deposits, value := 500500 }] } == 455000
#guard ChGlobal.Y2026.Req89VsWealth.taxableWealth { id := "v", year := 2026, household := { id := "v", married := true, adults := [{}, {}] }, assets := [{ kind := .deposits, value := 500500 }] } == 410000
#guard ChGlobal.Y2026.Req89VsWealth.taxableWealth { id := "v", year := 2026, household := { id := "v", children := [{ age := 5 }] }, assets := [{ kind := .deposits, value := 500500 }] } == 410000
#guard ChGlobal.Y2026.Req89VsWealth.taxableWealth { id := "v", year := 2026, household := { id := "v", children := [{ age := 5 }] }, assets := [{ kind := .deposits, value := 500500 }], raw := Lean.Json.mkObj [("vsConcubinage", Lean.Json.bool true)] } == 455000
-- B6 statute tests: end

import ChGlobal.Y2026.Cantons
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Switzerland 2026: Canton of Glarus (GL) cantonal & communal PIT — StG GL Art. 34(1) Grundtarif (2026 & 2025 bracket bases)


Sub-national level and place: Canton of Glarus / Kanton Glarus (`CH-GL`), Gemeinde Glarus (BFS 1632, default commune),
tax year 2026 (with opt-in flag `chGlTariff2025` for the 2025 v2516 Art. 34(1) Grundtarif bracket-base mismatch).

## Official statutory sources
1. **StG GL — Steuergesetz des Kantons Glarus (GS VI C/1/1), Version 2668 (tax year 2026)**
   - Held full JSON API copy: `exchange/law/CH/ch_gl_stg_v2668.json`
   - Canonical URL: `https://gesetze.gl.ch/app/de/texts_of_law/vi-c.1.1/versions/2668`
   - Beschlussdatum: `30.09.2025` (SBE 2025 36); in force `01.01.2026` bis `31.12.2026`.
   - SHA-256 (held file): `2e1e88b5ac405a9ad200a74ba2d0dac3aeb6b01ab879b89fc9791864f0f502d3`.
2. **StG GL — Steuergesetz des Kantons Glarus (GS VI C/1/1), Version 2516 (tax year 2025)**
   - Held full JSON API copy: `exchange/law/CH/ch_gl_stg_v2516_2025.json`
   - Canonical URL: `https://gesetze.gl.ch/app/de/texts_of_law/vi-c.1.1/versions/2516`
   - Beschlussdatum: `01.10.2024` (SBE 2024 36); in force `01.01.2025` bis `31.12.2025`.
   - SHA-256 (held file): `5d286c0a7f75b77b68fbd53c25f294d50c1de2f48c4b50c808844a75028de062`.
   - Classes e–i published statutory bases deviate from prior base plus marginal rate on bracket width by up to CHF 3.00
     (e: 12'372.00 vs 12'375.00 [-3.00]; f: 20'613.33 vs 20'612.00 [+1.33]; g: 38'655.00 vs 38'655.83 [-0.83];
     h: 68'046.00 vs 68'048.00 [-2.00]; i: 78'863.00 vs 78'861.00 [+2.00]).
3. **Verordnung über die Pauschalierung von Berufsauslagen bei unselbstständiger Erwerbstätigkeit und
   Gewinnungskosten bei Nebenerwerbstätigkeit (GS VI C/1/3)**
   - Official API URL: `https://gesetze.gl.ch/api/de/texts_of_law/vi-c.1.3`
   - In force `01.01.2026` (Beschluss `30.09.2025`, SBE 2025 35).
   - SHA-256 (fetched API JSON): `1058de2d632d7719fefaf032ccd45bd99b9230d32218fe450ac8dee7c559a888`.
4. **Landsgemeinde Glarus 04.05.2025, Traktandum 3 — Steuerfuss 2026**
   - Held file: `exchange/law/CH/ch_gl_lg_2025_steuerfuss_2026.html`
   - SHA-256: `4453d7d083ce9b714c687cae1ca6190cf9361641c249b4547cee3f2c052b111c`.
   - Fixes 2026 cantonal Steuerfuss at 58% plus Bausteuerzuschlag 1.7% = **59.7%**.
5. **ESTV official 2026 datasets (held)**
   - `jobs/mfx09/estv_simple_rates2026.json.gz`: Gemeinde Glarus (BFS 1632, Zip 8750):
     `IncomeRateCanton = 59.7`, `IncomeRateCity = 61` -> combined **120.7%** (`units := 5970 + 6100 = 12070`).
   - `global/owners/CH/sources/estv_published_scales2026_0145.json.gz` &
     `estv_published_deductions2026_0145.json.gz` (confirm 2026 GL deductions, scale, and 1.7 splitting divisor).

## Operative statutory text (original German)
- **StG GL Art. 2 Abs. 1–2 (Steuerfuss)**:
  "1 Die aufgrund der in diesem Gesetz festgelegten Steuersätze berechnete Steuer ist die einfache Steuer.
   2 Die Landsgemeinde setzt alljährlich auf Antrag des Landrates den Steuerfuss für das folgende Jahr in Prozenten
   der einfachen Steuer fest."
- **Landsgemeinde 04.05.2025 Traktandum 3 (Steuerfuss 2026)**:
  "den Steuerfuss für das Jahr 2026 auf 58 Prozent der einfachen Steuer sowie den Bausteuerzuschlag auf 1,7 Prozent
   der einfachen Steuer ... festzusetzen." (Cantonal total 59.7%; Gemeinde Glarus 61% per StG GL Art. 201–202 & ESTV 2026.)
- **GS VI C/1/3 Art. A1-3 Abs. 1 / Art. 6 Abs. 1 (Übrige Berufskosten, 2026)**:
  "Die Pauschale für die übrigen Berufskosten (Art. 6 Abs. 1) beträgt 3 Prozent des Nettolohnes, mindestens jedoch
   2000 und höchstens 4000 Franken im Jahr."
- **StG GL Art. 31 Abs. 1 Ziff. 7 (Versicherungsprämien & Sparkapitalzinsen, 2026)**:
  "bis zum Gesamtbetrag von 6200 Franken für in ungetrennter Ehe lebende Steuerpflichtige und von bis zu 3100 Franken
   für die übrigen Steuerpflichtigen. Für Steuerpflichtige ohne Beiträge gemäss den Ziffern 4 und 5 erhöhen sich diese
   Ansätze um die Hälfte. Zudem erhöhen sich diese Abzüge um 1000 Franken für jedes Kind, für das der Steuerpflichtige
   einen Kinderabzug geltend machen kann;"
- **StG GL Art. 31 Abs. 2 (Zweitverdienerabzug, 2026)**:
  "Leben Ehegatten in rechtlich und tatsächlich ungetrennter Ehe und erzielen beide ein Erwerbseinkommen, so werden
   vom niedrigeren Erwerbseinkommen 10 Prozent, jedoch mindestens 3600 Franken und höchstens 10 300 Franken abgezogen."
- **StG GL Art. 33 Abs. 1 Ziff. 1 lit. a (Kinderabzug, 2026)**:
  "für minderjährige Kinder unter der elterlichen Sorge oder Obhut des Steuerpflichtigen sowie für volljährige Kinder,
   die in der schulischen oder beruflichen Ausbildung stehen und deren Unterhalt der Steuerpflichtige zur Hauptsache
   bestreitet, je 7200 Franken;"
- **StG GL Art. 34 Abs. 1 (Grundtarif — 2026 v2668)**:
  "Die einfache Einkommenssteuer beträgt (Grundtarif):
   a. bis 10 300 Franken: 1. Basis ––.–– Franken, 2. und für je weitere 100 Franken 8.00 Franken
   b. für 20 600 Franken: 1. Basis 824.00 Franken, 2. und für je weitere 100 Franken 11.00 Franken
   c. für 30 900 Franken: 1. Basis 1957.00 Franken, 2. und für je weitere 100 Franken 13.00 Franken
   d. für 51 600 Franken: 1. Basis 4648.00 Franken, 2. und für je weitere 100 Franken 15.00 Franken
   e. für 103 200 Franken: 1. Basis 12 388.00 Franken, 2. und für je weitere 100 Franken 16.00 Franken
   f. für 154 700 Franken: 1. Basis 20 628.00 Franken, 2. und für je weitere 100 Franken 17.50 Franken
   g. für 257 900 Franken: 1. Basis 38 688.00 Franken, 2. und für je weitere 100 Franken 19.00 Franken
   h. für 412 600 Franken: 1. Basis 68 081.00 Franken, 2. und für je weitere 100 Franken 21.00 Franken
   i. für 464 200 Franken: 1. Basis 78 917.00 Franken, 2. für höhere Einkommen beträgt der Satz einheitlich 17 Prozent."
  (Note: In 2026 v2668, bases a–i are internally consistent, while `464,200 × 17% = 78,914.00` vs Basis `78,917.00`,
  leaving a CHF -3.00 step from 464,200 to 464,300 under the literal flat 17% clause.)
- **StG GL Art. 34 Abs. 1 (Grundtarif — 2025 v2516, opt-in `chGlTariff2025 = true`)**:
  Same structure with 2025 thresholds and literal published bases:
  a. 10'300: 0.00 (+8.00/100); b. 20'600: 824.00 (+11.00/100); c. 30'900: 1'957.00 (+13.00/100);
  d. 51'500: 4'635.00 (+15.00/100); e. 103'100: 12'372.00 (+16.00/100); f. 154'600: 20'613.33 (+17.50/100);
  g. 257'700: 38'655.00 (+19.00/100); h. 412'400: 68'046.00 (+21.00/100); i. 463'900: 78'863.00 (>463'900: 17% flat).
- **StG GL Art. 34 Abs. 2 (Splitting 1.7)**:
  "Für in ungetrennter Ehe lebende Steuerpflichtige sowie für getrennt lebende, geschiedene, verwitwete und ledige
   Steuerpflichtige, die mit Kindern im Sinne von Artikel 33 dieses Gesetzes zusammenleben, ist für die Ermittlung
   des satzbestimmenden Einkommens das steuerbare Gesamteinkommen durch den Divisor 1,7 zu teilen."

## Conditions checklist
| Statutory condition | Status |
|---|---|
| Canton of Glarus residence (`CH-GL` / `GL` / `Glarus`) | Modelled (`Cantons.canton g == "GL"`) |
| Natural person / household without self-employment (`CantonIncome.supported`) | Modelled |
| GS VI C/1/3 übrige Berufskosten lump sum (3%, min 2'000, max 4'000) | Modelled |
| StG GL Art. 31(1)(7) insurance/interest deduction (3'100/4'650; 6'200/9'300; +1'000/child) | Modelled (at statutory max) |
| StG GL Art. 31(2) second-earner deduction (10%, min 3'600, max 10'300, capped at lower earned income) | Modelled |
| StG GL Art. 33(1)(1)(a) child deduction (7'200 per child under 25) | Modelled |
| StG GL Art. 34(1) CHF 100 step ("für je weitere 100 Franken") | Modelled (`toMultiple .down 100`) |
| StG GL Art. 34(1) 2026 Grundtarif (v2668) vs 2025 Grundtarif (v2516, bases e–i) | Input flag (`chGlTariff2025`, default `false`) |
| StG GL Art. 34(2) 1.7 splitting divisor (married or single with children) | Modelled (`dNum := 170, dDen := 100`) |
| StG GL Art. 2 & Art. 201–202 Steuerfuss 2026 (Kanton 59.7% + Gemeinde Glarus 61% = 120.7%) | Modelled (default commune BFS 1632) |
| StG GL Art. 33(1)(1)(b) out-of-canton education (+7'200), Art. 33(1)(2) single AHV/IV low-income/wealth (2'100), Art. 33(1)(3) support deduction | Not modelled |
| Travel, meal, childcare costs, church tax, qualifying-dividend partial taxation, municipal multipliers outside BFS 1632 | Not modelled |

## Input keys read
- Existing: `canton` / `region` (`"CH-GL"`, `"GL"`, `"Glarus"`), `municipality`, `household.adults`, `household.children`,
  `household.married`, `interest`, `dividends`, `rentalIncome`, `pensionContributions`.
- New optional input key:
  - `chGlTariff2025` (Bool, default `false`, on root or `household`): when `false`, applies StG GL Art. 34 Abs. 1
    in force for 2026 (v2668); when `true`, applies the 2025 v2516 Art. 34 Abs. 1 Grundtarif with its published
    bracket bases in classes e–i (reproducing the statutory base-arithmetic mismatches of up to CHF 3 simple tax).
-/

namespace ChGlobal.Y2026.Req95GlPit
open TaxKernel TaxKernel.Global ChGlobal.Y2026.CantonIncome

/-- StG GL Art. 34 Abs. 1 (v2668, in force 2026-01-01): 2026 Grundtarif anchors `(income, basis_centimes, rate_milliPct)`. -/
def glRows2026 : List (Int × Int × Int) :=
  [(10300,       0,  8000),
   (20600,   82400, 11000),
   (30900,  195700, 13000),
   (51600,  464800, 15000),
   (103200, 1238800, 16000),
   (154700, 2062800, 17500),
   (257900, 3868800, 19000),
   (412600, 6808100, 21000),
   (464200, 7891700,     0)]

/-- StG GL Art. 34 Abs. 1 (v2668, 2026): simple tax in ticks (francs × bp); flat 17% above 464,200. -/
def glTicks2026 (b : Int) : Int :=
  if b > 464200 then b * 1700 else anchoredTicks glRows2026 b

/-- StG GL Art. 34 Abs. 1 (v2516, in force 2025-01-01): 2025 Grundtarif anchors with literal statutory bases in e–i. -/
def glRows2025 : List (Int × Int × Int) :=
  [(10300,       0,  8000),
   (20600,   82400, 11000),
   (30900,  195700, 13000),
   (51500,  463500, 15000),
   (103100, 1237200, 16000),
   (154600, 2061333, 17500),
   (257700, 3865500, 19000),
   (412400, 6804600, 21000),
   (463900, 7886300,     0)]

/-- StG GL Art. 34 Abs. 1 (v2516, 2025): simple tax in ticks (francs × bp); flat 17% above 463,900. -/
def glTicks2025 (b : Int) : Int :=
  if b > 463900 then b * 1700 else anchoredTicks glRows2025 b

/-- Optional flag selecting the 2025 v2516 Art. 34(1) Grundtarif (literal statutory bases in classes e–i). -/
def useTariff2025 (g : CanonGlobal) : Bool :=
  TaxKernel.K.«chGlTariff2025».bool g.raw || TaxKernel.K.«chGlTariff2025».bool g.household.raw

/-- Canton of Glarus 2026 ordinary PIT parameters (default commune Glarus, BFS 1632: Kanton 59.7% + Gemeinde 61% = 120.7%). -/
def glSpec (tariff2025 : Bool) : CantonIncome.P :=
  { cc := "GL",
    place := "Glarus",
    bfs := "1632",
    units := 5970 + 6100,
    bk := clampPct 300 2000 4000,
    insS := 3100,
    insM := 6200,
    insSNo := 4650,
    insMNo := 9300,
    insKid := 1000,
    insKidNo := 1000,
    second := fun e1 e2 => clampPct 1000 3600 10300 (min e1 e2),
    social := fun f _ => f.kids * 7200,
    dNum := 170,
    dDen := 100,
    tariff := fun _ b => if tariff2025 then glTicks2025 b else glTicks2026 b,
    statute :=
      (if tariff2025 then
        "StG GL (GS VI C/1/1, v2516, 2025) Art. 34 Abs. 1 (2025 Grundtarif with published bracket bases in e–i), Art. 34 Abs. 2 (Splitting 1.7)"
      else
        "StG GL (GS VI C/1/1, v2668, in force 2026-01-01) Art. 34 Abs. 1 (2026 Grundtarif), Art. 34 Abs. 2 (Splitting 1.7)") ++
      "; Art. 2, Art. 26, Art. 31 (1) Ziff. 7, Art. 31 (2), Art. 33 (1) Ziff. 1 lit. a, Art. 201–202; GS VI C/1/3 Art. A1-3 (3%, 2'000–4'000); Steuerfuss 2026 Glarus Kanton 59.7% (58% + 1.7% Bausteuerzuschlag) + Gemeinde 61% = 120.7%" }

set_option linter.unusedVariables false in
def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if ChGlobal.Y2026.Cantons.canton g != "GL" then [] else
  if ChGlobal.Y2026.Cantons.regionalRoute args g || !CantonIncome.supported g then [] else
  let t25 := useTariff2025 g
  let p := glSpec t25
  let f := CantonIncome.facts args g
  let r := CantonIncome.compute p f
  [flatCharge .pit s!"Staats- und Gemeindesteuer GL (Einkommen, {p.place})" r.tax
    (level := .local) (base := r.taxable)
    (statute := s!"{p.statute}; Reineinkommen {r.rein}, steuerbares Einkommen {r.taxable}, einfache Steuer {divR .halfUp r.ticks 10000}")]

def family : Family :=
  { name := "1100 Einkommenssteuer Kanton Glarus (StG GL Art. 34 Abs. 1 Grundtarif, 2026 / opt-in 2025 bases)",
    covers := [],
    run := charges }

def unsupported (g : CanonGlobal) : List String :=
  if ChGlobal.Y2026.Cantons.canton g != "GL" then [] else
  if !CantonIncome.supported g then
    ["Canton GL: ordinary cantonal and communal income tax computed only for one taxpayer or a married couple without self-employment; not modelled for this line (the Zürich tax is removed)"]
  else
    let m := CantonIncome.municipality g
    [s!"Canton GL 2026: ordinary cantonal and communal income tax ({if useTariff2025 g then "StG GL v2516 Art. 34 (1) 2025 Grundtarif bases, chGlTariff2025=true" else "StG GL v2668 Art. 34 (1) 2026 Grundtarif"}) computed for Gemeinde Glarus (BFS 1632, the default commune; Kanton 59.7% + Gemeinde 61% = 120.7%)" ++
      (if m != "" && m != "1632" then s!"; municipality {m} stated: its own multiplier is not held, Glarus's is used" else "") ++
      "; travel, meal and childcare costs not claimed, insurance premiums at the maximum deduction, out-of-canton education supplement (Art. 33 (1) Ziff. 1 lit. b), single AHV/IV pensioner deduction (Art. 33 (1) Ziff. 2), church tax and qualifying-dividend partial taxation not modelled; children under 25 counted as in education"]

/-! Guards: hand calculations from StG GL Art. 34(1) (v2668 2026 & v2516 2025), Art. 31, Art. 33, GS VI C/1/3 -/
private def fGl34 : Facts := { earned := [88780], pillar := true, adults18 := 1 }
private def fGlM : Facts := { married := true, earned := [88780, 44390], pillar := true, kids := 2, adults18 := 2 }

-- CH_gl34 (wages 100,000 -> earned 88,780): bk 2,663, ins 3,100 -> rein 83,017 -> taxable 83,000
-- 2026 v2668: 4,648 + (83,000 - 51,600) * 15% = 9,358.00 × 1.207 = 11,295.106 -> 11,295
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (glSpec false) fGl34 == { rein := 83017, taxable := 83000, ticks := 93580000, tax := 11295 }
-- 2025 v2516: 4,635 + (83,000 - 51,500) * 15% = 9,360.00 × 1.207 = 11,297.52 -> 11,298
#guard compute (glSpec true) fGl34 == { rein := 83017, taxable := 83000, ticks := 93600000, tax := 11298 }

-- 2025 v2516 Grundtarif bracket-base mismatches in classes e–i (exact statutory bases):
-- e: 103,000 -> 12,360.00; 103,100 -> 12,372.00 (jump +12.00 instead of +15.00, i.e. -3.00 CHF simple tax)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard glTicks2025 103000 == 123600000 && glTicks2025 103100 == 123720000
-- f: 154,500 -> 20,596.00; 154,600 -> 20,613.33 (jump +17.33 instead of +16.00, i.e. +1.33 CHF)
#guard glTicks2025 154500 == 205960000 && glTicks2025 154600 == 206133300
-- g: 257,600 -> 38,638.33; 257,700 -> 38,655.00 (jump +16.67 instead of +17.50, i.e. -0.83 CHF)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard glTicks2025 257600 == 386383300 && glTicks2025 257700 == 386550000
-- h: 412,300 -> 68,029.00; 412,400 -> 68,046.00 (jump +17.00 instead of +19.00, i.e. -2.00 CHF)
#guard glTicks2025 412300 == 680290000 && glTicks2025 412400 == 680460000
-- i: 463,800 -> 78,840.00; 463,900 -> 78,863.00 (jump +23.00 instead of +21.00, i.e. +2.00 CHF); 464,000 -> 78,880.00
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard glTicks2025 463800 == 788400000 && glTicks2025 463900 == 788630000 && glTicks2025 464000 == 788800000

-- 2026 v2668 Grundtarif: classes a–h consistent; top bracket 464,200 -> 78,917.00 vs 464,300 -> 78,931.00 (-3.00 CHF step)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard glTicks2026 10300 == 0 && glTicks2026 20600 == 8240000 && glTicks2026 103200 == 123880000
#guard glTicks2026 464200 == 789170000 && glTicks2026 464300 == 789310000

-- Married dual-earner with 2 children (2026):
-- work = [88780 - 2663 = 86117, 44390 - 2000 = 42390], eins = 128507
-- ins = 6200 + 2*1000 = 8200, second = 10% of 42390 = 4239 -> rein = 116068; kids 2*7200 = 14400 -> taxable = 101600
-- splitting 1.7: rb = 101600 * 100 / 170 = 59764 -> glTicks2026 59764 = 46480000 + 8164*1500 = 58726000
-- ticks = 58726000 * 101600 / 59764 = 99835379 -> tax = 99835379 * 12070 / 100000000 = 12050
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (glSpec false) fGlM == { rein := 116068, taxable := 101600, ticks := 99835379, tax := 12050 }

end ChGlobal.Y2026.Req95GlPit

import ChGlobal.Y2026.Cantons
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Switzerland 2026: Canton of Nidwalden (NW) cantonal & communal PIT — Art. 40(1) 2026 indexed tariff and Anhang 1


Sub-national level and place: Canton of Nidwalden / Kanton Nidwalden (`CH-NW`), Stans (BFS 1509, default commune),
tax year 2026.

## Official statutory sources (in force 2026-01-01)
1. **StG NW — Gesetz über die Steuern des Kantons und der Gemeinden (NG 521.1)**
   - Held full JSON API copy: `global/othertax/wo1/sources/ch_statutes/NW/law_api.gz`
   - Canonical URL: `https://gesetze.nw.ch/api/de/texts_of_law/521.1`
   - Version: 1468, Beschlussdatum 2025-12-02, in force `2026-01-01`.
   - SHA-256 (held file): `cf8159bdbb0f4f9868feabaadc908a47fe47d9f733dc66d0b84444c839e9eb0d`.
   - Held Art. 40 excerpt: `exchange/law/CH/rf_op41_ch_nw_stg_art40.txt`
     (SHA-256: `89f3f426bb50921eacfbdbe469eeb2b00f762e5706bd3619ed1d4e586e220f9b`).
2. **Anhang 1 zu NG 521.1 (Steuertarif-Tabelle, Art. 40 Abs. 6 StG NW)**
   - Official API URL: `https://gesetze.nw.ch/api/de/versions/1468/annexes` (fetched 2026-12-04; version 1468,
     SHA-256 of extracted text: `fc7086e64aa51072a63d97638be7a0078fd56d9b0b0c33774b429e130ed22168`).
   - Still carries the 2023–2025 bracket limits (0% to CHF 11,200; 2.75% from CHF 160,300) rather than the
     2026 indexed limits enacted in Art. 40 Abs. 1.
3. **StV NW — Steuerverordnung (NG 521.11)**
   - Official API URL: `https://gesetze.nw.ch/api/de/texts_of_law/521.11` (fetched 2026-12-04, in force `2026-01-01`;
     SHA-256: `0c94da343b60d7f3df746c5a68c29352c07354944003fbd133ca44bb504e32b3`).
4. **ESTV official 2026 scales & multipliers (held)**
   - `global/owners/CH/sources/estv_published_scales2026_0145.json.gz` (confirms NW 2026 18-band tariff and
     1.85 splitting divisor).
   - `jobs/mfx09/estv_simple_rates2026.json.gz` (BFS 1509 Stans, 2026: `IncomeRateCanton = 261`,
     `IncomeRateCity = 235`; combined multiplier 496%).

## Operative statutory text (2026)
- **StG NW Art. 3 Abs. 1, 4 (Steuerfuss)**:
  "1 Die nach den Steuersätzen dieses Gesetzes berechnete Steuer für natürliche Personen ist die einfache Steuer. ...
   4 Die ordentliche Steuer ergibt sich aus der Vervielfachung der einfachen Steuer mit dem Steuerfuss."
- **StV NW § A1-8 Abs. 1 (Übrige Berufskosten)**:
  "1 Die Pauschale für übrige Berufskosten beträgt 5 Prozent des Nettolohnes, höchstens jedoch Fr. 7'000.– je Jahr."
- **StG NW Art. 35 Abs. 1 Ziff. 7 (Versicherungsprämien & Sparkapitalzinsen)**:
  Cross-references DBG Art. 33 Abs. 1 lit. g & Abs. 1bis lit. b: single Fr. 1'800 (without 2nd/3a pillar Fr. 2'700),
  married Fr. 3'700 (without 2nd/3a pillar Fr. 5'550), per child Fr. 700.
- **StG NW Art. 36 Abs. 1 (Zweitverdienerabzug)**:
  "Fr. 1'200.– ... Der Abzug darf das betreffende Einkommen nach Abzug der Gewinnungskosten nicht übersteigen."
- **StG NW Art. 39 Abs. 1 (Sozialabzüge)**:
  - Ziff. 1: "Fr. 6'400.– für jedes minderjährige oder in der beruflichen oder schulischen Ausbildung stehende Kind"
  - Ziff. 3: "Fr. 3'200.– für jedes am Ende der Steuerperiode weniger als 14 Jahre alte Kind, für das ein Abzug
    gemäss Ziff. 1 geltend gemacht werden kann, für die eigene Betreuung"
  - Ziff. 5: "Fr. 4'000.– für jede alleinstehende steuerpflichtige Person, die über 65 Jahre alt ist; dieser Abzug
    vermindert sich jedoch im Umfang von fünf Prozent des Reineinkommens."
- **StV NW § 80 Abs. 1 (Abrundung)**:
  "1 Für das steuerbare Einkommen beziehungsweise den steuerbaren Reingewinn werden Restbeträge unter Fr. 100.–
   nicht berücksichtigt."
- **StG NW Art. 40 Abs. 1 (2026 indexed marginal tariff)**:
  "1 Die einfache Steuer vom steuerbaren Einkommen beträgt:"
  0% up to 11'600; 0.50% next 2'400 (to 14'000); 1.00% next 1'200 (15'200); 1.20% next 1'200 (16'400);
  1.40% next 1'200 (17'600); 1.60% next 1'200 (18'800); 1.80% next 1'200 (20'000); 2.00% next 1'200 (21'200);
  2.20% next 1'200 (22'400); 2.40% next 1'200 (23'600); 2.60% next 1'200 (24'800); 2.80% next 8'000 (32'800);
  2.90% next 17'300 (50'100); 3.00% next 31'200 (81'300); 3.10% next 34'700 (116'000);
  3.20% next 32'800 (148'800); 3.30% next 17'200 (166'000); 2.75% on amounts over 166'000.
- **StG NW Art. 40 Abs. 2 (Splitting)**:
  "Für die Ermittlung des Steuersatzes von gemeinsam steuerpflichtigen Ehegatten wird das steuerbare Einkommen
   durch den Divisor 1.85 geteilt. Der gleiche Steuersatz gilt auch für verwitwete, getrennt lebende, geschiedene
   und ledige Steuerpflichtige, die mit Kindern zusammenleben und deren Unterhalt zur Hauptsache bestreiten."
- **StG NW Art. 40 Abs. 6 (Anhang 1)**:
  "Die Steuersätze gemäss Abs. 1 befinden sich im Anhang." (Anhang 1 in force 2026-01-01 still lists the 2023–2025
  thresholds: 0% to 11'200; 2.75% above 160'300.)
- **StG NW Art. 57–60 (Kopfsteuer)**:
  - Art. 57 Abs. 1: "Natürliche Personen, die zufolge persönlicher Zugehörigkeit im Kanton steuerpflichtig sind,
    haben jährlich eine Kopfsteuer zu entrichten."
  - Art. 58 Abs. 1: "Von der Kopfsteuer sind befreit: 1. der in ungetrennter Ehe lebende Ehegatte der
    steuerpflichtigen Person, Art. 64 bleibt vorbehalten; 2. die Personen, die am Ende der Steuerperiode das
    18. Altersjahr noch nicht vollendet haben; ..."
  - Art. 59 Abs. 1: "Die Kopfsteuer besteht in einem festen Betrag von Fr. 50.–."
  - Art. 60 Abs. 1: "Der Ertrag der Kopfsteuer wird der politischen Gemeinde am Wohnsitz der steuerpflichtigen
    Person zugewiesen."

## Conditions checklist
| Statutory condition | Status |
|---|---|
| Canton of Nidwalden residence (`CH-NW` / `NW`) | Modelled (`Cantons.canton g == "NW"`) |
| Natural person / household without self-employment (`CantonIncome.supported`) | Modelled |
| StV NW § A1-8 professional expenses lump sum (5%, max Fr. 7'000) | Modelled |
| StG NW Art. 35(1)(7) insurance/interest maximum deduction (1'800/2'700; 3'700/5'550; +700/child) | Modelled (at statutory max) |
| StG NW Art. 36(1) second-earner deduction (max Fr. 1'200) | Modelled |
| StG NW Art. 39(1)(1) child deduction (Fr. 6'400, children < 25) | Modelled |
| StG NW Art. 39(1)(3) own-care deduction (Fr. 3'200, children < 14) | Modelled (no third-party childcare input) |
| StG NW Art. 39(1)(5) single age > 65 deduction (Fr. 4'000 less 5% of Reineinkommen) | Modelled |
| StV NW § 80 CHF 100 floor rounding of taxable income | Modelled (`toMultiple .down 100`) |
| StG NW Art. 40(1) 2026 indexed tariff vs Art. 40(6) Anhang 1 (2023 table) | Input flag (`chNwAnhang1`, default `false` = Art. 40(1) 2026) |
| StG NW Art. 40(2) 1.85 splitting divisor (married or single parent with children) | Modelled (`dNum := 185, dDen := 100`) |
| StG NW Art. 3 Steuerfuss (Stans 2026: Kanton 261% + Gemeinde 235% = 496%) | Modelled (default commune Stans BFS 1509) |
| StG NW Art. 57–60 Kopfsteuer (Fr. 50 per household with adult >= 18; spouse exempt) | Modelled |
| Travel/meal/third-party childcare expenses, church tax, qualifying-dividend partial taxation, Art. 39(1)(2/4/6) support/education/disability deductions | Not modelled (noted in `unsupported`) |

## Input keys read
- Existing keys: `region` / `canton` (via `Cantons.canton`), `municipality`, `household.adults[].age`,
  `household.adults[].wages`, `household.adults[].pension`, `household.adults[].selfEmployment`,
  `household.married`, `household.children[].age`, `household.interest`, `household.dividends`,
  `household.rentalIncome`, `household.pensionContributions`.
- Optional new input key (top-level or on `household`):
  - `chNwAnhang1` (Bool, default `false`): when `false`, applies StG NW Art. 40 Abs. 1 (2026 indexed brackets);
    when `true`, applies the unupdated 2023–2025 tariff table published in Anhang 1 zu NG 521.1 (Art. 40 Abs. 6).
-/

namespace ChGlobal.Y2026.Req90NwPit
open TaxKernel TaxKernel.Global ChGlobal.Y2026.CantonIncome

/-- StG NW Art. 40 Abs. 1 (in force 2026-01-01): 2026 indexed marginal simple-tax tariff (ticks = francs × bp). -/
def nwTicks2026 (b : Int) : Int :=
  (Schedule.ofList
    [(0, 0), (11600, 50), (14000, 100), (15200, 120), (16400, 140), (17600, 160), (18800, 180), (20000, 200),
     (21200, 220), (22400, 240), (23600, 260), (24800, 280), (32800, 290), (50100, 300), (81300, 310),
     (116000, 320), (148800, 330), (166000, 275)]).ticks b

/-- Anhang 1 zu NG 521.1 (Art. 40 Abs. 6 StG NW, version 1468 in force 2026-01-01): 2023–2025 marginal brackets
retained in the published annex table (ticks = francs × bp). -/
def nwTicksAnhang1 (b : Int) : Int :=
  (Schedule.ofList
    [(0, 0), (11200, 50), (13500, 100), (14600, 120), (15700, 140), (16800, 160), (17900, 180), (19000, 200),
     (20100, 220), (21200, 240), (22300, 260), (23400, 280), (31200, 290), (48000, 300), (78200, 310),
     (111800, 320), (143600, 330), (160300, 275)]).ticks b

/-- Optional flag selecting Anhang 1 (2023 table) instead of Art. 40 Abs. 1 (2026 indexed tariff). -/
def useAnhang1 (g : CanonGlobal) : Bool :=
  TaxKernel.K.«chNwAnhang1».bool g.raw || TaxKernel.K.«chNwAnhang1».bool g.household.raw

/-- StG NW Art. 39 Abs. 1 Ziff. 5: single taxpayer strictly over age 65. -/
def singleOver65 (g : CanonGlobal) : Bool :=
  !g.household.married && g.household.adults.length == 1 && (g.household.adults.headD default).age > 65

/-- Canton of Nidwalden 2026 ordinary PIT parameters (default commune Stans, BFS 1509: Kanton 261% + Gemeinde 235% = 496%). -/
def nwSpec (anhang1 isSingleOver65 : Bool) : CantonIncome.P :=
  { cc := "NW",
    place := "Stans",
    bfs := "1509",
    units := 26100 + 23500,
    bk := clampPct 500 0 7000,
    insS := 1800,
    insM := 3700,
    insSNo := 2700,
    insMNo := 5550,
    insKid := 700,
    insKidNo := 700,
    second := fun _ _ => 1200,
    social := fun f rein =>
      f.kids * 6400 + f.u14 * 3200 +
      (if isSingleOver65 then pos (4000 - divR .halfUp (rein * 5) 100) else 0),
    dNum := 185,
    dDen := 100,
    tariff := fun _ b => if anhang1 then nwTicksAnhang1 b else nwTicks2026 b,
    statute :=
      (if anhang1 then
        "StG NW (NG 521.1, in force 2026-01-01) Art. 40 Abs. 6 & Anhang 1 (2023–2025 tariff table), Art. 40 Abs. 2 (Splitting 1.85)"
      else
        "StG NW (NG 521.1, in force 2026-01-01) Art. 40 Abs. 1 (2026 indexed tariff), Art. 40 Abs. 2 (Splitting 1.85)") ++
      "; Art. 35 (1) Ziff. 7, Art. 36 (1), Art. 39 (1) Ziff. 1/3/5; StV NW (NG 521.11) § A1-8 (5%, max 7,000), § 80 (CHF 100 rounding); Steuerfuss 2026 Stans Kanton 261% + Gemeinde 235% = 496%" }

set_option linter.unusedVariables false in
def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  if ChGlobal.Y2026.Cantons.canton g != "NW" then [] else
  if ChGlobal.Y2026.Cantons.regionalRoute args g || !CantonIncome.supported g then [] else
  let anhang1 := useAnhang1 g
  let p := nwSpec anhang1 (singleOver65 g)
  let f := CantonIncome.facts args g
  let r := CantonIncome.compute p f
  [flatCharge .pit s!"Staats- und Gemeindesteuer NW (Einkommen, {p.place})" r.tax
    (level := .local) (base := r.taxable)
    (statute := s!"{p.statute}; Reineinkommen {r.rein}, steuerbares Einkommen {r.taxable}, einfache Steuer {divR .halfUp r.ticks 10000}")]
  ++ (if f.adults18 > 0 then
    [flatCharge .pit s!"Kopfsteuer NW ({p.place})" 50 (level := .local)
      (statute := "StG NW (NG 521.1, in force 2026-01-01) Art. 57–60: Kopfsteuer Fr. 50 pro steuerpflichtige Person ab 18 Jahren (in ungetrennter Ehe lebender Ehegatte nach Art. 58 Abs. 1 Ziff. 1 befreit; Ertrag politische Gemeinde Stans)")]
  else [])

def family : Family :=
  { name := "1100 Einkommenssteuer & Kopfsteuer Kanton Nidwalden (StG NW Art. 40 Abs. 1 / Anhang 1, Art. 57–60, 2026)",
    covers := [],
    run := charges }

def unsupported (g : CanonGlobal) : List String :=
  if ChGlobal.Y2026.Cantons.canton g != "NW" then [] else
  if !CantonIncome.supported g then
    ["Canton NW: ordinary cantonal and communal income tax computed only for one taxpayer or a married couple without self-employment; not modelled for this line (the Zürich tax is removed)"]
  else
    let m := CantonIncome.municipality g
    [s!"Canton NW 2026: ordinary cantonal and communal income tax ({if useAnhang1 g then "Anhang 1 (2023–2025 table, chNwAnhang1=true)" else "Art. 40 (1) 2026 indexed tariff"}) and Kopfsteuer (Art. 57–60, Fr. 50) computed for Stans (BFS 1509, the default commune; Kanton 261% + Gemeinde 235% = 496%)" ++
      (if m != "" && m != "1509" then s!"; municipality {m} stated: its own multiplier is not held, Stans's is used" else "") ++
      "; travel, meal and third-party childcare costs not claimed, insurance premiums at the maximum deduction, own-care deduction (Art. 39 (1) Ziff. 3) claimed for children under 14, church tax and qualifying-dividend partial taxation not modelled; children under 25 counted as in education"]

/-! Guards: hand calculations from StG NW Art. 40(1) 2026, Anhang 1 (2023), Art. 35–39, StV NW § A1-8 / § 80 -/
private def fNw40 : Facts := { earned := [107500], pillar := true, adults18 := 1 }
private def fNwM : Facts := { married := true, earned := [107500, 0], pillar := true, kids := 2, u14 := 2, adults18 := 2 }
private def fNwHigh : Facts := { earned := [188800], pillar := true, adults18 := 1 }
private def fNwSenior : Facts := { earned := [53000], pillar := true, adults18 := 1 }

-- CH_nw40 (wages 120,000 -> earned 107,500): bk 5,375, ins 1,800 -> rein 100,325 -> taxable 100,300
-- Art. 40(1) 2026: simple 2,457.10 × 4.96 = 12,187.216 -> 12,187 (+ Kopfsteuer 50 = 12,237)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (nwSpec false false) fNw40 == { rein := 100325, taxable := 100300, ticks := 24571000, tax := 12187 }
-- Anhang 1 (2023): simple 2,486.40 × 4.96 = 12,332.544 -> 12,333 (+ Kopfsteuer 50 = 12,383; +146 vs 2026)
#guard compute (nwSpec true false) fNw40 == { rein := 100325, taxable := 100300, ticks := 24864000, tax := 12333 }

-- Married, 1 earner (107,500), 2 children under 14: bk 5,375, ins 3,700 + 1,400 = 5,100 -> rein 97,025;
-- social = 2×6,400 + 2×3,200 = 19,200 -> taxable 77,800; splitting rb = 77,800 × 100 / 185 = 42,054
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (nwSpec false false) fNwM == { rein := 97025, taxable := 77800, ticks := 12927187, tax := 6412 }
#guard compute (nwSpec true false) fNwM == { rein := 97025, taxable := 77800, ticks := 13373038, tax := 6633 }

-- High income above top bracket (166,000 -> 2.75%): earned 188,800 -> bk 7,000 (cap), ins 1,800 -> taxable 180,000
-- Art. 40(1) 2026: 45,610,000 + 14,000 × 275 = 49,460,000 -> 4,946.00 × 4.96 = 24,532.16 -> 24,532
-- Anhang 1 (2023): 44,116,000 + 19,700 × 275 = 49,533,500 -> 4,953.35 × 4.96 = 24,568.616 -> 24,569
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (nwSpec false false) fNwHigh == { rein := 180000, taxable := 180000, ticks := 49460000, tax := 24532 }
#guard compute (nwSpec true false) fNwHigh == { rein := 180000, taxable := 180000, ticks := 49533500, tax := 24569 }

-- Single over age 65 (Art. 39 Abs. 1 Ziff. 5): earned 53,000 -> bk 2,650, ins 1,800 -> rein 48,550;
-- Altersabzug = 4,000 - round(48,550 × 0.05) = 4,000 - 2,428 = 1,572 -> taxable 46,900
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard compute (nwSpec false true) fNwSenior == { rein := 48550, taxable := 46900, ticks := 8393000, tax := 4163 }

-- Threshold boundary checks: 11,600 (2026 0%) vs 11,200 (Anhang 1 0%)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nwTicks2026 11600 == 0 && nwTicks2026 11700 == 5000
#guard nwTicksAnhang1 11200 == 0 && nwTicksAnhang1 11600 == 20000

end ChGlobal.Y2026.Req90NwPit

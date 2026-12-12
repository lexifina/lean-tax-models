import PtGlobal.Y2026.Pit.Minimo

-- Copied from the vendored 1.x `PTTax/Years.lean` by y2026/tools/pit_copy.py (namespace PTTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Tax years 2022-2025 (round 2, improve-continental)

Each year's parameters with the dated text they come from. Earlier wordings of the CIRS are the Autoridade
Tributária's "Redações anteriores" pages (info.portaldasfinancas.gov.pt/.../cirs_rep/ra/Pages/<art>ra_<YYYYMM>.aspx,
"em vigor até" YYYY-MM), saved in `../law/hist/` (fetched 2026-11-19):
* art. 68: `irs68ra_202212` (Lei n.º 12/2022, de 27 de junho: income 2022), `irs68ra_202312` (Lei n.º 24-D/2022,
  de 30 de dezembro: income 2023), `irs68ra_202412` + `CIRS_68_Lei332024.png` (Lei n.º 33/2024, de 7 de agosto:
  income 2024; it replaced the Lei 82/2023 table of `irs68ra_202408` for the whole of 2024);
* art. 70: `irs70ra_202212` (Lei n.º 114/2017 wording: n.º 1 "rendimento líquido de imposto inferior a 1,5 x 14 x
  (valor do IAS)", n.º 2 the family exemptions, n.º 4 "não pode, por titular, ser inferior ao valor anual da
  retribuição mínima mensal"); `irs70ra_202312`: the Lei 24-D/2022 abatimento model, generally effective from 2024, but Lei 24-D/2022 art. 225 applies its
  abatimento in 2023 with factors 2.3 / 1.3 and divisor 3.3 (official AT act, owners/PT/FIXES.md); `irs70ra_202412`: income 2024, VR "maior valor entre 11 480 e 1,5 x 14 x IAS" (Lei 82/2023),
  b) factor 2,60 and L with 3,60 (Lei 82/2023), c) factor 1,35 (Lei 34/2024);
* art. 25: `irs25ra_202312` (income 2022 and 2023: n.º 1 a) "(euro) 4 104"), `irs25ra_202412` (income 2024:
  4 104 and n.º 7 "O valor referido na alínea a) do n.º 1 é atualizado anualmente à taxa de atualização do IAS"
  (Lei n.º 32/2024, de 7 de agosto); the IAS rose 6 % for 2024: 4 104 x 1,06 = 4 350,24);
* art. 78-A: `irs78ara_202212` (income 2022, Lei 12/2022: n.º 3 a) + 300 for the second and later dependents up to
  three years, b) + 150 for those over three and up to six; n.º 4 not cumulative with n.º 2), current wording (Lei
  24-D/2022, from 2023: + 300 for the second and later dependents up to six years).
* IAS: 443,20 € (2022, Portaria n.º 294/2021, de 13 de dezembro), 480,43 € (2023, Portaria n.º 298/2022, de 16 de
  dezembro), 509,26 € (2024, Portaria n.º 421/2023, de 11 de dezembro).
* Retribuição mínima mensal garantida: 705 € (2022, Decreto-Lei n.º 109-B/2021, arts. 2, 3, 11, de 7 de dezembro), 760 € (2023,
  Decreto-Lei n.º 85-A/2022, de 22 de dezembro).
* Unchanged 2022-2025: art. 68-A (2,5 % / 5 %), art. 69, art. 78-B n.º 1 (250 € per taxpayer), the 11 % employee
  contribution (Código Contributivo art. 53).
* Abono de família 2023: Portaria 34/2023 arts. 2-4, effective 1 January 2023 (art. 7); 2024: Portaria 422/2023.
  Abono 2022 uses the January-June and July-December schedules (Portarias 276/2019 and 224/2022).
  Garantia para a infância and separate extraordinary supports are not modelled.
  IRS Jovem before 2025 is not modelled (art. 12-B had other percentages and caps before Lei 45-A/2024).
-/

namespace PTTax26
open TaxKernel

/-- One tax year's parameters (money in cents, rates as in `Params`). -/
structure YP where
  year : Nat
  rows : List (Int × Int × Int)
  firstRate : Int          -- column A of the 1st escalão, pcm
  lim1 : Int               -- limit of the 1st escalão, cents
  bands : Schedule
  ias : Int
  dedEsp : Int
  meNew : Bool             -- the abatimento model of art. 70 (from income 2024) or the Lei 114/2017 floor
  meRef : Int              -- VR (new) / the floor of n.º 1 and n.º 4 (old), cents
  meBnum : Int             -- b) factor x 100
  meLdiv : Int             -- the divisor of L x 100
  meCnum : Int             -- c) factor x 100
  famEx34 : Int            -- old n.º 2 a): coletável up to which 3-4 dependents pay no art. 68 tax (0 = none)
  famEx5 : Int             -- old n.º 2 b): 5 or more dependents
  depSecUnder3 : Int       -- art. 78-A n.º 3: second and later dependents up to three years
  depSec4to6 : Int         -- art. 78-A n.º 3: second and later dependents over three, up to six
  abono : Bool             -- abono amounts modelled for this year
  jovem : Bool             -- IRS Jovem (Lei 45-A/2024 wording) applies
  abonoM : List (Int × Int × Int) := abonoMonthly   -- monthly amounts by escalão (≤ 36, 36-72, > 72 months)
  abonoMaj2 : List Int := abonoMajTwo
  abonoMajN : List Int := abonoMajMore
  abonoMonoFirstBps : Int := 100 * abonoMonoPct
  abonoMonoOtherBps : Int := 100 * abonoMonoPct
  abonoIncomeLimitsTenths : List Int := abonoLimitsTenths
  -- DL 176/2003 art. 14: the IAS for the escalão limits, that of the reference-income year (0 = this year's IAS)
  abonoIncomeIas : Int := 0
  -- (30 Nov 2026): share of the art. 68.º-A rates (bp; 7000 in the Azores, DLR 2/99/A art. 4.º)
  solidarityBp : Int := 10000

def y2025 : YP :=
  { year := 2025, rows := art68Rows, firstRate := art68FirstRate, lim1 := lim1, bands := art68Bands, ias := ias,
    dedEsp := dedEspecifica, meNew := true, meRef := meRef, meBnum := 260, meLdiv := 360, meCnum := 135,
    famEx34 := 0, famEx5 := 0, depSecUnder3 := dedSecondUnder6, depSec4to6 := dedSecondUnder6, abono := true,
    jovem := true }

def y2024 : YP :=
  { year := 2024,
    rows := [(7703, 16500, 13000), (11623, 22000, 14180), (16472, 25000, 16482), (21321, 32000, 18419),
             (27146, 35500, 21334), (39791, 43500, 25835), (43000, 45000, 27154), (80000, 48000, 35408)],
    firstRate := 13000, lim1 := eur 7703,
    bands := Schedule.ofList [(0, 1300), (770300, 1650), (1162300, 2200), (1647200, 2500), (2132100, 3200),
      (2714600, 3550), (3979100, 4350), (4300000, 4500), (8000000, 4800)],
    ias := 50926, dedEsp := 435024,
    meNew := true, meRef := max (eur 11480) (15 * 14 * 50926 / 10), meBnum := 260, meLdiv := 360, meCnum := 135,
    famEx34 := 0, famEx5 := 0, depSecUnder3 := eur 300, depSec4to6 := eur 300, abono := true, jovem := false,
    -- Portaria n.º 422/2023, de 11 de dezembro (effects from 1 January 2024), art. 2 n.º 1: 1.º escalão € 183,03 /
    -- € 72,00; 2.º € 154,92 / € 72,00; 3.º € 126,57 / € 56,86 / € 52,09; 4.º € 84,75 / € 42,91; art. 3 a)
    -- € 62,25 / 55,24 / 52,09 / 37,64, b) € 102,51 / 88,47 / 82,18 / 53,38; art. 4 n.º 1 monoparental + 50 %
    -- (law/hist/Portaria_422_2023.pdf). Escalão limits: DL 176/2003 art. 14 (x 14 x IAS 2024).
    abonoM := [(18303, 7200, 7200), (15492, 7200, 7200), (12657, 5686, 5209), (8475, 4291, 0)],
    abonoMaj2 := [6225, 5524, 5209, 3764], abonoMajN := [10251, 8847, 8218, 5338] }

def y2023 : YP :=
  { year := 2023,
    rows := [(7479, 21000, 14500), (11284, 26500, 16692), (15992, 28500, 19579), (20700, 35000, 21608),
             (26355, 37000, 24482), (38632, 43500, 28460), (50483, 45000, 31991), (78834, 48000, 36669)],
    firstRate := 14500, lim1 := eur 7479,
    bands := Schedule.ofList [(0, 1450), (747900, 2100), (1128400, 2650), (1599200, 2850), (2070000, 3500),
      (2635500, 3700), (3863200, 4350), (5048300, 4500), (7883400, 4800)],
    ias := 48043, dedEsp := eur 4104,
    -- Lei 24-D/2022 art. 225: "2,3", "1,3", divisor "3,3" for income obtained in 2023.
    -- Art. 70(1): "maior valor entre 10 640 e 1,5 x 14 x IAS"; IAS 2023: Portaria 298/2022 art. 2.
    meNew := true, meRef := max (15 * 14 * 48043 / 10) (eur 10640), meBnum := 230, meLdiv := 330, meCnum := 130,
    famEx34 := eur 11320, famEx5 := eur 15560, depSecUnder3 := eur 300, depSec4to6 := eur 300, abono := true,
    jovem := false,
    -- Portaria 34/2023 art. 2(1), "montantes mensais", effective 1 January 2023 (art. 7):
    -- a) "€ 161,03" up to 36 months, "€ 50,00" above; b) "€ 132,92" / "€ 50,00";
    -- c) "€ 104,57" / "€ 34,86" / "€ 30,09" (up to 36, up to 72, above 72 months);
    -- d) "€ 62,75" / "€ 20,91" (up to 36 / 72 months; no older-child payment).
    abonoM := [(16103, 5000, 5000), (13292, 5000, 5000), (10457, 3486, 3009), (6275, 2091, 0)],
    -- Art. 3(a), "dois titulares": "€ 40,25" / "€ 33,24" / "€ 30,09" / "€ 15,69";
    -- art. 3(b), "mais de dois titulares": "€ 80,51" / "€ 66,47" / "€ 60,18" / "€ 31,38".
    abonoMaj2 := [4025, 3324, 3009, 1569], abonoMajN := [8051, 6647, 6018, 3138],
    -- Art. 4(1)-(2): "50 %" (first class), "42,5 %" (second to fourth classes);
    -- Lei 24-D/2022 art. 86(2): "retroativos a 1 de janeiro de 2023".
    abonoMonoFirstBps := 5000, abonoMonoOtherBps := 4250 }

def y2022 : YP :=
  { year := 2022,
    rows := [(7116, 23000, 14500), (10736, 26500, 17366), (15216, 28500, 20055), (19696, 35000, 21976),
             (25076, 37000, 24770), (36757, 43500, 28657), (48033, 45000, 32141), (75009, 48000, 36766)],
    firstRate := 14500, lim1 := eur 7116,
    bands := Schedule.ofList [(0, 1450), (711600, 2300), (1073600, 2650), (1521600, 2850), (1969600, 3500),
      (2507600, 3700), (3675700, 4350), (4803300, 4500), (7500900, 4800)],
    ias := 44320, dedEsp := eur 4104,
    meNew := false, meRef := max (15 * 14 * 44320 / 10) (14 * eur 705), meBnum := 0, meLdiv := 100, meCnum := 0,
    famEx34 := eur 11320, famEx5 := eur 15560, depSecUnder3 := eur 300, depSec4to6 := eur 150, abono := true,
    jovem := false,
    -- July-December 2022: Portaria 224/2022 arts. 2-3, "a partir de 1 de julho de 2022".
    -- Art. 2(1)(a)-(b): "€ 149,85" / "€ 50" / "€ 41"; "€ 123,69" / "€ 50" / "€ 41".
    -- (c)-(d): "€ 97,31" / "€ 32,44" / "€ 28"; "€ 58,39" / "€ 19,46" (no amount above 72 months).
    abonoM := [(14985, 5000, 4100), (12369, 5000, 4100), (9731, 3244, 2800), (5839, 1946, 0)],
    -- Portaria 276/2019 art. 3(a), "dois titulares": "€ 37,46" / "€ 30,93" / "€ 28,00" / "€ 14,60";
    -- art. 3(b), "mais de dois titulares": "€ 74,92" / "€ 61,86" / "€ 56,00" / "€ 29,20".
    -- These provisions are unchanged by Portaria 224/2022 (which changes only art. 2).
    abonoMaj2 := [3746, 3093, 2800, 1460], abonoMajN := [7492, 6186, 5600, 2920],
    -- Portaria 276/2019 art. 4(1): monoparental "35 %" throughout 2022.
    abonoMonoFirstBps := 3500, abonoMonoOtherBps := 3500 }

/-- January-June 2022, before Portaria 224/2022 and DL 56/2022 take effect.
The nominal amounts are the continuing Portaria 276/2019 art. 2 schedule, not an inferred annual indexation.
Both 2022 instruments give their new rules effect from "1 de julho de 2022". -/
def y2022FirstHalf : YP :=
  { y2022 with
    -- Portaria 276/2019 art. 2(1)(a)(v)-(vi): "€ 49,95" / "€ 37,46";
    -- (b)(v)-(vi): "€ 41,23" / "€ 30,93". Other age/class amounts are unchanged by the July amendment.
    abonoM := [(14985, 4995, 3746), (12369, 4123, 3093), (9731, 3244, 2800), (5839, 1946, 0)],
    -- Lei 42/2016 art. 251, DL 176/2003 art. 14(2): "0,5" / "1" / "1,5" / "2,5".
    -- DL 56/2022 arts. 2 and 4 changes the third bound to "1,7" with effects from July.
    abonoIncomeLimitsTenths := [5, 10, 15, 25] }

/-- Round 10: the art. 68 table **in force at the start of 2025** (AT "Redações anteriores", wording in force until July
2025, `../law/hist/irs68_ra202507.html`): limits "(Redação da Lei n.º 45-A/2024, de 31 de dezembro)" 8 059 ... 83 696 and
rates A and B "(Redação da Lei n.º 33/2024, de 7 de agosto)": 13,00 / 13,000; 16,50 / 14,180; 22,00 / 16,482;
25,00 / 18,419; 32,00 / 21,334; 35,50 / 25,835; 43,50 / 27,154; 45,00 / 35,408; 48,00. Lei n.º 55-A/2025 replaced it in
July 2025 for the whole year (the statute-mode table). Used only under `--start-of-year`, the convention of Eurostat's
earn_net ESMS section 3.4: "Income tax and social security contributions parameters refer to the beginning of the
fiscal year, i.e. changes occurring later during the year are ignored." -/
def y2025start : YP :=
  { y2025 with
    rows := [(8059, 16500, 13000), (12160, 22000, 14180), (17233, 25000, 16482), (22306, 32000, 18419),
             (28400, 35500, 21334), (41629, 43500, 25835), (44987, 45000, 27154), (83696, 48000, 35408)]
    firstRate := 13000
    bands := art68BandsOE2025 }

-- Y2026 (builder 2)
/-- Rendimentos 2026 (y2026 S3; research pt.json pit, A): CIRS art. 68.º n.º 1 as written by Decreto-Lei n.º 212/2026
(4.11.2026, Lei n.º 64-B/2026; "A redução aplica-se aos rendimentos obtidos em 2026, produzindo efeitos desde 1 de
janeiro"): 12,2 / 15,2 / 20,7 / 23,6 / 30,6 / 34,6 / 43,1 / 44,6 / 48 % on the OE 2026 (Lei 73-A/2025) limits 8 342 /
12 587 / 17 838 / 23 089 / 29 397 / 43 090 / 46 566 / 86 634; the taxa média column is computed (half up, 3 decimals,
as the 2025 table). Kept at 2025 values, not read for 2026 (builder query): IAS, dedução específica, mínimo de
existência (art. 70.º), dependants, abono de família, IRS Jovem amounts. -/
def y2026 : YP :=
  { y2025 with
    year := 2026
    rows := [(8342, 15200, 12200), (12587, 20700, 13212), (17838, 23600, 15416), (23089, 30600, 17277), (29397, 34600, 20136), (43090, 43100, 24732), (46566, 44600, 26103), (86634, 48000, 34658)]
    firstRate := 12200
    lim1 := eur 8342
    -- Y2026 (builder 2, top-up): IAS 2026 537,13 (Portaria 480-A/2025/1, A); art. 25.º 8,54 x IAS = 4 587,09;
    -- art. 70.º minimo de existencia max(12 880; 1,5 x 14 x IAS) = 12 880 (OE 2026, A)
    ias := 53713
    -- Portaria n.º 60/2026/1 (5 Feb 2026, effects from 1 January 2026), amounts as the Segurança Social Guia Prático
    -- Abono de Família (14 July 2026) prints them; two-child increase in the 4.º escalão 39,28 (= 38,43 x 1,022; the
    -- guide prints 9,28). DL 176/2003 art. 14: 2026 classes use 2025 reference income against the 2025 IAS, 522,50.
    abonoM := [(19098, 7513, 7513), (16165, 7513, 7513), (13207, 5933, 5435), (8843, 4477, 0)]
    abonoMaj2 := [6496, 5764, 5435, 3928]
    abonoMajN := [10696, 9232, 8576, 5570]
    abonoIncomeIas := 52250
    dedEsp := 854 * 53713 / 100
    meRef := max (eur 12880) (15 * 14 * 53713 / 10)
    bands := Schedule.ofList [(0, 1220), (834200, 1520), (1258700, 2070), (1783800, 2360), (2308900, 3060), (2939700, 3460), (4309000, 4310), (4656600, 4460), (8663400, 4800)] }

/-- The parameters of tax year `y` (2022-2025); other years fall back to 2025 (flagged in `unsupported`). -/
def ypFor : Nat → YP
  | 2022 => y2022 | 2023 => y2023 | 2024 => y2024
  -- Y2026 (builder 2)
  | 2026 => y2026
  | _ => y2025

-- Y2026 (builder 2): 2026 has its own record (y2026)
def yearSupported (y : Nat) : Bool := 2022 ≤ y && y ≤ 2026

/-! ## (30 Nov 2026): the autonomous regions' IRS tables for rendimentos 2026

* Madeira: DLR n.º 3/2001/M art. 2.º n.º 1 as written by DLR n.º 8/2025/M (in force 31.12.2025): "A tabela de taxas do
  imposto aplicável aos sujeitos passivos de IRS residentes na Região Autónoma da Madeira, em substituição da tabela de
  taxas gerais previstas no artigo 68.º do CIRS": 8,75 / 10,99 / 14,84 / 16,87 / 21,77 / 24,43 / 30,17 / 31,22 / 33,60 %,
  taxa média 8,750 / 9,505 / 11,076 / 12,394 / 14,406 / 17,591 / 18,530 / 24,399, on the limits 8 342 ... 86 634;
  art. 2.º-A: the taxa adicional de solidariedade at 2,5 % / 5 % above 80 000 / 250 000 (= CIRS art. 68.º-A).
* Açores: DLR n.º 2/99/A art. 4.º n.º 1 (DLR 15-A/2021/A): "Às taxas nacionais do imposto sobre o rendimento das
  pessoas singulares, em vigor em cada ano, é aplicada uma redução de 30 %", n.º 2 a) residents: the 2026 national
  art. 68.º table (DL 212/2026) x 0,7 in both columns (column B rounded half up to 3 decimals) and the art. 68.º-A
  rates x 0,7 (1,75 % / 3,5 %). -/
def y2026madeira : YP :=
  { y2026 with
    rows := [(8342, 10990, 8750), (12587, 14840, 9505), (17838, 16870, 11076), (23089, 21770, 12394), (29397, 24430, 14406), (43090, 30170, 17591), (46566, 31220, 18530), (86634, 33600, 24399)]
    firstRate := 8750
    bands := Schedule.ofList [(0, 875), (834200, 1099), (1258700, 1484), (1783800, 1687), (2308900, 2177), (2939700, 2443), (4309000, 3017), (4656600, 3122), (8663400, 3360)] }

def y2026azores : YP :=
  { y2026 with
    rows := y2026.rows.map fun (l, a, b) => (l, divR .halfUp (7 * a) 10, divR .halfUp (7 * b) 10)
    firstRate := divR .halfUp (7 * y2026.firstRate) 10
    bands := Schedule.ofList [(0, 854), (834200, 1064), (1258700, 1449), (1783800, 1652), (2308900, 2142), (2939700, 2422), (4309000, 3017), (4656600, 3122), (8663400, 3360)]
    solidarityBp := 7000 }

/-- The household's `region`: "madeira" (PT-30), "azores" (PT-20) or "" (mainland / not given). -/
def regionKey (r : Option String) : String :=
  match r with
  | some s =>
    let t := s.toLower
    if ["pt-30", "madeira", "ram", "região autónoma da madeira"].contains t then "madeira"
    else if ["pt-20", "azores", "açores", "acores", "raa", "região autónoma dos açores"].contains t then "azores"
    else ""
  | none => ""

/-- 2026 only: the regional table replaces the year's parameters; every other year and region is unchanged. -/
def regionalYP (k : String) (p : YP) : YP :=
  if p.year != 2026 then p else if k == "madeira" then y2026madeira else if k == "azores" then y2026azores else p

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard y2026azores.rows == [(8342, 10640, 8540), (12587, 14490, 9248), (17838, 16520, 10791), (23089, 21420, 12094), (29397, 24220, 14095), (43090, 30170, 17312), (46566, 31220, 18272), (86634, 33600, 24261)]
#guard y2026azores.firstRate == 8540
#guard (regionalYP "madeira" y2025).rows == y2025.rows && (regionalYP "" y2026).firstRate == 12200

/-! ## Art. 68 / 69 for a year -/

def art68ScaledY (p : YP) (n x : Int) : Int :=
  p.rows.foldl
    (fun acc (r : Int × Int × Int) =>
      let lim := n * eur r.1
      if lim ≤ x then lim * r.2.2 + (x - lim) * r.2.1 else acc)
    (x * p.firstRate)

def art68ScaledByY (p : YP) (bands : Bool) (n x : Int) : Int :=
  if bands then 10 * (p.bands.mapLo (n * ·)).ticks (pos x) else art68ScaledY p n (pos x)

/-! ## Art. 70 abatimento (the model in force from income 2024) for a year -/

/-- Limite despesas gerais / Taxa 1.º escalão, in cents, rounded half up to the cent (the statute names no
rounding; 2025: exactly 2 000 €; 2024: 250 / 13 % = 1 923,08 €). -/
def meGY (p : YP) : Int := divR .halfUp (limDespesasGerais * 100000) p.firstRate

/-- S x L in cents, S = the divisor x 100: S·VR + 100·(Lim1 − G). -/
def meLS (p : YP) : Int := p.meLdiv * p.meRef + 100 * (p.lim1 - meGY p)

def meRawY (p : YP) (rb de : Int) : Int :=
  let g := meGY p
  if rb ≤ p.meRef then pos (p.meRef - de - g)
  else if p.meLdiv * rb ≤ meLS p then
    divR .halfUp (pos (100 * p.meRef - p.meBnum * (rb - p.meRef) - 100 * de - 100 * g)) 100
  else divR .halfUp (pos ((100 + p.meCnum) * meLS p - 100 * p.meLdiv * p.lim1 - p.meCnum * p.meLdiv * rb
      - 100 * p.meLdiv * de)) (100 * p.meLdiv)

def meAbateY (p : YP) (rb de : Int) : Int := if p.meNew then min (meRawY p rb de) (pos (rb - de)) else 0

/-! ## Checks: the year functions reproduce the 2025 ones, and the earlier years' tables -/

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 500000, 805900, 1216000, 1500000, 2840000, 4498700, 9000000].all fun x =>
  art68ScaledY y2025 1 x == art68Scaled 1 x && art68ScaledY y2025 2 x == art68Scaled 2 x
#guard [0, 1000000, 1218000, 1300000, 1386305, 1400000, 1600000, 2000000].all fun rb =>
  meAbateY y2025 rb 446215 == meAbate rb 446215
-- OECD 2022 S67: rendimento coletável 9 120,84 € -> 1 492,93 € (art. 68 n.º 2: 7 116 x 14,5 % + excess x 23 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (art68ScaledY y2022 1 912084) 100000 = 149293
-- 2023: 10 301,74 € -> 7 479 x 14,5 % + 2 822,74 x 21 % = 1 677,23 €
#guard divR .halfUp (art68ScaledY y2023 1 1030174) 100000 = 167723
-- Madeira 20 000 €: 17 838 x 11,076 % + 2 162 x 16,87 % = 2 340,47 €; Açores: 17 838 x 10,791 % + 2 162 x 16,52 % = 2 282,06 €
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (art68ScaledY y2026madeira 1 2000000) 100000 == 234047
#guard divR .halfUp (art68ScaledY y2026azores 1 2000000) 100000 == 228206

end PTTax26

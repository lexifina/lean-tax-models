
-- Copied from the vendored 1.x `DeTax/Pap.lean` by y2026/tools/pit_copy.py (namespace DeTax26). The copy had kept the
-- PAP 2025 unchanged (no `-- Y2026` patch); B10 (12 Dec 2026, LAW_FIX) translated the PAP 2026 below. The vendored
-- 2025 original (`DeTax/Pap.lean`, tested by `DeTax/PapBmf.lean`) is unchanged.
/-!
# The BMF's Programmablaufplan (PAP) for the Lohnsteuer 2026, as executable Lean

Source: BMF-Schreiben of 12 November 2025, IV C 5 - S 2361/00025/016/028, Anlage 1 "Programmablaufplan für die
maschinelle Berechnung der vom Arbeitslohn einzubehaltenden Lohnsteuer, des Solidaritätszuschlags und der
Maßstabsteuer für die Kirchenlohnsteuer für 2026" (Stand 12.11.2025 (endgültig); § 39b Absatz 6 EStG;
`law/bmf_pap2026_anlage1_b10_20261212.pdf`, text `.txt`), and the BMF's XML pseudo-code of the same PAP
`Lohnsteuer2026.xml` (bmf-steuerrechner.de, "Stand: 2025-10-23 12:40", ITZBund Berlin;
`law/bmf_lohnsteuer2026_xml_b10_20261212.xml`), which the BMF publishes so that programs reproduce its calculator
exactly ("Um Rundungsfehlern beim Einsatz von Gleitkommazahlen ... zu vermeiden, wird der Einsatz einer Klasse für
numerisches Rechnen empfohlen (BigDecimal)").

Translated method by method for the *laufender Arbeitslohn* (no sonstige Bezüge: `SONSTB = MBV = 0`, so `MSONST`
only zeroes its outputs) and **without Versorgungsbezüge** (`VBEZ = 0`): `MPARA`, `MRE4JL`, `MRE4` (with
`ZVBEZJ = 0`), `MRE4ALTE`, `MRE4ABZ`, `MBERECH`, `MZTABFB`, `MLSTJAHR`, `UPEVP`, `MVSPKVPV`, `MVSPHB`, `UPMLST`,
`UPTAB26`, `MST5_6`, `UP5_6`, `MSOLZ`, `UPANTEIL`, `UPLSTLZZ`.

Changes against the PAP 2025 (BMF-Schreiben Nr. 2 and the XML): the Vorsorgepauschale (`UPEVP`, `MVSPKVPV`,
`MVSPHB`: no Mindestvorsorgepauschale; a Teilbetrag for the Arbeitslosenversicherung, 1,3 % of the wage up to the
BBG RV/ALV 101 400 €, within a Höchstbetrag of 1 900 € together with KV/PV; private KV/PV = the reported `PKPV` less
the reported employer subsidy `PKPVAGZ`; new input `ALV`); `MPARA` (BBG KV/PV 69 750 €, GFB 12 348 €, Soli-Freigrenze
20 350 €, W1–W3 for Steuerklassen V/VI 14 071 / 34 939 / 222 260 €); `MZTABFB` (Kinderfreibetrag 9 756 / 4 878 €);
`UPTAB26` (EStG § 32a 2026: 914,51 / 173,10 / 1 034,87 / 11 135,63 / 19 470,38, zone edges 17 800 / 69 879 /
277 826 €); `UP5_6` now rounds 1,25 × ZX and 0,75 × ZX down to whole euros.

BigDecimal is modelled with integers at the scale the pseudo-code fixes at each step:
* amounts in euros "mit 2 Dezimalstellen" are held in cents;
* `setScale(n, ROUND_DOWN)` truncates towards zero (`Int.tdiv`), `ROUND_UP` rounds away from zero;
* rates are held in millionths (`KVSATZAN` = 0.0845 ↦ 84 500).
-/

namespace DeTax26.Pap

/-- `a / d` truncated towards zero (BigDecimal `ROUND_DOWN`), `d > 0`. -/
def down (a d : Int) : Int := Int.tdiv a d

/-- `a / d` rounded away from zero (BigDecimal `ROUND_UP`), `d > 0`. -/
def up (a d : Int) : Int := if 0 ≤ a then (a + d - 1) / d else -((-a + d - 1) / d)

/-- The inputs of the PAP 2026 used here (names as in the XML). Amounts in cents. -/
structure In where
  /-- Lohnzahlungszeitraum: 1 Jahr, 2 Monat, 3 Woche, 4 Tag. -/
  LZZ : Nat := 1
  /-- Steuerpflichtiger Arbeitslohn für den Lohnzahlungszeitraum, in Cent. -/
  RE4 : Int
  STKL : Nat := 1
  /-- Zahl der Freibeträge für Kinder, in Zehnteln (0,5 ↦ 5). -/
  ZKF10 : Int := 0
  /-- 0: pflichtversichert in der gesetzlichen Rentenversicherung (oder berufsständisch); 1: nicht. -/
  KRV : Nat := 0
  /-- 0: pflichtversichert in der Arbeitslosenversicherung; 1: nicht (new in the PAP 2026). -/
  ALV : Nat := 0
  /-- Kassenindividueller Zusatzbeitragssatz in hundredths of a per cent (2,90 % ↦ 290); default: the
  durchschnittlicher Zusatzbeitrag 2026 of 2,9 % (BMF-Schreiben Nr. 2). -/
  KVZbp : Int := 290
  /-- 0 gesetzlich, 1 ausschließlich privat krankenversichert. -/
  PKV : Nat := 0
  /-- Mitgeteilte monatliche Beiträge zur privaten Basiskranken- und Pflege-Pflichtversicherung, in cents. -/
  PKPV : Int := 0
  /-- Monatlicher Arbeitgeberzuschuss zur privaten Basiskranken- und Pflege-Pflichtversicherung, in cents (new in
  the PAP 2026; replaces the computed employer subsidy of `PKV = 2`). -/
  PKPVAGZ : Int := 0
  PVS : Nat := 0
  PVZ : Nat := 0
  /-- Number of PV reductions for the 2nd to 5th child (0–4). -/
  PVA : Int := 0
  /-- Religionsgemeinschaft (0: none). -/
  R : Nat := 0
  ALTER1 : Nat := 0
  AJAHR : Int := 0
  LZZFREIB : Int := 0
  LZZHINZU : Int := 0
  /-- Faktor in thousandths (1,000 ↦ 1000). -/
  f1000 : Int := 1000
  deriving Repr

structure Out where
  LSTLZZ : Int
  SOLZLZZ : Int
  BK : Int
  /-- The PAP 2026 has no output `VKVLZZ` any more; kept for the `--pap` JSON interface, always 0. -/
  VKVLZZ : Int
  VFRB : Int
  WVFRB : Int
  /-- Internal values kept for tests: the zu versteuernder Jahresbetrag in cents and the annual tax. -/
  ZVEc : Int
  LSTJAHR : Int
  JBMG : Int
  VSP : Int
  deriving Repr

/-- `TAB4` (Altersentlastungsbetrag, Prozentsatz) in thousandths, index `K` = 1 … 54 (`AJAHR − 2004`). -/
def tab4 (k : Int) : Int :=
  if k ≤ 1 then 400 else if k ≤ 16 then 400 - 16 * (k - 1) else if k ≤ 18 then 160 - 8 * (k - 16)
  else if k ≤ 54 then 144 - 4 * (k - 18) else 0

/-- `TAB5` (Altersentlastungsbetrag, Höchstbetrag in euros). -/
def tab5 (k : Int) : Int :=
  if k ≤ 1 then 1900 else if k ≤ 16 then 1900 - 76 * (k - 1) else if k ≤ 18 then 760 - 38 * (k - 16)
  else if k ≤ 54 then 684 - 19 * (k - 18) else 0

/-- **UPTAB26** for a whole-euro amount `X` (the PAP 2026 calls it only with `X` set to scale 0: from `UPMLST`, and
from `UP5_6` with `(ZX × 1,25).setScale(0, ROUND_DOWN)` and `(ZX × 0,75).setScale(0, ROUND_DOWN)`). Returns `ST`
before the factor `KZTAB`. -/
def uptab26 (X : Int) : Int :=
  if X < 12348 + 1 then 0                                    -- X < GFB + 1
  else if X < 17800 then
    -- Y = (X − GFB) / 10000, 6 Dezimalstellen, ROUND_DOWN: exact, Y·10⁶ = (X − 12 348)·100
    let Y6 := (X - 12348) * 100
    let RW8 := Y6 * 91451 + 1400 * 100000000              -- RW = Y × 914,51 + 1 400 (scale 10⁸)
    down (RW8 * Y6) 100000000000000                         -- ST = (RW × Y).setScale(0, ROUND_DOWN)
  else if X < 69879 then
    let Y6 := (X - 17799) * 100                             -- Y = (X − 17 799) / 10000
    let RW8 := Y6 * 17310 + 2397 * 100000000                -- RW = Y × 173,1 + 2 397
    down (RW8 * Y6 + 103487 * 1000000000000) 100000000000000   -- (RW × Y + 1 034,87).setScale(0, DOWN)
  else if X < 277826 then down (X * 42 - 1113563) 100       -- (X × 0,42 − 11 135,63)
  else down (X * 45 - 1947038) 100                          -- (X × 0,45 − 19 470,38)

/-- `UP5_6` (Steuerklassen V, VI): twice the difference between the tax on 1,25 × ZX and 0,75 × ZX (each rounded
down to whole euros), at least 14 % of ZX. `ZX` in whole euros. -/
def up56 (ZX : Int) : Int :=
  let ST1 := uptab26 (down (ZX * 125) 100)    -- X = (ZX × 1,25).setScale(0, ROUND_DOWN)
  let ST2 := uptab26 (down (ZX * 75) 100)     -- X = (ZX × 0,75).setScale(0, ROUND_DOWN)
  let DIFF := (ST1 - ST2) * 2
  let MIST := down (ZX * 14) 100
  if MIST > DIFF then MIST else DIFF

/-- `MST5_6`. `ZZX` = X in whole euros. -/
def mst56 (ZZX : Int) : Int :=
  let W1 : Int := 14071
  let W2 : Int := 34939
  let W3 : Int := 222260
  if ZZX > W2 then
    let ST := up56 W2
    if ZZX > W3 then
      let ST := down (ST * 100 + (W3 - W2) * 42) 100
      down (ST * 100 + (ZZX - W3) * 45) 100
    else down (ST * 100 + (ZZX - W2) * 42) 100
  else
    let ST := up56 ZZX
    if ZZX > W1 then
      let VERGL := ST
      let ST' := up56 W1
      let HOCH := down (ST' * 100 + (ZZX - W1) * 42) 100
      if HOCH < VERGL then HOCH else VERGL
    else ST

/-- `UPANTEIL`: the share of an annual amount `JW` (cents) for the pay period. -/
def anteil (LZZ : Nat) (JW : Int) : Int :=
  match LZZ with
  | 1 => JW
  | 2 => down JW 12
  | 3 => down (JW * 7) 360
  | _ => down JW 360

/-- `UPEVP` with `MVSPKVPV` and `MVSPHB`: the Vorsorgepauschale `VSP` in whole euros, from `ZRE4VP` (cents). -/
def vorsorge (i : In) (ZRE4VPc : Int) : Int :=
  -- MPARA
  let BBGRVALV : Int := 101400
  let AVSATZAN : Int := 13000                                   -- 0,013 in millionths
  let RVSATZAN : Int := 93000                                   -- 0,093
  let BBGKVPV : Int := 69750
  let KVSATZAN : Int := i.KVZbp * 50 + 70000                    -- KVZ / 2 / 100 + 0,07
  let pv0 : Int := if i.PVS = 1 then 23000 else 18000           -- 0,023 / 0,018
  let PVSATZAN : Int := if i.PVZ = 1 then pv0 + 6000 else pv0 - i.PVA * 2500
  let zrv := if ZRE4VPc > BBGRVALV * 100 then BBGRVALV * 100 else ZRE4VPc
  -- UPEVP
  let VSPR : Int := if i.KRV = 1 then 0 else down (zrv * RVSATZAN) 1000000
  -- MVSPKVPV
  let zkv := if ZRE4VPc > BBGKVPV * 100 then BBGKVPV * 100 else ZRE4VPc
  let VSPKVPV : Int :=
    if i.PKV > 0 then
      if i.STKL = 6 then 0
      else
        -- PKPV × 12 / 100 − PKPVAGZ × 12 / 100 euros (2 Dezimalstellen, exact) = cents × 12; not below 0
        let v := i.PKPV * 12 - i.PKPVAGZ * 12
        if v < 0 then 0 else v
    else down (zkv * (KVSATZAN + PVSATZAN)) 1000000
  let VSP := up (VSPKVPV + VSPR) 100                            -- (VSPKVPV + VSPR).setScale(0, ROUND_UP)
  -- UPEVP: MVSPHB unless ALV = 1 or STKL = 6
  if i.ALV = 1 then VSP
  else if i.STKL = 6 then VSP
  else
    let VSPALV := down (AVSATZAN * zrv) 1000000
    let VSPHB := let h := VSPALV + VSPKVPV; if h > 190000 then 190000 else h
    let VSPN := up (VSPR + VSPHB) 100
    if VSPN > VSP then VSPN else VSP

/-- `MZTABFB` (without Versorgungsbezüge): `(ANP, ZTABFB in cents, KZTAB, KFB in euros)`. -/
def ztabfb (i : In) (ZRE4c : Int) : Int × Int × Int × Int :=
  let ANP : Int :=
    if i.STKL < 6 ∧ ZRE4c > 0 then (if ZRE4c < 123000 then up ZRE4c 100 else 1230) else 0
  let (EFA, SAP, KZTAB, KFB) : Int × Int × Int × Int :=
    match i.STKL with
    | 1 => (0, 36, 1, down (i.ZKF10 * 9756) 10)
    | 2 => (4260, 36, 1, down (i.ZKF10 * 9756) 10)
    | 3 => (0, 36, 2, down (i.ZKF10 * 9756) 10)
    | 4 => (0, 36, 1, down (i.ZKF10 * 4878) 10)
    | 5 => (0, 36, 1, 0)
    | _ => (0, 0, 1, 0)
  (ANP, (EFA + ANP + SAP) * 100, KZTAB, KFB)

/-- `UPMLST`: from `ZVE` (cents) to the annual tax `ST` (euros). -/
def mlst (i : In) (ZVEc KZTAB : Int) : Int :=
  let X : Int := if ZVEc < 100 then 0 else down ZVEc (100 * KZTAB)
  if i.STKL < 5 then uptab26 X * KZTAB else mst56 X

/-- The whole PAP 2026 for a current wage. -/
def run (i : In) : Out :=
  -- MRE4JL
  let ZRE4Jc : Int := match i.LZZ with
    | 1 => i.RE4 | 2 => i.RE4 * 12 | 3 => down (i.RE4 * 360) 7 | _ => i.RE4 * 360
  let conv (a : Int) : Int := match i.LZZ with
    | 1 => a | 2 => a * 12 | 3 => down (a * 360) 7 | _ => a * 360
  let JLFREIBc := conv i.LZZFREIB
  let JLHINZUc := conv i.LZZHINZU
  let f := if i.f1000 ≤ 0 then 1000 else i.f1000
  -- MRE4ALTE (ZVBEZJ = 0)
  let ALTE : Int :=
    if i.ALTER1 = 0 then 0
    else
      let K : Int := if i.AJAHR < 2006 then 1 else if i.AJAHR < 2058 then i.AJAHR - 2004 else 54
      let a := up (ZRE4Jc * tab4 K) 100000
      if a > tab5 K then tab5 K else a
  -- MRE4ABZ
  let ZRE4c := let z := ZRE4Jc - ALTE * 100 - JLFREIBc + JLHINZUc; if z < 0 then 0 else z
  -- MBERECH
  let (ANP, ZTABFBc, KZTAB, KFB) := ztabfb i ZRE4c
  let VFRB := ANP * 100
  let VSP := vorsorge i ZRE4Jc
  let ZVEc := ZRE4c - ZTABFBc - VSP * 100
  let ST := mlst i ZVEc KZTAB
  let WVFRB := let w := ZVEc - 12348 * 100; if w < 0 then 0 else w
  let LSTJAHR := down (ST * f) 1000
  let LSTLZZ := anteil i.LZZ (LSTJAHR * 100)
  let JBMG : Int :=
    if i.ZKF10 > 0 then
      let ZVE2 := ZRE4c - (ZTABFBc + KFB * 100) - VSP * 100
      down (mlst i ZVE2 KZTAB * f) 1000
    else LSTJAHR
  -- MSOLZ
  let SOLZFREI := 20350 * KZTAB
  let SOLZLZZ :=
    if JBMG > SOLZFREI then
      let SOLZJ := down (JBMG * 55) 10
      let SOLZMIN := down ((JBMG - SOLZFREI) * 119) 10
      anteil i.LZZ (if SOLZMIN < SOLZJ then SOLZMIN else SOLZJ)
    else 0
  let BK := if i.R > 0 then anteil i.LZZ (JBMG * 100) else 0
  { LSTLZZ, SOLZLZZ, BK, VKVLZZ := 0, VFRB, WVFRB, ZVEc, LSTJAHR, JBMG, VSP }

end DeTax26.Pap

-- B10 official-example tests: begin (PAP 2026 against the BMF's published Prüftabellen and the answers of the
-- BMF's Prüftabellen; expected values copied from the official documents, not the model's output)
section B10PapChecks
open DeTax26.Pap

/-- Euro amounts of a Prüftabelle row, in cents (`LSTLZZ` is in cents). -/
private def b10eur (l : List Int) : List Int := l.map (· * 100)

/-- `LSTLZZ` in Steuerklassen I–VI for a Jahresbruttolohn of `b` euros (LZZ = 1, no children) with the Merker of the
allgemeine Prüftabelle (footnotes 1-2): ALV, KRV, PKV = 0, KVZ = 2,90; PVZ = 0 in Steuerklasse II, 1 in the others. -/
private def b10Allg (b : Int) : List Int :=
  ([1, 2, 3, 4, 5, 6] : List Nat).map fun k =>
    (run { RE4 := b * 100, STKL := k, KVZbp := 290, PVZ := if k = 2 then 0 else 1 }).LSTLZZ

/-- The same with the Merker of the besondere Prüftabelle (footnotes 3-4): ALV, KRV, PKV = 1; PKPV = 50 000 (cents a
month) in Steuerklasse III, 0 in VI, 30 000 in the others. -/
private def b10Bes (b : Int) : List Int :=
  ([1, 2, 3, 4, 5, 6] : List Nat).map fun k =>
    (run { RE4 := b * 100, STKL := k, KRV := 1, ALV := 1, PKV := 1,
           PKPV := if k = 3 then 50000 else if k = 6 then 0 else 30000 }).LSTLZZ

-- provenance: official-example (BMF Pruefungstabelle 2026, allgemeine Prüftabelle S. 39; "Allgemeine maschinelle Jahreslohnsteuer 2026 (Prüftabelle)", Anlage 1 zum BMF-Schreiben vom 12.11.2025 IV C 5 - S 2361/00025/016/028, Seite 39 von 40, law/bmf_pap2026_anlage1_b10_20261212.txt): 43 Jahresbruttolöhne 5 000-110 000 euros x Steuerklassen I-VI
#guard b10Allg 5000 == b10eur [0, 0, 0, 0, 372, 558]
#guard b10Allg 7500 == b10eur [0, 0, 0, 0, 647, 838]
#guard b10Allg 10000 == b10eur [0, 0, 0, 0, 922, 1117]
#guard b10Allg 12500 == b10eur [0, 0, 0, 0, 1197, 1397]
#guard b10Allg 15000 == b10eur [0, 0, 0, 0, 1472, 1676]
#guard b10Allg 17500 == b10eur [51, 0, 0, 51, 1778, 1956]
#guard b10Allg 20000 == b10eur [380, 0, 0, 380, 2234, 2766]
#guard b10Allg 22500 == b10eur [782, 32, 0, 782, 3073, 3604]
#guard b10Allg 25000 == b10eur [1251, 359, 0, 1251, 3911, 4443]
#guard b10Allg 27500 == b10eur [1742, 759, 0, 1742, 4749, 5281]
#guard b10Allg 30000 == b10eur [2248, 1230, 0, 2248, 5588, 6120]
#guard b10Allg 32500 == b10eur [2767, 1724, 0, 2767, 6426, 6952]
#guard b10Allg 35000 == b10eur [3300, 2233, 294, 3300, 7216, 7682]
#guard b10Allg 37500 == b10eur [3847, 2756, 628, 3847, 7954, 8436]
#guard b10Allg 40000 == b10eur [4407, 3293, 1000, 4407, 8720, 9218]
#guard b10Allg 42500 == b10eur [4982, 3843, 1406, 4982, 9512, 10030]
#guard b10Allg 45000 == b10eur [5570, 4408, 1850, 5570, 10334, 10865]
#guard b10Allg 47500 == b10eur [6172, 4987, 2324, 6172, 11171, 11703]
#guard b10Allg 50000 == b10eur [6788, 5580, 2810, 6788, 12010, 12542]
#guard b10Allg 52500 == b10eur [7417, 6186, 3302, 7417, 12848, 13380]
#guard b10Allg 55000 == b10eur [8060, 6807, 3802, 8060, 13687, 14218]
#guard b10Allg 57500 == b10eur [8718, 7442, 4308, 8718, 14525, 15057]
#guard b10Allg 60000 == b10eur [9389, 8091, 4822, 9389, 15364, 15895]
#guard b10Allg 62500 == b10eur [10073, 8754, 5342, 10073, 16202, 16734]
#guard b10Allg 65000 == b10eur [10772, 9430, 5870, 10772, 17040, 17572]
#guard b10Allg 67500 == b10eur [11484, 10121, 6402, 11484, 17879, 18410]
#guard b10Allg 70000 == b10eur [12220, 10835, 6952, 12220, 18729, 19260]
#guard b10Allg 72500 == b10eur [13062, 11647, 7574, 13062, 19681, 20213]
#guard b10Allg 75000 == b10eur [13922, 12476, 8206, 13922, 20633, 21165]
#guard b10Allg 77500 == b10eur [14799, 13323, 8846, 14799, 21585, 22117]
#guard b10Allg 80000 == b10eur [15694, 14188, 9496, 15694, 22538, 23070]
#guard b10Allg 82500 == b10eur [16607, 15071, 10154, 16607, 23490, 24022]
#guard b10Allg 85000 == b10eur [17538, 15971, 10822, 17538, 24443, 24974]
#guard b10Allg 87500 == b10eur [18486, 16890, 11498, 18486, 25395, 25927]
#guard b10Allg 90000 == b10eur [19438, 17826, 12182, 19438, 26347, 26879]
#guard b10Allg 92500 == b10eur [20390, 18777, 12876, 20390, 27300, 27831]
#guard b10Allg 95000 == b10eur [21343, 19729, 13580, 21343, 28252, 28784]
#guard b10Allg 97500 == b10eur [22295, 20682, 14292, 22295, 29204, 29736]
#guard b10Allg 100000 == b10eur [23248, 21634, 15012, 23248, 30157, 30689]
#guard b10Allg 102500 == b10eur [24243, 22629, 15774, 24243, 31152, 31684]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard b10Allg 105000 == b10eur [25293, 23679, 16590, 25293, 32202, 32734]
#guard b10Allg 107500 == b10eur [26343, 24729, 17416, 26343, 33252, 33784]
#guard b10Allg 110000 == b10eur [27393, 25779, 18252, 27393, 34302, 34834]
-- provenance: official-example (BMF Pruefungstabelle 2026, besondere Prüftabelle S. 40; "Besondere maschinelle Jahreslohnsteuer 2026 (Prüftabelle)", Anlage 1 zum BMF-Schreiben vom 12.11.2025, Seite 40 von 40, law/bmf_pap2026_anlage1_b10_20261212.txt): 43 Jahresbruttolöhne x Steuerklassen I-VI, privately insured, no RV/ALV
#guard b10Bes 5000 == b10eur [0, 0, 0, 0, 18, 700]
#guard b10Bes 7500 == b10eur [0, 0, 0, 0, 368, 1050]
#guard b10Bes 10000 == b10eur [0, 0, 0, 0, 718, 1400]
#guard b10Bes 12500 == b10eur [0, 0, 0, 0, 1068, 1750]
#guard b10Bes 15000 == b10eur [0, 0, 0, 0, 1418, 2359]
#guard b10Bes 17500 == b10eur [40, 0, 0, 40, 1768, 3409]
#guard b10Bes 20000 == b10eur [461, 0, 0, 461, 2415, 4459]
#guard b10Bes 22500 == b10eur [995, 153, 0, 995, 3465, 5509]
#guard b10Bes 25000 == b10eur [1604, 607, 0, 1604, 4515, 6559]
#guard b10Bes 27500 == b10eur [2234, 1173, 0, 2234, 5565, 7514]
#guard b10Bes 30000 == b10eur [2886, 1788, 0, 2886, 6615, 8460]
#guard b10Bes 32500 == b10eur [3559, 2424, 76, 3559, 7564, 9446]
#guard b10Bes 35000 == b10eur [4254, 3083, 466, 4254, 8510, 10473]
#guard b10Bes 37500 == b10eur [4971, 3763, 914, 4971, 9498, 11523]
#guard b10Bes 40000 == b10eur [5710, 4464, 1420, 5710, 10529, 12573]
#guard b10Bes 42500 == b10eur [6470, 5188, 1982, 6470, 11579, 13623]
#guard b10Bes 45000 == b10eur [7252, 5932, 2584, 7252, 12629, 14673]
#guard b10Bes 47500 == b10eur [8055, 6699, 3198, 8055, 13679, 15723]
#guard b10Bes 50000 == b10eur [8880, 7487, 3824, 8880, 14729, 16773]
#guard b10Bes 52500 == b10eur [9727, 8297, 4458, 9727, 15779, 17823]
#guard b10Bes 55000 == b10eur [10595, 9128, 5106, 10595, 16829, 18873]
#guard b10Bes 57500 == b10eur [11485, 9981, 5762, 11485, 17879, 19923]
#guard b10Bes 60000 == b10eur [12396, 10856, 6430, 12396, 18929, 20973]
#guard b10Bes 62500 == b10eur [13330, 11752, 7110, 13330, 19979, 22023]
#guard b10Bes 65000 == b10eur [14284, 12670, 7798, 14284, 21029, 23073]
#guard b10Bes 67500 == b10eur [15261, 13610, 8500, 15261, 22079, 24123]
#guard b10Bes 70000 == b10eur [16259, 14571, 9210, 16259, 23129, 25173]
#guard b10Bes 72500 == b10eur [17279, 15554, 9932, 17279, 24179, 26223]
#guard b10Bes 75000 == b10eur [18320, 16559, 10666, 18320, 25229, 27273]
#guard b10Bes 77500 == b10eur [19370, 17585, 11410, 19370, 26279, 28323]
#guard b10Bes 80000 == b10eur [20420, 18631, 12164, 20420, 27329, 29373]
#guard b10Bes 82500 == b10eur [21470, 19681, 12930, 21470, 28379, 30423]
#guard b10Bes 85000 == b10eur [22520, 20731, 13706, 22520, 29429, 31473]
#guard b10Bes 87500 == b10eur [23570, 21781, 14492, 23570, 30479, 32523]
#guard b10Bes 90000 == b10eur [24620, 22831, 15290, 24620, 31529, 33573]
#guard b10Bes 92500 == b10eur [25670, 23881, 16098, 25670, 32579, 34623]
#guard b10Bes 95000 == b10eur [26720, 24931, 16918, 26720, 33629, 35673]
#guard b10Bes 97500 == b10eur [27770, 25981, 17748, 27770, 34679, 36723]
#guard b10Bes 100000 == b10eur [28820, 27031, 18590, 28820, 35729, 37773]
#guard b10Bes 102500 == b10eur [29870, 28081, 19442, 29870, 36779, 38823]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard b10Bes 105000 == b10eur [30920, 29131, 20304, 30920, 37829, 39873]
#guard b10Bes 107500 == b10eur [31970, 30181, 21178, 31970, 38879, 40923]
#guard b10Bes 110000 == b10eur [33020, 31231, 22062, 33020, 39929, 41973]
end B10PapChecks

-- B12 official-example tests: begin (PAP 2026 against answers of the BMF's external Lohnsteuer interface, saved
-- in law/bmf_lst2026_interface_answers_b12_20261212.tsv; expected values copied from the BMF answers, not the model)
section B12PapChecks
open DeTax26.Pap

/-- The outputs `(LSTLZZ, SOLZLZZ, BK, VFRB, WVFRB)` in cents, as in the BMF interface answer. -/
private def b12o (i : In) : Int × Int × Int × Int × Int :=
  let o := run i; (o.LSTLZZ, o.SOLZLZZ, o.BK, o.VFRB, o.WVFRB)

-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c1: LZZ=2&RE4=523417&STKL=1&ZKF=0&KVZ=2.90&R=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 523417, STKL := 1, KVZbp := 290, R := 1 } == (85750, 0, 85750, 123000, 3691604)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c2: LZZ=2&RE4=734589&STKL=3&ZKF=2&KVZ=2.90&R=1&PVA=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 734589, STKL := 3, ZKF10 := 20, KVZbp := 290, R := 1, PVA := 1 } == (98783, 0, 52383, 123000, 5936268)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c3: LZZ=2&RE4=1234567&STKL=1&ZKF=1.5&KVZ=2.50&R=0; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 1234567, STKL := 1, ZKF10 := 15, KVZbp := 250, R := 0 } == (363741, 17010, 0, 123000, 11809304)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c4: LZZ=2&RE4=987654&STKL=4&ZKF=1&KVZ=3.10&R=1&PKV=1&PKPV=61234&PKPVAGZ=30617; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 987654, STKL := 4, ZKF10 := 10, KVZbp := 310, R := 1, PKV := 1, PKPV := 61234, PKPVAGZ := 30617 } == (271716, 10121, 254641, 123000, 9179948)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c5: LZZ=2&RE4=845321&STKL=2&ZKF=0.5&KVZ=1.70&R=1&PVS=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 845321, STKL := 2, ZKF10 := 5, KVZbp := 170, R := 1, PVS := 1 } == (185108, 0, 168033, 123000, 6705452)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c6: LZZ=2&RE4=1876543&STKL=5&ZKF=0&KVZ=2.90&R=1&PVZ=1&KRV=1&ALV=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 1876543, STKL := 5, KVZbp := 290, R := 1, PVZ := 1, KRV := 1, ALV := 1 } == (722008, 39710, 722008, 123000, 20400316)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c7: LZZ=3&RE4=187654&STKL=6&ZKF=0&KVZ=2.40&R=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 3, RE4 := 187654, STKL := 6, KVZbp := 240, R := 1 } == (57569, 2141, 57569, 0, 6820877)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c8: LZZ=2&RE4=1543219&STKL=3&ZKF=3&KVZ=2.90&R=1&PKV=1&PKPV=98765&PKPVAGZ=0&PVA=2; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 1543219, STKL := 3, ZKF10 := 30, KVZbp := 290, R := 1, PKV := 1, PKPV := 98765, PVA := 2 } == (383633, 0, 281483, 123000, 15029028)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c9: LZZ=4&RE4=23456&STKL=1&ZKF=0&KVZ=2.90&R=1&ALTER1=1&AJAHR=2025&LZZFREIB=1234&LZZHINZU=567; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 4, RE4 := 23456, STKL := 1, KVZbp := 290, R := 1, ALTER1 := 1, AJAHR := 2025, LZZFREIB := 1234, LZZHINZU := 567 } == (4517, 0, 4517, 123000, 5279640)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c10: LZZ=1&RE4=7654321&STKL=4&ZKF=1&KVZ=2.90&R=1&af=1&f=0.873&ALTER1=1&AJAHR=2010; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 1, RE4 := 7654321, STKL := 4, ZKF10 := 10, KVZbp := 290, R := 1, f1000 := 873, ALTER1 := 1, AJAHR := 2010 } == (1225300, 0, 1065400, 123000, 4714121)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c11: LZZ=2&RE4=2398765&STKL=3&ZKF=2.5&KVZ=2.65&R=1&PVS=1&PVZ=0&PVA=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 2398765, STKL := 3, ZKF10 := 25, KVZbp := 265, R := 1, PVS := 1, PVZ := 0, PVA := 1 } == (759116, 37056, 673750, 123000, 25757080)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c12: LZZ=1&RE4=13579135&STKL=1&ZKF=2&KVZ=3.30&R=1&KRV=1&PVZ=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 1, RE4 := 13579135, STKL := 1, ZKF10 := 20, KVZbp := 330, R := 1, KRV := 1, PVZ := 1 } == (4212700, 161625, 3393200, 123000, 11446935)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c13: LZZ=3&RE4=456789&STKL=6&ZKF=0&KVZ=2.90&R=1&PKV=1&PKPV=45678&PKPVAGZ=12345; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 3, RE4 := 456789, STKL := 6, KVZbp := 290, R := 1, PKV := 1, PKPV := 45678, PKPVAGZ := 12345 } == (176118, 9686, 176118, 0, 21314105)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c14: LZZ=2&RE4=1112233&STKL=2&ZKF=1&KVZ=2.90&R=1&PKV=1&PKPV=54321&PKPVAGZ=27160&ALV=1; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 1112233, STKL := 2, ZKF10 := 10, KVZbp := 290, R := 1, PKV := 1, PKPV := 54321, PKPVAGZ := 27160, ALV := 1 } == (310575, 12715, 276433, 123000, 10290396)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c15: LZZ=2&RE4=1678912&STKL=5&ZKF=0&KVZ=2.90&R=1&PKV=1&PKPV=67891&PKPVAGZ=33945; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 1678912, STKL := 5, KVZbp := 290, R := 1, PKV := 1, PKPV := 67891, PKPVAGZ := 33945 } == (618225, 34002, 618225, 123000, 17435144)
-- provenance: official-example (BMF Lohnsteuer-Schnittstelle 2026, answer 'nach dem PAP 2026', case c16: LZZ=2&RE4=987123&STKL=1&ZKF=4&KVZ=2.90&R=1&PVA=4&LZZFREIB=23456; law/bmf_lst2026_interface_answers_b12_20261212.tsv)
#guard b12o { LZZ := 2, RE4 := 987123, STKL := 1, ZKF10 := 40, KVZbp := 290, R := 1, PVA := 4, LZZFREIB := 23456 } == (251916, 0, 116900, 123000, 8614304)
end B12PapChecks

import NlGlobal.Y2026.Pit.Tax

-- Copied from the vendored 1.x `NLTax/Withholding.lean` by y2026/tools/pit_copy.py (namespace NLTax26), then given the
-- table constants of each year (`LbP`: `lb2025`, `lb2026`). Never edit the vendored original.
/-!
# NLTax26.Withholding: the loonbelastingtabellen 2025 and 2026 as the Belastingdienst computes them

Source, 2026: Belastingdienst, "Rekenvoorschriften voor de geautomatiseerde loonadministratie 2026, Uitgave januari
2026, versie 2" (LH 099 - 1Z62FD, https://download.belastingdienst.nl/belastingdienst/docs/rekenvoorschriften_voor_geautomatiseerde_loonadministratie_lh991z62fd.pdf,
sha256 283c1857d923e8cc9ed7d0a33ae6f6c0c8f35db6c886d67ee2289324cfe58a03), §2.2.1 to §2.2.5, and the table itself,
"Witte Maandloon-tabel, Nederland, Standaard (uitgave januari 2026)" (https://download.belastingdienst.nl/belastingdienst/dl/rekenhulpen/loonheffing/2026/v01/excel/wit_mnd_nl_std_20260101.xlsx,
sha256 a299ad1b80c4316e851bb044943e22caa83367ef02c2128bf4dab4dee0b3c5e4).

Source, 2025: Belastingdienst, "Rekenvoorschriften voor de geautomatiseerde loonadministratie 2025, Uitgave januari 2025"
(LH 099 - 1Z52FD, `../refs/rekenvoorschriften_2025.txt`, https://download.belastingdienst.nl/belastingdienst/docs/rekenvoorschriften_voor_geautomatiseerde_loonadministratie_lh991z52fd.pdf)
and its "Bijlage parameterwaarden" (LH 991 B51FD). "De bedragen in de tabellen zijn bindend. Als u de
rekenvoorschriften toepast, moet de uitkomst dus hetzelfde zijn als wanneer u de tabellen raadpleegt" (§1), so this is
the witte tabel with loonheffingskorting, standard situation, resident, below the AOW age, at the annual level
(§2.2: x = X/F; the tables are generated from the annual "brontabel").

The withholding is an advance on the Wet IB 2001 + Wfsv assessment (art. 9.2 Wet IB). `NLTax/Theorems.lean` bounds the
difference between the two for an employee with only this wage in 2025, `lb26_vs_statute` below in 2026.
-/

namespace NLTax26

/-- The constants of one year's Rekenvoorschriften (whole euros; rates in bp, the AHK factor in pcm), column "Jonger dan
de AOW-leeftijd". The arbeidskorting factors and limits (tabel 6) are those of art. 8.11 for the year: `yp`. -/
structure LbP where
  /-- tabel 1a: the highest table wage -/
  lmax : Int
  /-- tabel 2: a2, a3; b1, b2, b3; c2, c3 -/
  a2 : Int
  a3 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  c2 : Int
  c3 : Int
  /-- tabel 3: ahkm1, ahkg1, ahka1 (ahkg2 = a3) -/
  ahkm : Int
  ahkg : Int
  ahka : Int
  /-- tabel 6: arkg4 -/
  arkg4 : Int
  yp : YP

/-- 2025. Tabel 1a: "Lmax ... € 129.330". Tabel 2: 0 | 35,82 | 0; 38.441 | 37,48 | 13.769; 76.817 | 49,50 | 28.152.
Tabel 3: 3.068; 28.406; 0,06337. Tabel 6: arkg4 129.078; arko1 0,08053, arkm1 980, arko2 0,30030 from 12.169, arkm2
5.220, arko3 0,02258 from 26.288, arkm3 5.599, arka1 0,06510 from 43.071. -/
def lb2025 : LbP :=
  { lmax := 129330, a2 := 38441, a3 := 76817, b1 := 3582, b2 := 3748, b3 := 4950, c2 := 13769, c3 := 28152,
    ahkm := 3068, ahkg := 28406, ahka := 6337, arkg4 := 129078, yp := y2025 }

/-- 2026. Tabel 1a: "Lmax ... 133.110". Tabel 2: 0 | 35,75 | 0; 38.883 | 37,56 | 13.900; 78.426 | 49,50 | 28.752.
Tabel 3: 3.115; 29.736; 0,06398. Tabel 6: arkg4 132.920; arko1 0,08324, arkm1 996, arko2 0,31009 from 11.965, arkm2
5.300, arko3 0,01950 from 25.845, arkm3 5.685, arka1 0,06510 from 45.592. -/
def lb2026 : LbP :=
  { lmax := 133110, a2 := 38883, a3 := 78426, b1 := 3575, b2 := 3756, b3 := 4950, c2 := 13900, c3 := 28752,
    ahkm := 3115, ahkg := 29736, ahka := 6398, arkg4 := 132920, yp := y2026 }

/-- The table of a tax year. The table of 2025 also answers the earlier years, as before. -/
def lbFor (year : Int) : LbP := if year == 2026 then lb2026 else lb2025

/-- Tabel 1a, both years: "Lv ... stapgrootte van het loon in de brontabel ... 54". -/
def lbLv : Int := 54

/-- §2.2.1: "Rond het resultaat ... naar beneden af op veelvouden van Lv" (euros). -/
def lbTabelloon (L : Int) (t : LbP := lb2025) : Int := if L ≤ 0 then 0 else if L ≤ t.lmax then (L / lbLv) * lbLv else L

/-- §2.2.2, tabel 2 (below AOW age). §2.2.4: "X1 = (L - a) * b / 100 + c ... naar beneden afrondt op hele euro's ...
minimale waarde ... € 0". Euros. -/
def lbX1 (L : Int) (t : LbP := lb2025) : Int :=
  if L ≤ 0 then 0
  else if L ≤ t.a2 then t.b1 * L / 10000
  else if L ≤ t.a3 then t.b2 * (L - t.a2) / 10000 + t.c2
  else t.b3 * (L - t.a3) / 10000 + t.c3

/-- §2.2.3.1, tabel 3: ahkm1 up to ahkg1, then "ahkm1 - (L - ahkg1) * ahka1 ... naar boven afrondt op hele euro's",
and 0 above ahkg2 = a3. Euros. -/
def lbAHK (L : Int) (t : LbP := lb2025) : Int :=
  if L ≤ t.ahkg then t.ahkm
  else if L ≤ t.a3 then max 0 (-((-(t.ahkm * 100000 - t.ahka * (L - t.ahkg))) / 100000))
  else 0

/-- §2.2.3.4, tabel 6: ARK as art. 8.11 of the year, "naar boven afrondt op hele euro's", 0 above arkg4. Euros. -/
def lbARK (L : Int) (t : LbP := lb2025) : Int :=
  if L ≤ t.arkg4 then -((-akNum (100 * L) t.yp) / 10000000) else 0

/-- §2.2.4: "X = X1 - (AHK + OUK + ARK + AOK)", 0 if the kortingen exceed X1. Euros (annual). -/
def lbX (L : Int) (t : LbP := lb2025) : Int := max 0 (lbX1 L t - (lbAHK L t + lbARK L t))

/-- The annual withholding for an annual wage `w` (euros) paid in equal months (table wage rounded to Lv; x = X/12
rounded to cents, twelve times). Cents. Only for `w ≤ Lmax`; above, `none`. -/
def lbAnnualMonthly (w : Int) (t : LbP := lb2025) : Option Int :=
  let L := lbTabelloon w t
  if L > t.lmax then none
  else
    let x := (2 * (100 * lbX L t) + 12) / 24   -- X/F with F = 12, rekenkundig op 2 decimalen (cents)
    some (12 * x)

/-! ## 2026: the published table, and the statute -/

-- provenance: official (Witte Maandloon-tabel, uitgave januari 2026, column "Jonger dan de AOW-leeftijd, met
-- loonheffingskorting", 12 x the monthly amount, cents): the rows on each side of every limit of tabel 1a, 2, 3 and 6
#guard [11016, 11070, 11934, 11988, 25812, 25866, 29700, 29754, 38880, 38934, 45576, 45630, 49950, 78408, 78462, 129330,
    129384, 132894, 132948, 133110].map (lbAnnualMonthly · lb2026) ==
  [0, 0, 15696, 16596, 82200, 83100, 212604, 214596, 581400, 583596, 862596, 865200, 1083204, 2519496, 2522304, 5371500,
    5374500, 5571096, 5574000, 5582004].map some
-- provenance: official (the same column, all 2,465 rows from 54 to 133,110: the sum of 12 x the monthly amount, cents)
#guard ((List.range 2465).map fun (n : Nat) => (lbAnnualMonthly (54 * ((n : Int) + 1)) lb2026).getD (-1)).foldl (· + ·) 0 == 5315160636
-- provenance: official (Rekenvoorschriften 2026 §2.2.1: rounded down to a multiple of 54; tabel 1a: Lmax 133.110)
#guard [49949, 50000, 50003, 50004].map (lbTabelloon · lb2026) == [49896, 49950, 49950, 50004]
#guard (lbAnnualMonthly 133110 lb2026).isSome && (lbAnnualMonthly 133111 lb2026).isNone
-- provenance: official (Rekenvoorschriften 2025, tabel 1a and 2, as before)
#guard lbAnnualMonthly 50000 == some 1122696 && (lbAnnualMonthly 129331).isNone

/-- Statutory IB + premie 2026 (cents) of an employee under 67 whose only income is the wage `w` (whole euros): tax part,
premie, AHK and arbeidskorting each rounded down to the cent, set off against each other, floored at 0. -/
def statuteEmployee26 (w : Int) : Int :=
  let x := 100 * w
  max 0 (y2026.t210.ticks x / 10000 + (pAOW + pAnw + pWlz) * min (p0 x) y2026.t210.b1 / 10000
    - ahkNum x y2026 / 100000 - akNum x y2026 / 100000)
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

/-- For every annual table wage up to Lmax the 2026 table withholds at most € 3,15 less, and at most € 0,10 more, than the
statutory IB + premie of an employee with only that wage. With another year's constants this fails. -/
theorem lb26_vs_statute (L : Int) (h0 : 0 ≤ L) (h1 : L ≤ lb2026.lmax) :
    statuteEmployee26 L - 315 ≤ 100 * lbX L lb2026 ∧ 100 * lbX L lb2026 ≤ statuteEmployee26 L + 10 := by
  dsimp only [statuteEmployee26, lbX, lbX1, lbAHK, lbARK, lb2026, Table3.ticks, pAOW, pAnw, pWlz, ahkNum, akNum, y2026,
    eur, p0] at *
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

end NLTax26

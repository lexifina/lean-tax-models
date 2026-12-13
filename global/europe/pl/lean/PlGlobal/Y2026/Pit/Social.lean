import PlGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `PlTax/Social.lean` by y2026/tools/pit_copy.py (namespace PlTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Social insurance and health contributions

Employees (SUS art. 16 ust. 1, 1b; art. 22 ust. 1; art. 19 ust. 1): 9,76 % emerytalne + 1,5 % rentowe on wages up to the
ceiling, 2,45 % chorobowe on all wages. Health (Zdrowotna art. 79 ust. 1, art. 81 ust. 1, 5): 9 % of wages less those
social contributions. Computed on the annual wage, to the grosz (payroll computes it monthly; the difference is at most
a few grosze a year for a constant monthly wage). The art. 83 ust. 1 cap of the health contribution at the advance
computed under the 2021 law binds only below about 1 250 zł a month and is not modelled (reported as unsupported).

Self-employed (SUS art. 18 ust. 8, art. 18a; art. 22): contributions on a declared monthly base (standard 60 % of
8673 zł; preferential 30 % of 4666 zł), with voluntary chorobowe taken (the ZUS default table), plus the Fundusz Pracy
2,45 % on the standard base. Health by tax regime (Zdrowotna art. 79, 79a, 81 ust. 2, 2e) on the annual figures; the
health year runs February–January, here taken as the calendar year.
-/

namespace PlTax26

structure EmpSocial where
  emerytalne : Int
  rentowe : Int
  chorobowe : Int
  total : Int
  subkonto : Int
  health : Int
  deriving Repr

/-- Employee contributions on an annual wage in złoty. -/
def empSocial (wZl : Int) (cap : Int := ceiling) : EmpSocial :=
  let g := wZl * 100
  let c := capped g cap
  let e := pctGr c eeEmerytalne
  let r := pctGr c eeRentowe
  let ch := pctGr g eeChorobowe
  let t := e + r + ch
  { emerytalne := e, rentowe := r, chorobowe := ch, total := t, subkonto := pctGr c subkontoEe,
    health := pctGr (pos (g - t)) healthRate }

inductive ZusKind | standard | preferential | none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Self-employed social contributions for the year: (social insurance, Fundusz Pracy), in grosze. Each month's
contribution is rounded to the grosz, as ZUS publishes them (standard: 1015,78 + 416,30 + 86,90 + 127,49 = 1646,47 zł,
FP 127,49 zł). -/
-- SUS art. 11 ust. 2 (Dz.U. 2025 poz. 350; Dz.U. 2026 poz. 199): sickness insurance requires an application.
def seZus (k : ZusKind) (y : Int := 2025) (sicknessElection : Bool := false) : Int × Int :=
  match k with
  | .standard =>
    let b := seBaseStandardY y
    (12 * (pctGr b seEmerytalne + pctGr b seRentowe + pctGr b seWypadkowe + (if sicknessElection then pctGr b seChorobowe else 0)),
     12 * pctGr b funduszPracy)
  | .preferential =>
    let one (b : Int) : Int := pctGr b seEmerytalne + pctGr b seRentowe + pctGr b seWypadkowe + (if sicknessElection then pctGr b seChorobowe else 0)
    let b := seBasePreferentialM y 1  -- Y2026: the year's preferential base (2025: seBasePreferential)
    (if y ≥ 2025 then 12 * one b else ((List.range 12).map (fun i => one (seBasePreferentialM y (i + 1)))).foldl (· + ·) 0, 0)
  | .none => (0, 0)

inductive Regime | skala | liniowy | ryczalt
  deriving Repr, BEq, DecidableEq, Inhabited

def Regime.name : Regime → String
  | .skala => "skala (art. 27)"
  | .liniowy => "liniowy 19% (art. 30c)"
  | .ryczalt => "ryczałt od przychodów ewidencjonowanych"

/-- Health Act art. 81 ust. 2d and transition Dz.U. 2024 poz. 1915 art. 4 ust. 2 lit. a:
"rok składkowy obejmujący okres od dnia 1 lutego 2025 r. do dnia 31 stycznia 2026 r.".
For calendar 2026 January retains the 2025 contribution-year minimum; February–December
use the 2026 minimum (2025/2026 wage decrees § 1). The same calendar rule applies to 2025. -/
def healthMinAnnualY (y : Int) : Int :=
  if y = 2026 then healthMinMonthlyY 2025 + 11 * healthMinMonthlyY 2026
  else if y = 2025 then healthMinMonthlyY 2024 + 11 * healthMinMonthlyY 2025
  else 12 * healthMinMonthlyY y

/-- Health contribution of the self-employed for the year (grosze). `income` is business income after costs (incl.
Fundusz Pracy) and after the social contributions paid (Zdrowotna art. 81 ust. 2, 2b); `revenue` the ryczałt revenue
after those contributions (art. 81 ust. 2g). -/
def seHealth (r : Regime) (income revenue : Int) (y : Int := 2025) : Int :=
  match r with
  | .skala => max (pctGr (pos income) healthRate) (healthMinAnnualY y)
  | .liniowy => max (pctGr (pos income) healthLiniowyRate) (healthMinAnnualY y)
  | .ryczalt =>
    if revenue ≤ ryczBand1 then 12 * ryczHealthY y 1
    else if revenue ≤ ryczBand2 then 12 * ryczHealthY y 2
    else 12 * ryczHealthY y 3

end PlTax26

-- B8 statute tests: begin
/- B8 (wrong-number detection): self-employed contributions 2026, by hand (grosze; each month rounded to the grosz).
SUS art. 18 ust. 8: standard base 60 % of the forecast average wage 9420 zł (M.P. 2025 poz. 1206) = 5652,00 zł; art. 22:
emerytalne 19,52 % = 1103,27, rentowe 8 % = 452,16, wypadkowe 1,67 % = 94,39 -> 1649,82 x 12 = 19797,84 zł; with the
chorobowe 2,45 % election 138,47 more -> 21459,48 zł; Fundusz Pracy 2,45 % = 138,47 x 12 = 1661,64 zł. SUS art. 18a:
preferential base 30 % of the 2026 minimum wage 4806 zł (Dz.U. 2025 poz. 1242 § 1) = 1441,80: 281,44 + 115,34 + 24,08 =
420,86 x 12 = 5050,32 zł. Health Act art. 81 ust. 2b (law/du2025_1461_swiadczenia_tj.txt): from February 2026 the base
is at least the minimum wage, 9 % of 4806 = 432,54 a month; January keeps the 2025 contribution-year minimum 314,96:
314,96 + 11 x 432,54 = 5072,90 zł; skala 9 % of 100 000 zł = 9000 (10 000 zł: the minimum 5072,90); liniowy 4,9 % of
1 000 000 zł = 49 000. Ryczałt (art. 81 ust. 2h, 9 % of 60 / 100 / 180 % of the Q4 2025 wage 9228,64 zł, M.P. 2026
poz. 117): 60 % = 5537,18, 9 % = 498,35; 9 % of 9228,64 = 830,58; 180 % = 16611,55, 9 % = 1495,04 a month: revenue
60 000 zł -> 5980,20; one grosz more -> 9966,96; 300 000 zł -> 9966,96; one grosz more -> 17940,48. -/
-- provenance: statute (SUS arts. 18 ust. 8, 18a, 22 ust. 1; Health Act art. 81 ust. 2b, 2h; M.P. 2025 poz. 1206, Dz.U. 2025 poz. 1242, M.P. 2026 poz. 117: law/pl_mp2025_1206_b8_20261212.txt, law/pl_du2025_1242_b8_20261212.txt, law/pl_mp2026_117_b8_20261212.txt, via anchor anchor_PlTax_seEmerytalne / anchor_PlTax_healthRate / anchor_PlTax_ryczHealth1)
#guard PlTax26.seZus .standard 2026 false == (1979784, 166164)
#guard (PlTax26.seZus .standard 2026 true).1 == 2145948
#guard PlTax26.seZus .preferential 2026 false == (505032, 0)
#guard PlTax26.healthMinAnnualY 2026 == 507290
#guard PlTax26.seHealth .skala 10000000 0 2026 == 900000
#guard PlTax26.seHealth .skala 1000000 0 2026 == 507290
#guard PlTax26.seHealth .liniowy 100000000 0 2026 == 4900000
#guard PlTax26.seHealth .liniowy 1000000 0 2026 == 507290
#guard PlTax26.seHealth .ryczalt 0 6000000 2026 == 598020
#guard PlTax26.seHealth .ryczalt 0 6000001 2026 == 996696
#guard PlTax26.seHealth .ryczalt 0 30000000 2026 == 996696
#guard PlTax26.seHealth .ryczalt 0 30000001 2026 == 1794048
-- B8 statute tests: end

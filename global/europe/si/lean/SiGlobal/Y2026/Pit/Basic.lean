import TaxKernel
import SiGlobal.Y2026.Pit.Params
import SiGlobal.Y2026.Pit.Years
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `SiTax/Basic.lean` by y2026/tools/pit_copy.py (namespace SiTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Slovenia 2025: dohodnina (ZDoh-2), employee contributions, otroški dodatek

Individual assessment (spouses file separately). Per person: annual base (čl. 109) = wages less the employee's
contributions (čl. 41(1)) + pension less the pensioner's contributions (čl. 41(3)) + s.p. profit (actual expenses)
less own contributions; minus the allowances of čl. 111-115 (čl. 119(1)) = net annual base; tax by čl. 122;
pension credit 13,5 % (čl. 112(3), (7)). Capital income, rent and s.p. income on flat-rate expenses are taxed
separately and finally (čl. 131.a, 132, 135.a, 135.č). Dependants' allowances for the same child go to one
parent, the other gets "le morebitna razlika do celotne višine olajšave" (čl. 114(10)); parents choose who claims
(default: the cheapest split, `"siChildClaim": 0 | 1` forces one parent first).

Optional input fields: per adult `siNormRevenue` (s.p. revenue on flat-rate expenses, čl. 48(3), 59) and
`siNormFullTime` (default true); household `siHoldingYears` (capital gains holding period, default 0),
`siChildClaim`, `siLoneParent` (default: one adult with children), `cohabiting` (kernel field; a cohabiting couple
is a couple: FURS guide 8.4 "zunajzakonski partner"), `siChildrenInSchool` (children 18-25 count as dependants).
-/

namespace SiTax26
open TaxKernel Lean

/-- `x` times `bp` basis points, rounded half up to the cent. -/
def pct (x bp : Int) : Int := divR .halfUp (x * bp) BP

/-- Cents to whole euros (half up) for the output. -/
def toEur (c : Int) : Int := divR .halfUp c CENT

structure Person where
  age : Nat := 40
  wages : Int := 0
  se : Int := 0
  pension : Int := 0
  normRev : Int := 0
  normFull : Bool := true
  /-- A valid CSD decision and direct budget payment of VD-related OZP throughout the tax year. -/
  ozpVdDirectBudget : Bool := false
  /-- Actual full-year dependent-spouse status; absent uses the stationary profile. -/
  spouseStatus : Option Bool := none
  /-- Actual full employment months for ZDoh-2 113(6); `none` (not given) is the stationary profile, 12 months (L061/L062, reviewer D2: was the sentinel -1). -/
  youngMonths : Option Int := none
  /-- capital income shares (cents): interest, dividends, gains, rent -/
  interest : Int := 0
  dividends : Int := 0
  gains : Int := 0
  rent : Int := 0
  /-- ZDoh-2 čl. 117(1): employee-paid voluntary supplementary pension (PDPZ) premium (cents). -/
  pdpz : Int := 0
  /-- ZDoh-2 čl. 104.a, 104.c(1) (ZINR UL RS 40/25, effective 2026-03-05): paid-out INR return (cents). -/
  inrReturnPayout : Int := 0
  /-- ZDoh-2 čl. 104.b(1): INR payout exempt after 15 years from opening or last payout. -/
  inrExempt15y : Bool := false
  /-- tax year (2022-2025, `Years.yp`) -/
  year : Nat := 2025
  /-- `--eurostat`: contributions at the 1 January parameters (`ypStart2025`) -/
  startOfYear : Bool := false
  /-- `--euromod`: parameters in force on 30 June (`ypJune2025`) -/
  june30 : Bool := false
  /-- `siEmploymentShare`: percent of full-time insurance covered by employment (`none` = not given: the convention, `employmentShare`; L061/L062, reviewer D2: was the sentinel -1) -/
  empShare : Option Int := none
  /-- Actual registered activity may have zero income; absence is not activity. -/
  seActive : Bool := false
  /-- Explicit percentage of full insured time under the activity, or employment complement. `none`: not given (was the sentinel -1). -/
  seShare : Option Int := none
  /-- Prior assessed pre-contribution profit, cents; absent uses stationary current-profit illustration. -/
  sePrior : Option Int := none
  /-- gfr1c (2026-11-30): declared non-resident (`resident` or `taxResident` false). ZDoh-2 (PIS RS consolidated text,
  in force 2025-06-05) čl. 133: "Seštevek davčnih osnov od obresti, ki jih doseže rezident: 1. na denarne depozite pri
  bankah ... se zmanjša za 1.000 eurov": no reduction for a non-resident. -/
  nonResident : Bool := false
  /-- gfr1c: non-resident who is not a resident of another EU/EEA state. čl. 111 (1): "Vsakemu rezidentu se prizna
  zmanjšanje letne davčne osnove"; čl. 116: a resident of another EU/EEA state may claim the allowances of čl. 111-114
  and 117 when at least 90 % of his taxable income is earned in Slovenia (all income the line reads is Slovenian, so
  taken as met); FURS guidance on employment income: the main employer deducts the general allowance "od dohodkov
  rezidentov" only. So no general, age or young-worker allowance for this person. -/
  noAllowances : Bool := false
  deriving Repr, Inhabited

/-- ZDoh-2 čl. 59 (ZDoh-2AB): flat-rate expenses. -/
def normExpenses (full : Bool) (r : Int) : Int :=
  if full then pct (min (pos r) normFullCap) 8000
  else pct (min (pos r) normPartCap1) 8000 + pct (overlap 0 r normPartCap1 normPartCap2) 4000

/-- ZDoh-2 čl. 59 by tax year (round 8, PISRS NPB copies in `improve-central/refs/si/zdoh2/`):
* 2022 (NPB 31, ZDoh-2 incl. ZDoh-2Z, Ur. l. RS 39/22): "normirani odhodki v višini 80 % prihodkov, vendar ne več kot
  40.000 eurov, ali 80.000 eurov, če je bila v davčnem letu ... obvezno zavarovana vsaj ena oseba za polni delovni čas
  neprekinjeno najmanj pet mesecev" (`siNormFullTime` read as that condition);
* 2023-2024 (NPB 32/33, ZDoh-2AA, Ur. l. RS 158/22, čl. 21(1): "Spremenjeni ... 59. ... člen ... se uporabljajo za
  davčna leta, ki se začnejo 1. januarja 2023"): with a person insured full time "najmanj devet mesecev" 80 % up to
  50.000 and 40 % from 50.000 to 100.000 of revenue; otherwise 80 % up to 12.500 and 40 % from 12.500 to 50.000;
* 2025: `normExpenses` (ZDoh-2AB). -/
def normExpensesY (y : Nat) (full : Bool) (r : Int) : Int :=
  if y ≤ 2022 then min (pct (pos r) 8000) (if full then 8000000 else 4000000)
  else if y ≤ 2024 then
    (if full then pct (min (pos r) 5000000) 8000 + pct (overlap 0 r 5000000 10000000) 4000
     else pct (min (pos r) 1250000) 8000 + pct (overlap 0 r 1250000 5000000) 4000)
  else normExpenses full r
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem normExpensesY_2025 (full : Bool) (r : Int) : normExpensesY 2025 full r = normExpenses full r := by
  simp [normExpensesY]

def normProfit (p : Person) : Int := pos (p.normRev - normExpensesY p.year p.normFull p.normRev)

/-- ZDoh-2 čl. 135.č: rent "po stopnji 15 %" in 2022 (NPB 31) and "po stopnji 25 %" from 2023 (NPB 32/33, ZDoh-2AA
čl. 21(1) lists 135.č among the articles applied from the 2023 tax year); čl. 77(1) (10 % flat costs), čl. 132 (25 %,
20 % after 5 and 15 % after 10 years), čl. 96(1) (exempt after 15 years), čl. 112(3) (13,5 % pension credit) and
čl. 135.a (20 % on flat-rate s.p. profit) read the same in NPB 31 and NPB 33 as in 2025 (round 8 check). -/
def rentRateY (y : Nat) : Int := if y ≤ 2022 then 1500 else rentRate
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem rentRateY_2025 : rentRateY 2025 = rentRate := by decide

/-- Share of full-time insurance (basis points) that an employment gives (ZPIZ-2 čl. 13, monotonicity fix
2026-11-21). čl. 13(2): a person who meets the conditions of several insurance bases "se obvezno zavaruje po tisti
zavarovalni podlagi, ki je v tem zakonu navedena pred drugimi": employment (čl. 14) comes before self-employment
(čl. 15). čl. 13(3): insured on the priority basis "za manj kot polni delovni čas" -> insured "do polnega delovnega
oziroma zavarovalnega časa" on the other basis. čl. 20(1): an s.p. "ki ... ni zavarovana po 15. členu" is insured only
for injury at work and occupational disease (the side-occupation lump sums). The contract has no working hours.
**Declared convention**: `siEmploymentShare` (0-100 %) if given; otherwise wages / (12 x the year's minimum wage),
at most 100 % (a full-time job pays at least the minimum wage). ZPIZ-2 text: NPB 26 (ZPIZ-2 to ZPIZ-2N, in force all
of 2025; pisrs.si file 401308135, `global/monoscan/pitfix/src/si/zpiz2_npb26.txt`). -/
def employmentShare (p : Person) : Int :=
  if let some s := p.empShare.filter (0 ≤ ·) then min BP (s * 100)
  else
    let w12 := 12 * minWageMonth p.year
    if p.wages ≤ 0 then 0 else min BP (divR .down (p.wages * BP) w12)

/-- s.p. contributions (both shares) on the base clamped between 60 % and 350 % of PP. An actual-expense s.p. who is
also employed: insured as s.p. only for the part of full time the employment does not cover (čl. 13(3)), so the
contributions are that share of the full ones; fully insured through employment -> the čl. 20 lump sums. The
flat-rate path keeps its declared `siNormFullTime` input. Before this fix every s.p. paid the full contributions
whatever the employment. -/
/- Y2026: ZPIZ-2 NPB 27 čl. 145(4)-(5) (60 % PP / 3,5 PP monthly): Jan 2026 PP = 2.394,92 EUR
(60 % PP = "1436.95", 3,5 PP = "8382.22", FURS SZ_01_2026.xlsx SHA256 8b03b5eb...); Feb-Dec 2026 SURS 2025 PP = 2.536,03 EUR
(60 % PP = "1521.62", 3,5 PP = "8876.11", FURS SZ_02_2026.xlsx SHA256 50078cda... & SZ_7_2026.xlsx SHA256 b387e702...).
Side-occupation lump sums for 2026 (FURS "Plačevanje pavšalnih prispevkov v letu 2026", owners/SI/sources/fu_Pavsalni_prispevki_2026.docx.gz,
SHA256 b33f4ae4a5632e8144fdb38d3c95bc07dcabb2db19bb53b427d1505f2004889f; Sklep Ur. l. RS 13/2026, 6. člen):
PIZ "49,15 EUR mesečno" (Jan-Mar 2026) & "52,05 EUR mesečno" (from 1.4.2026); ZZ "13,63 EUR in 40,90 EUR mesečno";
DO "6,43 EUR mesečno" (Oct 2025 PP = 2.572,07 EUR). -/
def seMinBaseP (p : Person) : Int :=
  if p.year = 2026 then
    if p.june30 then 12 * 152162 else if p.startOfYear then 12 * 143695 else 143695 + 11 * 152162
  else seMinBase

def seMaxBaseP (p : Person) : Int :=
  if p.year = 2026 then
    if p.june30 then 12 * 887611 else if p.startOfYear then 12 * 838222 else 838222 + 11 * 887611
  else seMaxBase

def sideContribP (p : Person) : Int :=
  if p.year = 2026 then
    if p.june30 then 12 * (5205 + 1363 + 4090 + 643)
    else if p.startOfYear then 12 * (4915 + 1363 + 4090 + 643)
    else 3 * 4915 + 9 * 5205 + 12 * (1363 + 4090 + 643)
  else sideContribYear

/-- MQ3 (12 Dec 2026, law fix): the s.p. insurance base before the 60 % / 3,5 PP bounds: the year's profit (actual-expense
`se`, or flat-rate revenue less the normirani odhodki, `normProfit`) before contributions, reduced by
`seProfitReduction` (25 %: ZPIZ-2 145. člen (2); Pravilnik o določanju zavarovalne osnove 2. člen (2), 3. člen (2)).
Before this fix the flat-rate path (and the pre-2025 actual-expense path) used the unreduced profit (A17 / A20 flag). -/
def seProfitBase (p : Person) : Int := divR .halfUp ((pos p.se + normProfit p) * (BP - seProfitReduction)) BP

def legacySeContrib (p : Person) : Int :=
  let full := pct (clamp (seMinBaseP p) (seMaxBaseP p) (seProfitBase p)) (yp p.year).seRate
  if p.se > 0 then
    let s := employmentShare p
    if s ≥ BP then sideContribP p else divR .halfUp (full * (BP - s)) BP
  else if p.normRev > 0 ∧ p.normFull then full
  else if p.normRev > 0 then sideContribP p else 0

-- provenance: statute (ZPIZ-2 145. člen (2), Pravilnik o določanju zavarovalne osnove 2. člen (2), via anchor
-- anchor_SiTax26_seProfitReduction_2026; ZPSV 8., 11.-14. člen + ZDOsk-1 2 %: 40,20 % in 2026): 90.000 EUR revenue,
-- profit 42.000, reduced 31.500 (inside the 2026 bounds 18.174,77 / 106.476,53), x 40,20 % = 12.663,00 EUR
#guard SiTax26.legacySeContrib { year := 2026, normRev := 9000000, normFull := true } == 1266300

/- Slovenia national, actual-expense activity, 2025/2026.
ZPIZ-2 13(3), 15(1),(3), 145(2),(4)-(6): "zniža za 25 %", "60 % ...
preračunane na mesec", "3,5-kratnik". Active work is insured at a loss.
FURS monthly SZ workbooks and full operative quotations/hashes/conditions:
owners/SI/work/w_20261128/BUSINESS_SOURCE.md. Contributions round by
component each month. A prior assessed profit is used when supplied; changing
assessment dates and prior profits otherwise remain unsupported. -/
def businessActive (p : Person) : Bool := p.se != 0 || p.seActive

def activityShare (p : Person) : Int :=
  if let some s := p.seShare.filter (0 ≤ ·) then clamp 0 BP (s * 100)
  else BP - employmentShare p

def actualMonthlyBounds (p : Person) (m : Nat) : Int × Int :=
  let first := p.startOfYear || (!p.june30 && m == 0)
  if p.year == 2026 then
    if first then (143695, 838222) else (152162, 887611)
  else
    if first then (133257, 777333) else (143695, 838222)

def actualMonthlyProfit (p : Person) : Int :=
  divR .halfUp (pos (p.sePrior.getD p.se) * 7500) (BP * 12)

def actualContrib (p : Person) (share : Int) : Int :=
  ((List.range 12).map fun m =>
    let (lo, hi) := actualMonthlyBounds p m
    let fullBase := clamp lo hi (actualMonthlyProfit p)
    let base := divR .halfUp (fullBase * share) BP
    let ordinary := ([1550, 885, 636, 656, 53, 10, 10, 14, 6].map
      fun rate => pct base rate).foldl (· + ·) 0
    let care := if p.year == 2026 || (!p.startOfYear && m >= 6) then pct base 200 else 0
    ordinary + care).foldl (· + ·) 0

def seContrib (p : Person) : Int :=
  if p.year < 2025 || !businessActive p then legacySeContrib p
  else if activityShare p <= 0 then sideContribP p
  else actualContrib p (activityShare p)

/-- The part of the s.p. contributions deductible in the annual base (actual-expense s.p. only), at most the activity
income: ZDoh-2 čl. 60(1)-(2) (in force for 2025 & NPB 36 for 2026): "Če je davčna osnova negativna, zavezanec izkaže izgubo. Izgubo lahko
zavezanec pokriva z zmanjšanjem davčne osnove od dohodka iz dejavnosti v naslednjih petih letih" — a loss of the
activity is carried forward against activity income only, never set against wages or pensions (cap added 2026-11-21;
the carry-forward itself is not modelled: one year). -/
def seContribDeductible (p : Person) : Int :=
  if p.se > 0 then
    let c := if p.normRev > 0 then min (seContrib p) (pct (clamp (seMinBaseP p) (seMaxBaseP p) (pos p.se)) (yp p.year).seRate) else seContrib p
    min c p.se
  else 0

-- Employee contributions at the year's rate (2025: `employeeSSC`; 2022-2024: 22,10 %, `Years.yp`).
/-- `--eurostat` (convention, Eurostat earn_net ESMS 3.4: contribution parameters "refer to the beginning of the fiscal
year, i.e. changes occurring later during the year are ignored"): 2025 with the contributions in force on 1. 1. 2025:
employee 22,10 % (the 1,00 % long-term-care contribution applies "za obdobje od 1. julija 2025 dalje", ZDOsk-1; FURS
brošura 2.2), no pension LTC, OZP 12 x 35,00 (35,00 EUR 1.1.2024-28.2.2025, FURS OZP table). -/
def ypStart2025 : YP := { yp 2025 with eeRate := 2210, ozp := 12 * 3500, pensionLtc := 0 }
/-- `--euromod` (convention, not statute; EUROMOD "Nowcasting prices" note, Feb 2025, s. 1.3-1.4: "Legislative
parameters of the tax system are referred in EM to 30 June"; software/euromod/model/Documentation, sha256 64eb954e…):
2025 with the OZP in force on 30. 6. 2025, 37,17 EUR a month for all 12 months (FURS OZP table; EUROMOD country report
SI 2022-2025 §2.6.4: "As of March 2025, the compulsory health insurance contribution thus amounts to 37.17 EUR"). The
long-term-care contribution keeps its statutory start (1,00 % "za obdobje od 1. julija 2025 dalje", ZDOsk-1): the
country report states this treatment for that policy (§2.2.4 "introduced on 1 July 2025"; §2.6 rate lists "from July
1st 2025"), which governs over the general 30-June rule (tests/convention_policy.json, euromod_convention_mode).
2022-2024: no tax or SSC parameter of an employee changes within the year (OZP 35,00 all of 2024). -/
def ypJune2025 : YP := { yp 2025 with ozp := 12 * 3717 }
def ypP (p : Person) : YP :=
  if p.june30 && p.year = 2025 then ypJune2025
  else if p.startOfYear && p.year = 2025 then ypStart2025
  else if p.june30 && p.year = 2026 then { yp 2026 with ozp := 12 * 3936 }
  else if p.startOfYear && p.year = 2026 then { yp 2026 with ozp := 12 * 3717 }
  else yp p.year

def wageSSC (p : Person) : Int := { employeeSSC with sched := Schedule.flat (ypP p).eeRate }.amount p.wages
def pensionLTC (p : Person) : Int := pct p.pension (ypP p).pensionLtc
/-- ZIUZDS čl. 39(2), ZZZS official OZP guide §7.1: CSD-recognised payment right for VD.
"upravičencem, ki so brez dohodkov, od katerih bi se lahko obračunal oziroma odvedel OZP,
bo ta prispevek plačala Republika Slovenija."
With collection income, OZP remains withheld; any higher DSP/VD is not computed here.
The flag confirms a valid CSD decision and actual direct budget payment for the entire tax year.
Other collection-income categories are covered by this supplied payer status; eligibility is not inferred.
2025/2026 source/version/hash/conditions: jobs/ownsi/ozp_vd_sources.json;
https://zavezanec.zzzs.si/prispevki-za-obvezno-zdravstveno-zavarovanje/obvezni-zdravstveni-prispevek/ -/
def ozpDirectVdBudget (p : Person) : Bool :=
  (p.year == 2025 || p.year == 2026) && p.ozpVdDirectBudget &&
  p.wages == 0 && p.pension == 0 && p.se == 0 && p.normRev == 0 && !p.seActive

def ozp (p : Person) : Int :=
  if ozpDirectVdBudget p then 0 else if p.age ≥ 18 then (ypP p).ozp else 0

def employeeSocial (p : Person) : Int := wageSSC p + pensionLTC p + seContrib p + ozp p

/-- čl. 111(3)-(4): "skupni dohodek" for the additional general allowance: employment (incl. pension), activity
(profit before contributions; NOT flat-rate-expense income), … (gross, as FURS's monthly table "bruto"). -/
def skupniDohodek (p : Person) : Int := p.wages + p.pension + pos p.se

/-- čl. 109(1), 41: annual base (normirani income excluded). OZP is deducted as an obligatory contribution. -/
/- national Slovenia, 2025 and 2026.
ZDoh-2 60. člen (1)-(3), 109. člen (1), NPB35/36:
"Izgubo lahko zavezanec pokriva z zmanjšanjem davčne osnove od dohodka iz
dejavnosti v naslednjih petih letih." A current actual-activity loss is not
offset against wages or pensions. Carry-forward history remains unsupported.
Official source URLs, hashes and year applicability: owners/SI/FIXES.md. -/
def annualBase (p : Person) : Int :=
  pos (p.wages + p.pension + pos p.se - wageSSC p - pensionLTC p - seContribDeductible p - ozp p)

/-- The pension's share of the annual base (for the čl. 112(7) cap). -/
def pensionBase (p : Person) : Int := pos (p.pension - pensionLTC p)

def generalAllowance (p : Person) : Int := (yp p.year).generalTaper.amount (skupniDohodek p)
def ageAllowance (p : Person) : Int := if p.age ≥ 70 then (yp p.year).age70 else 0
/-- national Slovenia, 2023-2026; ZDoh-2 113. člen (6):
"vključno z letom, v katerem dopolni 29 let starosti";
"sorazmerno glede na število mesecev delovnega razmerja ... vsak polni mesec zaposlitve".
An explicit siYoungWorkerFullMonths supplies actual full months, including zero for paid arrears.
Absent/invalid months retain the stationary 12-month profile. No employment period is inferred.
Source copies/URLs/version dates/hashes and indexed 2025/2026 amounts: jobs/ownsi/young_months_sources.json. -/
def youngAllowance (p : Person) : Int :=
  if p.age ≤ 29 ∧ p.wages > 0 then
    let months := match p.youngMonths with | some m => if 0 ≤ m ∧ m ≤ 12 then m else 12 | none => 12
    divR .halfUp ((yp p.year).young * months) 12
  else 0
/-- Mandatory ZPIZ contribution (15.50 % + 8.85 %) for an actual-expense self-employed person (cents). -/
def actualZpiz (p : Person) (share : Int) : Int :=
  ((List.range 12).map fun m =>
    let (lo, hi) := actualMonthlyBounds p m
    let base := divR .halfUp (clamp lo hi (actualMonthlyProfit p) * share) BP
    pct base 1550 + pct base 885).foldl (· + ·) 0

/-- ZDoh-2 čl. 117(1), 118, 119(1); Pravilnik UL RS 104/25 (2026): PDPZ relief up to 24 % of mandatory
ZPIZ contributions (5.844 % of wage or pension) and at most 3,224.18 EUR in 2026 (3,054.65 EUR in 2025). -/
def pdpzAllowance (p : Person) : Int :=
  if p.noAllowances || p.year < 2025 || p.pdpz ≤ 0 then 0
  else
    let wagePenCap := divR .halfUp ((pos p.wages + pos p.pension) * 5844) 100000
    let seZpizCap :=
      if businessActive p && activityShare p > 0 then pct (actualZpiz p (activityShare p)) 2400 else 0
    let yearCap := if p.year ≥ 2026 then 322418 else 305465
    min (pos p.pdpz) (min (wagePenCap + seZpizCap) yearCap)

def ownAllowances (p : Person) : Int :=
  if p.noAllowances then 0 else generalAllowance p + ageAllowance p + youngAllowance p + pdpzAllowance p

/-- Base before dependants' allowances. -/
def base0 (p : Person) : Int := annualBase p - ownAllowances p

/-- Net annual base after dependants' allowances `d` (čl. 119(1)). -/
def netBase (p : Person) (d : Int) : Int := pos (base0 p - d)

/-- Tax by čl. 122 on the net base, to the cent (half up). -/
def taxOn (x : Int) : Int := sched.tax Rule.unitHalfUp x

/-- čl. 122 with the year's schedule (2025: `taxOn`). -/
def taxBefore (p : Person) (d : Int) : Int := (yp p.year).sched.tax Rule.unitHalfUp (netBase p d)

/-- čl. 112(3), (7): 13,5 % of the pension, at most the tax on the pension (its proportional share). -/
def pensionCredit (p : Person) (d : Int) : Int :=
  let ab := annualBase p
  -- čl. 112(7): "se prizna največ v višini dohodnine, obračunane od posameznega dohodka". The tax on the pension is
  -- its share of the tax: the pension (less its own contribution) over the sum of the incomes, each less its own
  -- contributions; OZP and the allowances are spread over all of them. Fix 2026-11-21 (global/monoscan): the share
  -- used to be pensionBase / annualBase, which exceeds 1 once OZP is deducted, so the credit exceeded the tax and
  -- incomeTax went negative (pension 18 081 alone: credit 2 331 against a tax of 2 274).
  let parts := pensionBase p + pos (p.wages - wageSSC p) + pos (p.se - seContribDeductible p)
  if ab ≤ 0 ∨ p.pension ≤ 0 ∨ parts ≤ 0 then 0
  else min (pct p.pension pensionCreditRate) (min (taxBefore p d) (taxBefore p d * pensionBase p / parts))

def personTax (p : Person) (d : Int) : Int := taxBefore p d - pensionCredit p d

/-- ZDoh-2 čl. 80(1)(4), 104.a-104.c, 132(3) (ZINR UL RS 40/25, effective 2026-03-05):
15 % final tax on paid-out INR return, exempt after 15 years from opening or last payout. -/
def inrTax (p : Person) : Int :=
  if p.year ≥ 2026 && !p.inrExempt15y then pct (pos p.inrReturnPayout) 1500 else 0

/-- Final taxes on capital income and rent (čl. 132, 133, 135.č) and on flat-rate s.p. income (čl. 135.a). -/
def capitalTax (p : Person) (holding : Int) : Int :=
  pct (pos (p.interest - (if p.nonResident then 0 else interestExempt))) capitalRate + pct (pos p.dividends) capitalRate
    + pct (pos p.gains) (gainsRate holding) + pct (pos p.rent - pct (pos p.rent) rentCostPct) (rentRateY p.year)
    + inrTax p

def normTax (p : Person) : Int :=
  if p.year ≥ 2026 then (if p.normFull then normSchedFull26 else normSchedPart26).tax Rule.unitHalfUp (normProfit p)
  else pct (normProfit p) normTaxRate

/-- Total of the čl. 114 child allowances for `n` children. -/
def childTotal (n : Nat) : Int := ((List.range n).map childAmount).foldl (· + ·) 0

/-- A person's own income for the dependant test (čl. 115(1): "vsi dohodki po tem zakonu"). -/
def ownIncome (p : Person) : Int :=
  p.wages + p.pension + pos p.se + p.normRev + p.interest + p.dividends + p.gains + p.rent

/-- čl. 115(1): a dependent spouse is not employed, has no activity and own income below 2.838,30. -/
/- Slovenia national, 2022-2026.
ZDoh-2 čl. 115(1): "zakonec, ki ni zaposlen ter ne opravlja dejavnosti";
"vsi dohodki po tem zakonu" count against the existing own-income limit.
Čl. 15(5): income is recognised "ko je izplačan ... ali ... dan na razpolago".
The optional input declares actual nonemployment and support by the spouse
throughout the year (čl. 114(9)); paid wage income may relate to earlier work.
An explicit false denies that full-year status. Positive declared employment
insurance conflicts with a true status; activity and income checks still apply.
Absent status preserves the existing stationary household profile.
Official URL/version/hash/conditions: jobs/ownsi/spouse_status_sources.json.
-/
def isDependentSpouse (p : Person) : Bool :=
  let notEmployed := match p.spouseStatus with
    | none => p.wages == 0
    | some b => b && p.empShare.all (· ≤ 0)
  notEmployed && p.se == 0 && !p.seActive && p.normRev == 0 &&
    decide (ownIncome p < (yp p.year).otherDep)

/-- Tax of a couple when the first takes `dA` of the child allowances `D` and the second the rest (with the
spouse allowances `sA`, `sB` already decided). -/
def coupleTax (a b : Person) (sA sB D dA : Int) : Int :=
  personTax a (sA + dA) + personTax b (sB + (D - dA))

/-- čl. 114(10): one parent claims, the other gets only what the first cannot use. -/
def claimFirst (a b : Person) (sA sB D : Int) (first : Nat) : Int :=
  if first == 0 then min D (pos (base0 a - sA)) else D - min D (pos (base0 b - sB))

/-- The parents' cheapest split (they may agree, čl. 114(10)-(11), and split by months, čl. 114(9)): the tax is
convex and piecewise linear in the split, so the minimum is at 0, D or a bracket edge of either parent. -/
def bestSplit (a b : Person) (sA sB D : Int) : Int :=
  let edges : List Int := (yp a.year).edges
  let cands : List Int := [0, D, claimFirst a b sA sB D 0, claimFirst a b sA sB D 1] ++
    edges.map (fun t => base0 a - sA - t) ++ edges.map (fun t => D - (base0 b - sB - t))
  let cands := cands.map (clamp 0 D)
  cands.foldl (fun best x => if coupleTax a b sA sB D x < coupleTax a b sA sB D best then x else best) D

/-- Monthly otroški dodatek (cents) for a family with yearly net income `famNet` (cents), `members` persons and
children aged `kids` (oldest first): class by income per person per month (ZUPJS čl. 22(2)), amount by rank,
+30 % for a single-parent family (ZSDP-1 čl. 72(1)). -/
def cbMonthlyOf (famNet : Int) (members : Nat) (kids : List Nat) (lone : Bool) : Int :=
  let cls := classTable.lookup (famNet / 12 / (members : Int)) 0
  ((kids.zipIdx).map fun (a, i) =>
    let m := childBenefitMonthly cls i (a ≥ 15)
    if lone then pct m loneParentPct else m).foldl (· + ·) 0

/-! ## Reading the household -/

def eurC (x : Int) : Int := x * CENT

def jBool (j : Json) (k : String) (d : Bool) : Bool := boolField j k d

/-- gfr1c: an adult declared non-resident (`resident` or `taxResident` false), and one whose `residenceCountry` is
another EU/EEA state (čl. 116). -/
def nonResidentSi (r : Json) : Bool :=
  (r.getObjValAs? Bool "resident").toOption == some false || (r.getObjValAs? Bool "taxResident").toOption == some false
def eeaResidentSi (r : Json) : Bool :=
  ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL",
    "PL", "PT", "RO", "SK", "ES", "SE", "IS", "LI", "NO"].contains
    (((r.getObjValAs? String "residenceCountry").toOption.getD "").toUpper)

def persons (c : HouseholdLine) : List Person :=
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n == 2 then (if i == 0 then half1 x else half2 x) else x
  (c.adults.zipIdx).map fun (a, i) =>
    let r := raws.getD i Json.null
    { age := a.age, wages := eurC a.wages, se := eurC a.selfEmployment, pension := eurC a.pension,
      normRev := eurC (TaxKernel.K.«siNormRevenue».int r), normFull := jBool r "siNormFullTime" true,
      ozpVdDirectBudget := jBool r "siVarstveniOZPDirectBudgetAllYear" false,
      spouseStatus := (match r.getObjVal? TaxKernel.K.«siSpouseDependentStatusAllYear».name with
        | .ok (.bool b) => some b
        | _ => none),
      youngMonths := TaxKernel.K.«siYoungWorkerFullMonths».int? r,
      empShare := TaxKernel.K.«siEmploymentShare».int? r,
      seActive := jBool r "siSelfEmploymentActive" false,
      seShare := TaxKernel.K.«siSelfEmploymentShare».int? r,
      sePrior := (match r.getObjVal? TaxKernel.K.«siPriorContributionProfit».name with
        | .ok Lean.Json.null => none
        | .ok _ => some (eurC (TaxKernel.K.«siPriorContributionProfit».int r))
        | .error _ => none),
      interest := share (eurC c.interest) i, dividends := share (eurC c.dividends) i + eurC (TaxKernel.K.«siRecordDividends».int r),
      gains := share (eurC c.capitalGains) i, rent := share (eurC c.rentalIncome) i,
      pdpz := eurC (TaxKernel.K.«siPdpzContribution».int r),
      inrReturnPayout := eurC (TaxKernel.K.«siInrReturnPayout».int r),
      inrExempt15y := jBool r "siInrExempt15Years" false, year := c.year,
      nonResident := nonResidentSi r,
      noAllowances := nonResidentSi r && !eeaResidentSi r }

def partners (c : HouseholdLine) : Bool := c.isCouple && (c.married || c.bool? "cohabiting" == some true)

/-- Slovenia national, 2023/2025/2026; ZDoh-2 114. člen (10)-(11):
"drugemu pa le morebitna razlika do celotne višine olajšave";
"se prizna vsakemu zavezancu sorazmerni del olajšave".
Valid explicit siChildClaim states the claimants of the same qualified supported children.
Parent claims do not require marriage; spouse allowances still require partners.
Official copies/URLs/version applicability/hashes: jobs/ownsi/child_claim_sources.json. -/
def explicitChildClaim (c : HouseholdLine) : Bool :=
  c.int? "siChildClaim" == some 0 || c.int? "siChildClaim" == some 1 ||
  c.str? "siChildClaim" == some "half"

/-- Dependent children for the tax allowance: under 18 (čl. 115(2)), or under 26 in school (čl. 115(3)). -/
def taxChildren (c : HouseholdLine) : Nat :=
  if c.bool? "siChildrenInSchool" == some true then c.childrenUnder 26 else c.childrenUnder 18

/-- ZDoh-2 čl. 114(9): "upošteva le čas, ko je zavezanec takega člana dejansko preživljal".
Held official NPB34/35/36 (2025/2026), https://pisrs.si/pregledPredpisa?id=ZAKO4697;
version dates and SHA256: jobs/ownsi/child_interval_sources.json.
Per child, siSupportFromMonth/siSupportToMonth state the inclusive support calendar.
When supplied, these calendars take precedence over the common siChildSupportMonths.
Other qualified children keep their declared full-year profile. No birth month is inferred.
Čl. 114(1), (9): apply the year's allowance to the supported children in each month;
the annual proportion is assessed in cents, rather than monthly withholding amounts. -/
def childSupportTotal (c : HouseholdLine) : Int :=
  let ageLimit := if c.bool? "siChildrenInSchool" == some true then 26 else 18
  let kids := (TaxKernel.K.«children».arr c.raw).toList.filter fun j => decide (TaxKernel.K.«age».nat j < ageLimit)
  let hasPeriod := kids.any fun j =>
    match j.getObjVal? TaxKernel.K.«siSupportFromMonth».name, j.getObjVal? TaxKernel.K.«siSupportToMonth».name with
    | .error _, .error _ => false
    | _, _ => true
  if !hasPeriod then
    childTotalY c.year (taxChildren c) * clamp 0 12 ((c.int? "siChildSupportMonths").getD 12) / 12
  else
    let total := (List.range 12).foldl (fun acc k =>
      let m : Int := Int.ofNat k + 1
      let n := (kids.filter fun j => decide
        (TaxKernel.K.«siSupportFromMonth».int j 1 ≤ m ∧ m ≤ TaxKernel.K.«siSupportToMonth».int j 12)).length
      acc + childTotalY c.year n) (0 : Int)
    total / 12

/-! ## Result -/

structure Result where
  ps : List Person
  dep : List Int          -- dependants' allowances per person (cents)
  bases : List Int        -- net annual bases
  before : List Int       -- tax before the pension credit
  credits : List Int
  taxes : List Int        -- personal annual tax
  capital : List Int      -- final capital/rent taxes
  norm : List Int         -- final flat-rate s.p. taxes
  social : List Int
  famNet : Int            -- family net income (cents/year) for the child-benefit test
  members : Nat
  perPerson : Int         -- cents/month
  cls : Int
  cbMonthly : Int
  /-- monthly amount in January-February (the previous Sklep's table; = `cbMonthly` with `--oecd`) -/
  cbJanFeb : Int
  largeFam : Int
  benefits : Int
  deriving Inhabited

def sumL (l : List Int) : Int := l.foldl (· + ·) 0

/-- `oecd`: the OECD convention of the March amounts for all 12 months (flag `--oecd`). Statute (default): ZUTPG
čl. 3 indexes from 1 March (each Sklep: "od 1. marca"), so January-February use the previous Sklep's table
(`Years.cbJanFeb`). 
`janTable` (convention, not statute; `--jan-table`): the child-benefit table in force on 1 January (the previous
Sklep) for all 12 months, as OECD TaxBEN 2024 does; ZUTPG čl. 3 applies each Sklep only "od 1. marca". -/
def compute (c : HouseholdLine) (oecd : Bool := false) (janTable : Bool := false) (startOfYear : Bool := false)
    (june30 : Bool := false) : Result :=
  let ps := (persons c).map fun p => { p with startOfYear, june30 }
  -- `siForgoDependants` (euros): child allowances the parents choose not to claim (čl. 114).
  -- Čl. 114(9): actual support calendar, separately per child when stated.
  let supported := childSupportTotal c
  let D := pos (supported - eurC ((c.int? "siForgoDependants").getD 0))
  let holding := (c.int? "siHoldingYears").getD 0
  let dep : List Int :=
    match ps with
    | [_] => [D]
    | [a, b] =>
      if partners c || explicitChildClaim c then
        let sA := if partners c && isDependentSpouse b then (yp c.year).otherDep else 0
        let sB := if partners c && isDependentSpouse a then (yp c.year).otherDep else 0
        let dA := match c.int? "siChildClaim", c.str? "siChildClaim" with
          | some 0, _ => claimFirst a b sA sB D 0
          | some 1, _ => claimFirst a b sA sB D 1
          | _, some "half" => D / 2  -- čl. 114(11): no agreement, each a proportional part
          | _, _ => bestSplit a b sA sB D
        [sA + dA, sB + (D - dA)]
      else [D, 0]
    | _ => ps.map fun _ => 0
  let pd := ps.zip dep
  let bases := pd.map fun (p, d) => netBase p d
  let before := pd.map fun (p, d) => taxBefore p d
  let credits := pd.map fun (p, d) => pensionCredit p d
  let taxes := pd.map fun (p, d) => personTax p d
  let capital := ps.map fun p => capitalTax p holding
  let norm := ps.map normTax
  let social := ps.map employeeSocial
  -- otroški dodatek: the family = the applicant, the partner and the children (ZUPJS čl. 10(1))
  let fam : List Nat := if partners c then [0, 1] else [0]
  let netOf (i : Nat) : Int :=
    let p := ps.getD i default
    -- Pravilnik PRAV12104 čl. 2: income less costs, taxes and obligatory contributions; čl. 10(2): flat-rate
    -- s.p. income = profit less the tax (contributions not deducted)
    p.wages + p.pension + p.se + normProfit p + p.interest + p.dividends + p.gains + p.rent
      - (wageSSC p + pensionLTC p + seContribDeductible p + ozp p)
      - taxes.getD i 0 - capital.getD i 0 - norm.getD i 0
  -- Slovenia national; ZUPJS 15. člen (2), PRAV12104 2. člen:
  -- "dohodek v preteklem koledarskem letu ... ki se vedno upoštevajo kot tekoči dohodki";
  -- "po zmanjšanju za stroške, davke in obvezne prispevke za socialno varnost".
  -- Explicit siChildBenefitAssessmentIncomeCents supplies the complete actual annualized
  -- assessment income for this family/period; it does not derive history from current wages.
  -- Absent/invalid input retains the stationary profile. Sources: jobs/ownsi/cb_assessment_sources.json.
  -- a share or property gain given as a disposal record (taxed by the capital-gains family) counts net of its tax,
  -- as a gain given as capitalGains does in netOf
  let computedFamilyIncome := pos (sumL (fam.map netOf)) + pos ((c.int? "siCbDisposalNetCents").getD 0)
  let famNet := match c.int? "siChildBenefitAssessmentIncomeCents" with
    | some income => if 0 ≤ income then income else computedFamilyIncome
    | none => computedFamilyIncome
  let kids := ((c.children.filter (·.age < 18)).mergeSort (fun x y => x.age ≥ y.age)).map (·.age)
  let members := fam.length + c.children.length
  let perPerson := famNet / 12 / (members : Int)
  let lone := (c.bool? "siLoneParent").getD (!partners c && kids.length > 0)
  let tM := cbFor c.year
  -- `--euromod`: the table in force on 30 June (the year's Sklep, from 1 March) for all 12 months
  let tJ := if oecd || june30 then tM else cbJanFeb c.year
  -- ZUPJS čl. 22(2)-(3) class and rank, ZSDP-1 čl. 72(1) +30 % for a single-parent family, per table
  let cbm (t : CBT) : Int :=
    let k := t.cls perPerson
    ((kids.zipIdx).map fun (a, i) =>
      let m := t.amount k i (a ≥ 15)
      if lone then pct m loneParentPct else m).foldl (· + ·) 0
  let cls := tM.cls perPerson
  let cbMonthly := cbm tM
  let cbJF := cbm tJ
  let lf := tM.largeFamily (c.childrenUnder 18)
  { ps, dep, bases, before, credits, taxes, capital, norm, social, famNet, members, perPerson, cls, cbMonthly,
    cbJanFeb := cbJF, largeFam := (if janTable then tJ.largeFamily (c.childrenUnder 18) else lf),
    benefits := if janTable then 12 * cbJF + tJ.largeFamily (c.childrenUnder 18) else 10 * cbMonthly + 2 * cbJF + lf }

def outWith (args : List String) (c : HouseholdLine) : Out :=
  let oecd := args.contains "--oecd"
  let jan := args.contains "--jan-table" && !oecd
  let euromod := args.contains "--euromod"
  let r := compute c oecd jan (args.contains "--eurostat") euromod
  let it := sumL r.taxes + sumL r.capital + sumL r.norm
  let personJ : List Json := (List.range r.ps.length).map fun i =>
    let p := r.ps.getD i default
    Json.mkObj [("annualBase", toJson (toEur (annualBase p))), ("generalAllowance", toJson (toEur (generalAllowance p))),
      ("ownAllowances", toJson (toEur (ownAllowances p))), ("dependants", toJson (toEur (r.dep.getD i 0))),
      ("netBase", toJson (toEur (r.bases.getD i 0))), ("taxBefore", toJson (toEur (r.before.getD i 0))),
      ("pensionCredit", toJson (toEur (r.credits.getD i 0))), ("tax", toJson (toEur (r.taxes.getD i 0))),
      ("capitalFinalTax", toJson (toEur (r.capital.getD i 0))), ("normFinalTax", toJson (toEur (r.norm.getD i 0))),
      ("social", toJson (toEur (r.social.getD i 0)))]
  -- ZUPJS 15. člen (2); assessment provenance, not an independently derived history.
  -- Official versions/hashes and input scope: jobs/ownsi/cb_assessment_sources.json.
  let incomeNote := match c.int? "siChildBenefitAssessmentIncomeCents" with
    | some income => if 0 ≤ income then "; child-benefit assessment income supplied explicitly"
                     else "; child-benefit assessment income: current-year net-income profile"
    | none => "; child-benefit assessment income: current-year net-income profile"
  Out.make c "SI" "EUR" (toEur it) (employeeSocial := toEur (sumL r.social)) (benefits := toEur r.benefits)
    (detail := [Out.d "taxableIncome" (toEur (sumL r.bases)), Out.d "taxBeforeCredits" (toEur (sumL r.before)),
      Out.d "taxCents" it, Out.d "socialCents" (sumL r.social),
      ("persons", Json.arr personJ.toArray),
      Out.d "childBenefitClass" r.cls, Out.d "incomePerPersonMonthlyCents" r.perPerson,
      Out.d "childBenefitMonthlyCents" r.cbMonthly, Out.d "childBenefitJanFebMonthlyCents" r.cbJanFeb,
      Out.d "largeFamilyAllowance" (toEur r.largeFam),
      Out.dStr "note" ((if jan then "--jan-table: child benefit at the table in force on 1 January for all 12 months (TaxBEN convention)" else if euromod && !oecd then "--euromod: parameters in force on 30 June (EUROMOD Nowcasting note s. 1.4): child benefit at the year's Sklep (from 1 March) for all 12 months, 2025 OZP 37,17 EUR for 12 months; LTC from 1 July 2025 (EUROMOD CR SI §2.2.4, §2.6)" else if oecd then "--oecd: child benefit at the amounts from 1 March for all 12 months (OECD convention)"
        else "ZDoh-2 as in force on 1 January of the tax year (čl. 2; 2022-2025); child benefit Jan-Feb at the previous Sklep, Mar-Dec at the year's Sklep (ZUTPG čl. 3)") ++ incomeNote)])
    (unsupported := ["withholding (akontacija) and its settlement", "minimum contribution base for employees (60 % PP)",
      "child benefit: previous-year income (ZUPJS čl. 15(2)), the +20 % for a child under 4 not in kindergarten, assets test",
      "student work, special-needs children, parents as dependants", (if r.ps.any (fun p => p.ozpVdDirectBudget) then
        "OZP: CSD eligibility and compensating DSP/VD are not computed; direct-budget profile is limited to 2025-2026 without collection income or activity"
        else "OZP paid by the state for low-income persons")] ++
      (if r.ps.any businessActive then ["actual-business insurance: full-year stationary assessment; siPriorContributionProfit reads assessed pre-contribution profit; prior assessment changes/return dates, first-registration subsidies, pension entitlement and simultaneous actual/flat-expense activity allocation are not computed", "s.p. alongside employment (ZPIZ-2 čl. 13(2)-(3), čl. 20): working hours are not an input; the employment's share of full-time insurance is siEmploymentShare or wages / (12 x minimum wage) (convention); an active actual-expense s.p. is insured at a loss; siSelfEmploymentShare states partial insured time, and siSelfEmploymentActive distinguishes zero-income active trade from absence; payable pension must be supplied after re-entry rules",
      "loss of an actual-expense s.p. (contributions above the activity income) carried forward (ZDoh-2 čl. 60): not modelled, the year only"] else []) ++
      (if c.year < 2025 then ["tax year " ++ toString c.year ++ ": schedule, general/child/dependant/age/young allowances, employee rate, OZP, s.p. rate and child benefit are year-specific; flat-rate expenses (čl. 59) and the rent rate (čl. 135.č) follow the dated ZDoh-2 versions; pension credit, capital and flat-rate s.p. rates are unchanged from 2025 in those versions; s.p. minimum/maximum bases (60 % / 350 % of the SURS average wage) and the side-occupation lump sums use 2025 values (not cited per year)"] else []) ++
      -- Y2026 (builder 2): what the 2026 year does not read
      (if c.year == 2026 then ["tax year 2026: child-benefit 2026 tables from GOV.SI apply March-December and 2025 tables January-February under the stationary annual illustration; grade C for application/renewal dates and the July 2026 lone-parent definition. FURS Lestvica 2026 (schedule and allowances, A); employee 22,10 % + LTC 1 % and pensioners' LTC 1 % all year (B); OZP 2026 read (37,17 EUR Jan-Feb, 39,36 EUR from 1 March 2026, Ur. l. RS 16/2026, A); 2026 minimum wage (1.481,88 EUR, GOV.SI / ZMinP, A), s.p. rate (40,20 %) & monthly PP bases / side-occupation lump sums (FURS SZ_01..07_2026 & Pavsalni_prispevki_2026, A), and flat-rate s.p. expenses & 20 % / 35 % progressive schedule (ZPZR Ur. l. RS 91/25, 32/26 čl. 6-7 & ZDoh-2 NPB 36 čl. 59, A) read; ZPZR čl. 6 prior-two-year turnover entry caps / 5-year re-entry cooldown and ZPIZ-2 čl. 145(2),(6) prior-year profit base reference not modelled"] else []) ++
      (if c.year == 2022 && !oecd && !euromod then ["2022: January-February child benefit at the March-2022 amounts (the 2021 table was not fetched)"] else []))

def out (c : HouseholdLine) : Out := outWith [] c

def country : Country :=
  { code := "SI", name := "Slovenia", currency := "EUR", year := "2025", compute := out, computeWith := outWith }

/- Monotonicity fixes 2026-11-21 (global/monoscan), hand checks in cents:
   * pensioner, pension 18 081 € only: the čl. 112(7) cap makes the credit at most the tax: tax 0, never negative;
   * employed full time (wages 45 203 € >= 12 x 1 277,72 €) with an s.p.: the čl. 20 lump sums, 1 224,57 €, and only
     151 € of them deductible (the activity income, ZDoh-2 čl. 60);
   * no employment: 39,20 % of the 60 % PP minimum base (1 436,95 € x 12 = 17 243,40 €) = 6 759,41 €;
   * half-time by the convention (wages 6 x 1 277,72 € = 7 666,32 €): half of that, 3 379,71 €. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personTax { age := 67, pension := 1808100 } 0 = 0
#guard seContrib { wages := 4520300, se := 15100 } = sideContribYear ∧ sideContribYear = 122457
#guard seContribDeductible { wages := 4520300, se := 15100 } = 15100
#guard seContrib { se := 1500000 } = 671960
#guard seContrib { wages := 766632, se := 1500000 } = 335992

-- Y2026 (ownsi) guards: 2026 s.p. minimum base (1436,95 + 11 * 1521,62 = 18 174,77 EUR) monthly component rounding gives 7 306,14 EUR;
-- 2026 side-occupation lump sum = 1 347,42 EUR; 2026 ZPZR čl. 7(1) progressive 20 % / 35 % flat-rate s.p. final tax.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard seContrib { year := 2026, se := 1500000 } = 730614
#guard seContrib { year := 2026, wages := 2000000, se := 15100 } = 134742
#guard normTax { year := 2025, normRev := 15000000, normFull := true } = 2040000
#guard normTax { year := 2026, normRev := 12000000, normFull := true } = 1440000
#guard normTax { year := 2026, normRev := 15000000, normFull := true } = 2490000
#guard normTax { year := 2026, normRev := 6000000, normFull := false } = 1010000

end SiTax26

-- B5 statute tests: begin (cents, 2026; expected values by arithmetic from the anchored rates (Anchors.lean) and the quoted ZDoh-2 provisions; not the model's output)
-- provenance: statute (ZDoh-2 (NPB 36, in force 2026) čl. 132 (1): capital income taxed at 25 %, on gains 20 % after 5, 15 % after 10 years of holding, via anchors anchor_SiTax26_gainsRate_132, anchor_SiTax26_capitalRate; čl. 96 (1): no tax on gains after 15 years, via anchor anchor_SiTax26_gainsRate_96; čl. 133: interest "se zmanjša za 1.000 eurov", via anchor anchor_SiTax26_interestExempt): a gain of 10.000 € held 4 / 5 / 10 / 15 years; 2.000 € of interest; 1.000 € of dividends
#guard SiTax26.capitalTax { gains := 1000000, year := 2026 } 4 == 250000
#guard SiTax26.capitalTax { gains := 1000000, year := 2026 } 5 == 200000
#guard SiTax26.capitalTax { gains := 1000000, year := 2026 } 10 == 150000
#guard SiTax26.capitalTax { gains := 1000000, year := 2026 } 15 == 0
#guard SiTax26.capitalTax { interest := 200000, year := 2026 } 0 == 25000
#guard SiTax26.capitalTax { dividends := 100000, year := 2026 } 0 == 25000
-- B5 statute tests: end

-- B6 statute tests: begin (cents, 2026; each allowance isolated as the difference of ownAllowances between two persons who differ only in the allowance's condition; expected values by arithmetic from the anchored 2026 amounts (SiGlobal/Anchors.lean) and the quoted ZDoh-2 / ZPIZ-2 provisions; not the model's output)
/- ZDoh-2 čl. 113: 2026 allowance from age 70: 1 665,58 EUR; age 69: none. Pensioner with 20 000 EUR. -/
-- provenance: statute (ZDoh-2 čl. 113 (age 70) 2026 amount, via anchor anchor_SiTax26_ageAllowance_2026)
#guard SiTax26.ownAllowances { year := 2026, age := 70, pension := 2000000 } - SiTax26.ownAllowances { year := 2026, age := 69, pension := 2000000 } == 166558
/- ZDoh-2 čl. 113 (6): employee up to and including the year of turning 29: 1 443,50 EUR in 2026, pro rata by full
   months of employment: 12 months 144 350; 6 months 72 175; age 30 none. Wages 30 000 EUR. -/
-- provenance: statute (ZDoh-2 čl. 113 (6) "vključno z letom, v katerem dopolni 29 let", "sorazmerno ... vsak polni mesec zaposlitve", via anchors anchor_SiTax26_youngAllowance_2026 / anchor_SiTax26_youngAllowance_months)
#guard SiTax26.ownAllowances { year := 2026, age := 29, wages := 3000000 } - SiTax26.ownAllowances { year := 2026, age := 30, wages := 3000000 } == 144350
#guard SiTax26.ownAllowances { year := 2026, age := 25, wages := 3000000, youngMonths := some 6 } - SiTax26.ownAllowances { year := 2026, age := 30, wages := 3000000 } == 72175
/- ZDoh-2 čl. 117 (1), 118, 119 (1) with Pravilnik UL RS 104/25: PDPZ premium allowed up to 24 % of the mandatory
   pension contribution (5,844 % of the wage) and at most 3 224,18 EUR in 2026.
   wage 20 000 EUR, premium 10 000 EUR: 5,844 % x 2 000 000 = 116 880
   wage 20 000 EUR, premium 500 EUR: 50 000 (below the limit)
   wage 100 000 EUR, premium 10 000 EUR: 5,844 % = 584 400 > 322 418 -> 322 418 -/
-- provenance: statute (ZDoh-2 čl. 117 (1), 119 (1), 2026 cap 3 224,18 EUR, via anchors anchor_SiTax26_pdpzAllowance_117 / anchor_SiTax26_pdpzAllowance_cap2026)
#guard SiTax26.ownAllowances { year := 2026, age := 40, wages := 2000000, pdpz := 1000000 } - SiTax26.ownAllowances { year := 2026, age := 40, wages := 2000000 } == 116880
#guard SiTax26.ownAllowances { year := 2026, age := 40, wages := 2000000, pdpz := 50000 } - SiTax26.ownAllowances { year := 2026, age := 40, wages := 2000000 } == 50000
#guard SiTax26.ownAllowances { year := 2026, age := 40, wages := 10000000, pdpz := 1000000 } - SiTax26.ownAllowances { year := 2026, age := 40, wages := 10000000 } == 322418
/- ZPIZ-2 čl. 145: the monthly insurance base of an actual-expense self-employed person is the profit reduced by 25 %,
   per month; profit 40 000 EUR: 40 000 x 75 % / 12 = 2 500 EUR (between the 2026 minimum and maximum bases); pension
   contributions 15,50 % + 8,85 % = 387,50 + 221,25 = 608,75 EUR a month, 7 305 EUR a year. -/
-- provenance: statute (ZPIZ-2 čl. 145 "zniža za 25 %", via anchor anchor_SiTax26_actualMonthlyProfit_145; ZPIZ-2 čl. 153 15,50 % + 8,85 %)
#guard SiTax26.actualZpiz { year := 2026, se := 4000000 } 10000 == 730500
/- ZDoh-2 čl. 115 (2): a child counts until 18; (3): until 26 while in school. A child aged 18 adds nothing to one aged
   17; in school, one aged 25 counts as one child and one aged 26 not at all. -/
-- provenance: statute (ZDoh-2 čl. 115 (2)-(3), via anchor anchor_SiTax26_taxChildren_115)
#guard SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 17 }, { age := 18 }] } == SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 17 }] }
#guard SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 17 }] } > 0
#guard SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 25 }], raw := Lean.Json.mkObj [("siChildrenInSchool", Lean.Json.bool true)] } == SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 17 }] }
#guard SiTax26.childSupportTotal { id := "a", year := 2026, children := [{ age := 26 }], raw := Lean.Json.mkObj [("siChildrenInSchool", Lean.Json.bool true)] } == 0
-- B6 statute tests: end

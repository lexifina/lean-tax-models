import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Tunisia: impôt sur le revenu des personnes physiques (Code de l'IRPP et de l'IS, loi 89-114), revenus 2025

Statute:
* Barème: Code IRPP art. 44 I as replaced by **Loi n° 2024-48 du 9 décembre 2024 portant loi de finances pour 2025,
  art. 36** (JORT n° 149 of 10 December 2024, official PDF `finances.gov.tn/sites/default/files/2024-12/LF2025.pdf`,
  sha256 08feaf86e175…): bands 0–5,000 0 %; 5,000.001–10,000 15 %; 10,000.001–20,000 25 %; 20,000.001–30,000 30 %;
  30,000.001–40,000 33 %; 40,000.001–50,000 36 %; 50,000.001–70,000 38 %; above 70,000 40 %; art. 36 (2): "تطبق أحكام هذا
  الفصل على المداخيل المحققة ابتداء من غرة جانفي 2025". The printed "taux effectif à la limite supérieure" column
  (7.50 %, 16.25 %, 20.83 %, 23.88 %, 26.30 %, 29.64 %) is checked below with `#guard`.
* The DGI consolidated code (`jibaya.tn/wp-content/uploads/2025/07/code-IS-et-IRPP-francais-1.pdf`, sha256
  0006d25e15d7…, July 2025, "Modifié … Art 36-1 LF 2024-48"):
  art. 26 I: salary net of "les retenues obligatoires … régimes obligatoires de sécurité sociale" and "les frais
  professionnels fixés forfaitairement à 10% du reliquat … sans que la déduction dépasse 2.000 dinars par an";
  art. 26 II pensions "abattement de 25%"; art. 28 II rents: 25 % of gross deducted (built property);
  art. 40 I chef de famille 300 dinars; II "au titre des quatre premiers enfants … 100 dinars" (children under 20 on
  1 January); art. 5: the husband is chef de famille; the wife when the husband has no income.
  art. 44 I: "décompter la fraction du dinar comme un dinar entier".
* Contribution sociale de solidarité (CSS): LF 2018 (loi 2017-66) art. 53 and LF 2023 art. 22, read through the DGI's
  Note commune n° 1/2026 (`jibaya.tn/wp-content/uploads/2026/01/مذكرة-عامة-عدد-1.pdf`, part I, which restates the law
  in force to 31 December 2025): the CSS is the difference between the tax on the art. 44 barème with **half a point**
  added to each band rate ("بإضافة نصف نقطة لنسب الضريبة") and the tax without it, for wages paid from 1 January
  2023 to the end of 2025; exempt: persons with only wages/pensions whose net annual income after the family
  deductions does not exceed 5,000 dinars. `"source": "official secondary"` (the LF 2018 and LF 2023 texts themselves
  were not reached).
W5 pattern A (2026-11-20): CNSS employee contribution 9,18 % of all remuneration, deducted under art. 26 I before the
10 % professional expenses. Source: the CNSS page for employers of the non-agricultural sector, contributions tab
(cnss.tn, fetched 2026-11-20; official secondary: the décrets under loi 60-30 were not reached): "حددت نسبة اشتراكات
الضمان الاجتماعي بـ 25,75 % موزعة كما يلي : 16,57 % على كاهل المؤجر 9,18 % على كاهل الأجير" and the base "مجموع عناصر
الأجور و الرّواتب و المنح و غيرها من المنافع النقدية و العينية" (no ceiling; legislative references: loi 60-30 arts.
40-47, 105). `"w5Contrib": false` restores the pre-W5 model. Not modelled (flagged): interest and dividends (separate
withholding regimes not read).
HH1: Loi2024-48 arts.17(2),84(1), directly read in the held official JORT text, add a0.5% employee
fee from1January2025 on payroll declared to CNSS. IRPP art.26I (official DGI code) deducts compulsory
social-security withholdings before professional expenses. The employee total is9.68%.
Unit: individual; the chef de famille takes the family deductions.
-/

namespace TnTax
open TaxKernel

/-- Art. 44 I (LF 2025 art. 36): the barème (bp). -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (5000, 1500), (10000, 2500), (20000, 3000), (30000, 3300), (40000, 3600), (50000, 3800),
    (70000, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The CSS barème: every band rate + 50 bp (LF 2023 art. 22 via Note commune 1/2026). -/
def schedCss : Schedule :=
  Schedule.ofList [(0, 50), (5000, 1550), (10000, 2550), (20000, 3050), (30000, 3350), (40000, 3650), (50000, 3850),
    (70000, 4050)]

-- provenance: property (well-formedness of the parameter record)
theorem schedCss_valid : TaxKernel.Schedule.wf schedCss = true := by decide

def taxOn (ni : Int) : Int := sched.tax Rule.unitDown (pos ni)

/-- CSS = tax on barème + 0.5 point − tax on barème; exempt for wage/pension-only income ≤ 5,000. -/
def cssTicks (ni : Int) (wageOnly : Bool) : Int :=
  if wageOnly && ni ≤ 5000 then 0
  else pos (schedCss.ticks (pos ni) - sched.ticks (pos ni))

def css (ni : Int) (wageOnly : Bool) : Int := cssTicks ni wageOnly / BP

/-- Art. 26 I: net salary (no CNSS deducted: not modelled) less 10 % professional expenses capped at 2,000. -/
def netSalary (w : Int) : Int := pos w - min 2000 (pos w / 10)

/-- CNSS employee9.18% plus employee unemployment-fund fee0.5% from1January2025
(Loi2024-48 arts.17(2),84(1)); both compulsory social deductions under IRPP art.26I.
Whole dinars, rounded down; the employer17.07% is reported separately. -/
def cnssEmpBp : Int := 918 + 50
def cnssEmp (w : Int) : Int := divR .down (pos w * cnssEmpBp) 10000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 1707 + cnssEmpBp = 2675 ∧ cnssEmp 20000 = 1936

/-- Art. 26 II: pensions less 25 %. -/
def netPension (p : Int) : Int := pos p - pos p / 4

/-- Art. 28 II: rents less 25 %. -/
def netRent (r : Int) : Int := pos r - pos r / 4

/-- Art. 8, 3rd paragraph: the global income « tient compte du déficit constaté dans l'une des catégories du revenu
dégagé par une comptabilité conforme »: a negative `rentalIncome` is the property deficit of real accounts and is set
against the other income; a positive one is the gross rent, less 25 % (art. 28 II). -/
def rentPart (r : Int) : Int := if r < 0 then r else netRent r

/-- Art. 44 II: for commercial and non-commercial activities the annual tax « ne peut être inférieur ... à un minimum
d'impôt égal à 0,2% du chiffre d'affaires ou des recettes brutes avec un minimum égal à 300 dinars, exigible même en
cas de non réalisation d'un chiffre d'affaires » (the 0,1 % / 200 dinars class and fully deducted income not read). -/
def minTax (selfEmployment turnover : Int) : Int :=
  if selfEmployment != 0 || turnover > 0 then max 300 (divR .down (pos turnover * 20) 10000) else 0

/-- Art. 40 I-II: chef de famille 300 + supplementary 100 for each of the first four children under 20.
Art. 40 II grants the child deduction exclusively to a chef de famille (art. 5). -/
def familyDeduction (isChef : Bool) (kidsUnder20 : Nat) : Int :=
  if isChef then 300 + 100 * (min kidsUnder20 4 : Nat) else 0

structure PersonResult where
  net : Int
  tax : Int
  css : Int
  cssNumerator : Int

/-- Code IRPP-IS arts. 26, 28 II, 34, 35, 39 I, 44 I, 52-I-c, 52-II-1, 54 I:
resident individuals' interest (revenus de capitaux mobiliers) is part of global taxable income on the art. 44 I
barème (+ 0.5 % CSS, not wage/pension-only); the 20 % art. 52-I-c withholding is creditable/refundable (art. 54 I)
and final only for non-residents (art. 52-II-1). -/
def person (a : Adult) (rent : Int) (fam : Int) (cn : Int := 0) (interest : Int := 0) (floor : Int := 0) : PersonResult :=
  let gross := netSalary (pos a.wages - cn) + netPension a.pension + a.selfEmployment + rentPart rent + pos interest
  let ni := pos (gross - fam)
  let wageOnly := a.selfEmployment == 0 && rent == 0 && interest == 0
  { net := ni, tax := max (taxOn ni) floor, css := css ni wageOnly, cssNumerator := cssTicks ni wageOnly }

def out (c : HouseholdLine) : Out :=
  let kids := c.childrenUnder 20
  let a1 := c.adult1
  let rent := c.rentalIncome
  let intr := c.interest
  -- Code IRPP arts. 5, 40 (official DGI July 2025; unchanged by LF 2026 Loi 2025-17): a divorced parent with custody
  -- is a family head. This declared fact retains the deduction on the first adult,
  -- including when another unmarried adult has income and the parent has none.
  let declaredCustody := (c.year == 2025 || c.year == 2026) && !c.married && kids > 0 &&
    (c.bool? "tnFirstAdultDivorcedWithCustody").getD false
  -- art. 5: the husband (first adult) is chef de famille unless he has no income
  let a1Chef := if declaredCustody then true else match c.adult2? with
    | some a2 => !(a1.wages + a1.pension + a1.selfEmployment == 0 && a2.wages + a2.pension + a2.selfEmployment > 0)
    | none => true
  -- Code IRPP arts. 5, 40 I-II: a spouse (art. 5) or an unmarried parent with dependent children under 20
  -- (divorced with custody, widowed, adopter) is chef de famille (300 + 100 x up to 4 children), regardless of
  -- whether another unmarried adult shares the dwelling; a single/unmarried person without children is not.
  let chefDed := familyDeduction (c.married || kids > 0) kids
  let w5 := (c.bool? "w5Contrib").getD true
  let cnOf (a : Adult) : Int := if w5 then cnssEmp a.wages else 0
  -- Single adult takes full household rental and interest income; two-adult households split half1/half2.
  -- Rent records that name their recipient (`tnRentOfPerson0` / `tnRentOfPerson1`, set from `incomes[]` by the global
  -- layer) go to that adult (art. 5: each spouse is taxed on his or her own income); the rest is halved as before.
  let r0 := (c.int? "tnRentOfPerson0").getD 0
  let r1 := (c.int? "tnRentOfPerson1").getD 0
  let rest := rent - r0 - r1
  -- Art. 39 I 2: premiums of life-insurance, capitalisation and collective retirement contracts (8 years), up to
  -- 100,000 dinars a year, deducted from the first adult's (the subscriber's) net income; art. 12 bis minimum not read.
  let prem := min 100000 (pos c.pensionContributions)
  let raws := (TaxKernel.K.«adults».arr c.raw).toList
  let floorOf (a : Adult) (i : Nat) : Int := minTax a.selfEmployment (TaxKernel.K.«businessRevenue».int (raws.getD i Lean.Json.null))
  -- Art. 36: foreign-source income not taxed in the country of origin ("autres revenus"), from 2026 lines.
  let fo (k : String) : Int := if c.year >= 2026 then pos ((c.int? k).getD 0) else 0
  let fo0 := fo "tnForeignOtherOfPerson0"
  let fo1 := fo "tnForeignOtherOfPerson1"
  let rs := match c.adult2? with
    | some a2 =>
      [person a1 (half1 rest + r0) ((if a1Chef then chefDed else 0) + prem) (cnOf a1) (half1 intr + fo0) (floorOf a1 0),
       person a2 (half2 rest + r1) (if a1Chef then 0 else chefDed) (cnOf a2) (half2 intr + fo1) (floorOf a2 1)]
    | none =>
      [person a1 rent ((if a1Chef then chefDed else 0) + prem) (cnOf a1) (intr + fo0 + fo1) (floorOf a1 0)]
  let it := sumInts (rs.map (·.tax))
  -- LF 2018 art. 53, DL 2022-79 art. 22, LF 2026 (Loi 2025-17) art. 87(2), DGI NC 1/2018 ex. 8 & NC 1/2026:
  -- 0.5 % CSS extended through 2026; retain each person's fractional annual charge until whole-dinar output conversion.
  let cs := if c.year == 2025 || c.year == 2026 then sumInts (rs.map (·.cssNumerator)) / BP
    else sumInts (rs.map (·.css))
  let es := sumInts (c.adults.map cnOf)
  Out.make c "TN" "TND" it (surtaxes := [("contributionSocialeSolidarite", cs)]) (employeeSocial := es)
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.net))), Out.dStr "cssSource" "LF 2026 art. 87(2), DGI NC 1/2026"])
    (unsupported := [if w5 then "CNSS employee9.18% from the fund page plus employee unemployment-fund fee0.5% (Loi2024-48 arts.17(2),84(1)), total9.68%, deducted under IRPP art.26I; base social-rate decrees not read" else "CNSS employee contributions not modelled and not deducted (art. 26 I)",
      "art. 38(7)-(9),(12),(15) and art. 39 II-II bis interest exemptions/deductions (housing/study savings, FX deposits, special savings 6,000 / bonds 10,000) not distinguished",
      "art. 39 I 2 premiums (life insurance, capitalisation, collective retirement, 8 years) deducted from pensionContributions up to 100,000; other art. 39 deductions (housing-loan interest, savings, LF 2026 art. 38 qualifying cash donations) not claimed"] ++
      (if c.capitalGains != 0 then ["capitalGains: NOT ASSESSED: the rate depends on the asset and the dates (arts. 27, 33, 38(17), 44 III: listed shares 10 % or exempt, other shares 15 % or 10 %, property 15 % or 10 %); state the sale as a disposals record"] else []) ++
      (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: art. 44 II minimum tax applied (0,2 % of businessRevenue, at least 300 dinars); new projects and the 0,1 % class not told apart"] else []) ++ [
      "children's own income, students (1,000) and disabled children (2,000) deductions not modelled"])

def country : Country :=
  { code := "TN", name := "Tunisia (Code de l'IRPP, barème LF 2025)", currency := "TND", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The barème's printed "taux effectif à la limite supérieure" (LF 2025 art. 36): 10,000 → 7.50 %,
   20,000 → 16.25 %, 30,000 → 20.83 %, 40,000 → 23.88 % (23.875), 50,000 → 26.30 %, 70,000 → 29.64 % (29.643). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOn 10000 = 750 ∧ taxOn 20000 = 3250 ∧ taxOn 30000 = 6250 ∧ taxOn 40000 = 9550
#guard taxOn 50000 = 13150 ∧ taxOn 70000 = 20750
/- CSS: half a point on every band = 0.5 % of the income; exempt at 5,000 for a wage earner, 25 dinars just above. -/
#guard css 5000 true = 0 ∧ css 5001 true = 25 ∧ css 5000 false = 25
-- Single adult gets 100 % of rental income (art. 28 II: 25 % abatement -> 30,000 taxable on 40,000 gross rent)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "t", year := 2025, adults := [{}], rentalIncome := 40000 }).incomeTax = 6250
-- Resident interest taxed on art. 44 I barème + 0.5 % CSS (not wageOnly); 2025 & 2026 match
#guard (out { id := "t", year := 2025, adults := [{}], interest := 20000 }).incomeTax = 3250
#guard (out { id := "t", year := 2026, adults := [{}], interest := 3000 }).incomeTax = 0
#guard ((out { id := "t", year := 2026, adults := [{}], interest := 3000 }).surtaxes.lookup "contributionSocialeSolidarite") = some 15
-- Art. 5 & art. 40 I-II: unmarried two-adult household with a child under 20 -> chef de famille (300 + 100 = 400) on 2025 & 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "t", year := 2025, adults := [{ wages := 20000 }, { wages := 15000 }], married := false, children := [{ age := 10 }] }).incomeTax = 3512
#guard (out { id := "t", year := 2026, adults := [{ wages := 20000 }, { wages := 15000 }], married := false, children := [{ age := 10 }] }).incomeTax = 3512

-- O3C literal pins: begin
-- provenance: statute (Code IRPP/IS art. 44 I barème LF 2025, same bands as TnGlobal.Residence.bareme; 70010 → 20754, 72012 → 21554, 50005 → 13151 by hand)
#guard taxOn 70010 = 20754 ∧ taxOn 72012 = 21554 ∧ taxOn 50005 = 13151
-- provenance: statute (contribution sociale solidaire 0,5 % of taxable income, in ticks of 1/10000 dinar: 0,5 % × 72012 × 10000 = 3600600; 50005 → 2500250; 20023 → 1001150)
#guard cssTicks 72012 false = 3600600 ∧ cssTicks 50005 false = 2500250 ∧ cssTicks 20023 false = 1001150
-- provenance: statute (Code IRPP/IS art. 44 II: minimum 0,2 % of turnover, « 300 dinars » floor: 0,2 % × 234567 = 469,1 → 469; 100000 → 200 < 300 → 300; 1234567 → 2469)
#guard minTax 1 234567 = 469 ∧ minTax 1 100000 = 300 ∧ minTax 1 1234567 = 2469
-- O3C literal pins: end

end TnTax

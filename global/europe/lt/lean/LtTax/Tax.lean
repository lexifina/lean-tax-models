import LtTax.Npd

/-!
# Lithuania: one resident's income tax (GPM) and contributions, and the household

Individual taxation (no joint return in the GPMĮ). Everything in cents; the output is rounded half-up to euros.

Order of the statute (16 str. 1 d.): exempt income (17 str.) → business-certificate income (not modelled) →
individual-activity deductions (the contract's `selfEmployment` is already the taxable profit) → NPD (20 str.,
employment-related income only: 1 d. "taikomas tik su darbo santykiais ... susijusioms pajamoms") → the resident's
expenses (21 str.) → rates (6 str.) → the individual-activity credit (18² str.).
-/

namespace LtTax
open TaxKernel

/-- One person's income for the year (cents). -/
structure PIn where
  wages : Int := 0
  /-- individual-activity taxable income (individuali veikla, 10 str., after 18 str. deductions) -/
  ia : Int := 0
  interest : Int := 0
  dividends : Int := 0
  gains : Int := 0
  rent : Int := 0
  /-- 21 str. 1 d. 1, 2, 2¹ p. expenses claimed (life insurance, III-pillar pension) -/
  ded : Int := 0
  pillar2 : Bool := false
  /-- optional: the 12 monthly wages (cents) for the withholding path (20 str. 2, 8 d.); empty = equal months -/
  months : List Int := []
  /-- insured by the state under SDĮ (No. I-1343) 6 str. 4 d. (minor < 18, pensioner, or qualifying parent) -/
  stateInsured : Bool := false

structure POut where
  gmp : Int
  npd : Int
  ded : Int
  empTaxable : Int
  empTax : Int
  iaGross : Int
  iaCredit : Int
  iaTax : Int
  otherTaxable : Int
  otherTax : Int
  divTax : Int
  gpm : Int
  npdMonthly : Int
  withheldEmp : Int
  social : Int
  iaSocial : Int

/-- 18² str. 2-4 d.: credit = income × 0,1 up to 20 000 €; above, "× (0,1 – 2/300 000 × (... – 20 000))", "Jeigu
... kreditas yra neigiamas, laikoma, kad jis lygus 0". In cents this is s × (3 500 000 – s) / 15 000 000. -/
def iaCredit (s : Int) : Int :=
  if s ≤ 0 then 0
  else if s ≤ 2000000 then divR .halfUp s 10
  else pos (divR .halfUp (s * (3500000 - s)) 15000000)

/-- 15 % of the individual-activity income minus the credit (18² str. 1 d., 2022-2025). -/
def iaTax (s : Int) : Int := pos (divR .halfUp (rate15 * pos s) BP - iaCredit s)

/-- GPMĮ 18² str. as amended by XV-343 (2025-06-26) and XV-681 (2025-12-16), in force 2026-01-01 (VMI "Nuolatinių
Lietuvos gyventojų pajamų apmokestinimo tvarka nuo 2026-01-01", p. 13, `ia_vmi_gpm_2026.pdf`): for annual taxable
individual-activity income ≤ 20 000 €, "GPM kreditas = metinės individualios veiklos apmokestinamosios pajamos x 0,15";
for 20 000 € < s ≤ 42 500 €, "x (0,15 - 2/300000 x (... - 20000))" (= s × (4 250 000 – s) / 15 000 000 in cents);
above 42 500 €, 0. -/
def iaCredit26 (s : Int) : Int :=
  if s ≤ 0 || s > 4250000 then 0
  else if s ≤ 2000000 then divR .halfUp (15 * s) 100
  else pos (divR .halfUp (s * (4250000 - s)) 15000000)

/-- Taxable interest, gains and rent (17 str. 1 d. 20 and 30 p. exemptions; rent fully taxable). -/
def otherTaxable (p : PIn) : Int := pos (p.interest - interestExempt) + pos (p.gains - gainExempt) + pos p.rent

/-- GMP, 20 str. 7 d.: "gyventojo mokestinio laikotarpio apmokestinamųjų pajamų ... sumai", except 5 %-rate income,
business-certificate income and some insurance/pension payouts, "neatėmus ... 21 straipsnyje nurodytų išlaidų ir ...
MNPD". So individual activity, dividends and other income all reduce the annual NPD on wages. -/
def gmpOf (p : PIn) : Int := pos p.wages + pos p.ia + pos p.dividends + otherTaxable p

/-- Employee contributions (Sodra): VSD 12.52 % to 60 VDU, PSD 6.98 %, optional II pillar 3 %. -/
def employeeSocial (yp : YP) (p : PIn) : Int :=
  (vsd yp).amount (pos p.wages) + psd.amount (pos p.wages) + (if p.pillar2 then pillar2.amount (pos p.wages) else 0)

/-- Individual-activity and independent PSD contributions:
- Individual activity (SDĮ No. I-1343 17 str. 5 d., VMI `ia_vmi_gpm_2026.pdf` pp. 13, 15-16): 90 % base capped at
  43 VDU for both VSD (12.52 %) and PSD (6.98 %); monthly PSD floor of 6.98 % × MMA applies unless insured via
  employment (17 str. 1 d.) or by the state (6 str. 4 d.).
- Independent PSD from 2026 (SDĮ No. I-1343 17 str. 9 d.; EC DG EMPL `ec_ssr_lithuania_lt.pdf` pp. 15-16:
  "Jei nepatenkate nė į vieną iš šių grupių, turite draustis privalomuoju sveikatos draudimu savarankiškai";
  VMI `ia_vmi_gpm_2026.pdf` pp. 15-16): residents not insured via employment (wages > 0) and not state-insured
  under 6 str. 4 d. pay 6.98 % × MMA monthly even when individual-activity income is 0. Guarded by `yp.year ≥ 2026`
  so 2022-2025 outputs are unchanged. -/
def iaSocial (yp : YP) (p : PIn) : Int :=
  if yp.year ≥ 2026 then
    let hmin := if p.wages ≤ 0 && !p.stateInsured then 12 * divR .halfUp (psdRate * yp.mma) BP else 0
    if p.ia ≤ 0 then hmin else
    let base := min (divR .halfUp (iaBasePct * p.ia) 100) (iaCeilingVdu * yp.vdu)
    let v := divR .halfUp (vsdRate * base) BP
    let h := divR .halfUp (psdRate * base) BP
    v + max h hmin
  else
    if p.ia ≤ 0 then 0 else
    let base := min (divR .halfUp (iaBasePct * p.ia) 100) (iaCeilingVdu * yp.vdu)
    let v := divR .halfUp (vsdRate * base) BP
    let h := divR .halfUp (psdRate * base) BP
    let hmin := if p.wages ≤ 0 then 12 * divR .halfUp (psdRate * yp.mma) BP else 0
    v + max h hmin

def person (yp : YP) (p : PIn) : POut :=
  let other := otherTaxable p
  let gmp := gmpOf p
  let npd := min (mnpd yp gmp) (pos p.wages)
  let empAfter := pos p.wages - npd
  -- 21 str. 3 d.: 25 % of the income taxed at 6 str. 1, 1¹, 1² d. rates after 16 str. 1 d. 1-5 p. (dividends excluded,
  -- [EM] "No deductions can be made to the income from distributed profit"), and 1 500 € for items 1, 2, 2¹.
  let ded := min (min (pos p.ded) dedCap) (min (dedPct * (empAfter + pos p.ia + other) / 100) empAfter)
  let empTaxable := empAfter - ded
  let divTax := divR .halfUp (rate15 * pos p.dividends) BP
  let (empTax, iaG, iaT, otherTax) :=
    if yp.year ≥ 2026 then
      -- GPMĮ 6 str. 1 d., 18² str. from 2026-01-01 (XV-343 / XV-680 / XV-681; VMI `ia_vmi_pakeitimai_2026.pdf` slides
      -- 4-6, 14-16): non-employment income ≤ 12 VDU is taxed at 15 % inside the 36-VDU band; employment, individual
      -- activity and non-employment income > 12 VDU share the 20 / 25 / 32 % bands at 36 and 60 VDU; IA ≤ 42 500 €
      -- receives `iaCredit26`.
      let otherLow := min other (12 * yp.vdu)
      let t0 := yp.emp.tax Rule.unitHalfUp otherLow
      let t1 := yp.emp.tax Rule.unitHalfUp (otherLow + empTaxable)
      let t2 := yp.emp.tax Rule.unitHalfUp (otherLow + empTaxable + pos p.ia)
      let t3 := yp.emp.tax Rule.unitHalfUp (otherLow + empTaxable + pos p.ia + (other - otherLow))
      let eT := t1 - t0
      let iG := t2 - t1
      let iC := min iG (iaCredit26 p.ia)
      let oT := divR .halfUp (rate15 * otherLow) BP + (t3 - t2)
      (eT, iG, iG - iC, oT)
    else
      let eT := yp.emp.tax Rule.unitHalfUp empTaxable
      let iG := divR .halfUp (rate15 * pos p.ia) BP
      let iT := iaTax p.ia
      let oT := (otherSched yp.vdu).tax Rule.unitHalfUp other
      (eT, iG, iT, oT)
  -- monthly withholding (20 str. 2 d.): the employer applies the monthly NPD to each month's wages (equal months
  -- unless `months` is given); progressive bands apply once the cumulative amount passes the VDU thresholds (6 str.)
  let m := pos p.wages / 12
  let npdM := if p.months.length = 12 then sumInts (p.months.map fun w => min (npdMonth yp (pos w)) (pos w))
    else 12 * min (npdMonth yp m) m
  let withheld := yp.emp.tax Rule.unitHalfUp (pos p.wages - npdM)
  { gmp, npd, ded, empTaxable, empTax, iaGross := iaG, iaCredit := iaG - iaT, iaTax := iaT,
    otherTaxable := other, otherTax, divTax, gpm := empTax + iaT + otherTax + divTax,
    npdMonthly := npdM, withheldEmp := withheld, social := employeeSocial yp p, iaSocial := iaSocial yp p }

/-! ## Household -/

def cents (x : Int) : Int := 100 * x
def euros (x : Int) : Int := divR .halfUp x 100

/-- Split the household's investment income and deductions between the adults (contract: equal halves). -/
def persons (c : HouseholdLine) : List PIn :=
  let p2 := c.bool? "pillar2" |>.getD false
  let monthsOf (k : String) : List Int :=
    let l := (arrField c.raw k).toList.filterMap fun j => match j.getNum? with
      | .ok n => some (cents (numToInt n)) | .error _ => none
    if l.length = 12 then l else []
  -- SDĮ (No. I-1343) 6 str. 4 d. state-insured groups observable in `HouseholdLine`:
  -- (1) pension recipients (`pension > 0`), (3) persons under 18 (`age < 18`), and
  -- (7) one parent raising a child under 8 or raising two or more minor children (`age < 18`).
  let hasParentCredit : Bool := c.children.any (fun ch => decide (ch.age < 8)) || decide (c.childrenUnder 18 ≥ 2)
  let indivInsured (a : Adult) : Bool := decide (a.age < 18) || decide (a.pension > 0)
  let mk (a : Adult) (f : Int → Int) (ms : List Int) (si : Bool) : PIn :=
    { wages := if ms.length = 12 then sumInts ms else cents a.wages, months := ms, ia := cents a.selfEmployment, interest := f (cents c.interest),
      dividends := f (cents c.dividends), gains := f (cents c.capitalGains), rent := f (cents c.rentalIncome),
      ded := f (cents c.pensionContributions), pillar2 := p2, stateInsured := si }
  match c.adults with
  | [a] => [mk a id (monthsOf "monthlyWages1") (indivInsured a || hasParentCredit)]
  | a :: b :: _ =>
    let msA := monthsOf "monthlyWages1"
    let msB := monthsOf "monthlyWages2"
    let wA := if msA.length = 12 then sumInts msA else cents a.wages
    let wB := if msB.length = 12 then sumInts msB else cents b.wages
    let indA := indivInsured a
    let indB := indivInsured b
    let needA := decide (wA ≤ 0) && !indA
    let needB := decide (wB ≤ 0) && !indB
    let parA := hasParentCredit && needA && (!needB || decide (a.selfEmployment ≤ b.selfEmployment))
    let parB := hasParentCredit && needB && !parA
    [mk a half1 msA (indA || parA), mk b half2 msB (indB || parB)]
  | [] => []

/-- Child benefits (Išmokų vaikams įstatymas): universal 1.75 BSI per child; additional 1.03 BSI per child for 3+
children, or for 1-2 children when net income per family member is at most 2 VRP a month ([EM] §2.6.3-2.6.4). -/
structure CB where
  universal : Int
  additional : Int
  eligible : Bool

def childBenefit (yp : YP) (kids members netAnnual : Int) : CB :=
  if kids ≤ 0 then ⟨0, 0, false⟩ else
  let u := yp.segs.foldl (fun acc s => acc + s.months * kids * divR .halfUp (cbUniversal * s.bsi) 100) 0
  let ok (s : Seg) : Bool := kids ≥ 3 || decide (netAnnual ≤ 12 * cbVrpMult * s.vrp * members)
  let a := yp.segs.foldl (fun acc s => acc + (if ok s then s.months * kids * divR .halfUp (cbAdditional * s.bsi) 100
    else 0)) 0
  ⟨u, a, yp.segs.any ok⟩

/-- Piniginės socialinės paramos nepasiturintiems gyventojams įstatymas (IX-1675) 17 str. 1 d. work-income disregard
percentage for the additional child benefit income test (Išmokų vaikams įstatymas I-621 6 str. 2 d.; [EM] §2.6.4.4,
§2.6.11.5 Table 2.8, in force 2022-2026): 20 % without children; 25 % / 30 % for cohabiting or married parents raising
1-2 / 3+ children; 35 % / 40 % for a lone parent raising 1-2 / 3+ children. -/
def cbWorkDisregardPct (adults : Nat) (kids : Int) : Int :=
  if kids ≤ 0 then 20
  else if adults ≥ 2 then (if kids ≤ 2 then 25 else 30)
  else (if kids ≤ 2 then 35 else 40)

/-- The whole household in cents: (GPM, contributions, benefits, persons). -/
def household (yp : YP) (c : HouseholdLine) : Int × Int × CB × List POut :=
  let ps := (persons c).map (person yp)
  let gpm := sumInts (ps.map (·.gpm))
  let soc := sumInts (ps.map fun p => p.social + p.iaSocial)
  let gross := cents (c.adults.foldl (fun a x => a + x.wages + x.selfEmployment + x.pension) 0
    + c.interest + c.dividends + c.capitalGains + c.rentalIncome)
  let workGross := cents (c.adults.foldl (fun a x => a + pos x.wages + pos x.selfEmployment) 0)
  let workTax := sumInts (ps.map fun p => p.empTax + p.iaTax)
  let netWork := pos (workGross - workTax - soc)
  let kids : Int := c.childrenUnder 18
  let disregard := divR .halfUp (cbWorkDisregardPct c.adults.length kids * netWork) 100
  let cb := childBenefit yp kids (c.adults.length + kids) (gross - gpm - soc - disregard)
  (gpm, soc, cb, ps)

/-- Net household income in cents (gross − GPM − contributions + benefits), for the theorems. -/
def netCents (yp : YP) (c : HouseholdLine) : Int :=
  let (gpm, soc, cb, _) := household yp c
  let gross := cents (c.adults.foldl (fun a x => a + x.wages + x.selfEmployment + x.pension) 0
    + c.interest + c.dividends + c.capitalGains + c.rentalIncome)
  gross - gpm - soc + cb.universal + cb.additional

/-- The output for a given year record (`out` uses the statute's `yearParams`; `--euromod` the 30-June one). -/
def outWith (yp : YP) (c : HouseholdLine) : Out :=
  let (gpm, soc, cb, ps) := household yp c
  let s (f : POut → Int) := euros (sumInts (ps.map f))
  Out.make c "LT" "EUR" (euros gpm) (employeeSocial := euros soc) (benefits := euros (cb.universal + cb.additional))
    (detail := [Out.d "year" yp.year, Out.d "taxableIncome" (s (·.empTaxable)), Out.d "taxBeforeCredits" (euros gpm),
      Out.d "gmp" (s (·.gmp)), Out.d "npdAnnual" (s (·.npd)), Out.d "npdMonthlyTotal" (s (·.npdMonthly)),
      Out.d "deductions21" (s (·.ded)), Out.d "employmentTax" (s (·.empTax)),
      Out.d "withheldEmployment" (s (·.withheldEmp)),
      Out.d "annualSettlement" (s (fun p => p.empTax - p.withheldEmp)),
      Out.d "individualActivityTax" (s (·.iaTax)), Out.d "individualActivityCredit" (s (·.iaCredit)),
      Out.d "otherIncomeTax" (s (·.otherTax)), Out.d "dividendTax" (s (·.divTax)),
      Out.d "employeeContributions" (s (·.social)), Out.d "selfEmployedContributions" (s (·.iaSocial)),
      Out.d "childBenefitUniversal" (euros cb.universal), Out.d "childBenefitAdditional" (euros cb.additional),
      Out.dStr "note" "GPMĮ 2025 (2022-2024 and 2026 by year); cents internally; individual taxation"])
    (unsupported := ["disability NPD (GPMĮ 20 str. 6 d.)", "verslo liudijimas fixed tax (6 str. 3-5 d.)",
      "pensions treated as exempt state social insurance pensions (17 str.)",
      "21 str. expenses: only the household pensionContributions (III pillar / life insurance), split equally",
      "additional child benefit for a disabled child; children 18-22 in education",
      "2026: agricultural individual-activity 15/20 % schedule (GPMĮ 6 str. 9 d.) not separated from general individual activity",
      "2026: SDĮ 6 str. 4 d. state-insured groups beyond minors (<18), pensioners (pension > 0) and qualifying parents (child <8 or 2+ under 18) — e.g. registered unemployed, full-time students, disabled without pension — are not in Canon"])

def out (c : HouseholdLine) : Out := outWith (yearParams c.year) c

/-- Round 15, `--euromod` only: EUROMOD's legislative parameters are those in force on 30 June of the policy year
(tests/convention_policy.json `euromod_convention_mode`; EUROMOD "Nowcasting prices" note Feb 2025, 1.3-1.4). The
country report LT keeps the full-year adjustment off in the baseline (CR LT, extensions: "full-year adjustments (FYA).
... are switched OFF in the baseline model") and prints the levels "effective on 30th June" (Table 1.2: BSI 46 €, VRP
147 € in 2022 from 1 June). So the segment in force on 30 June applies to all twelve months: 2022 BSI 46 € and VRP
147 € (Vyriausybės nutarimai, as the model's `y2022` segments); one-segment years are unchanged. -/
def june30Segs : List Seg → Nat → List Seg
  | [], _ => []
  | s :: rest, before =>
    if 6 ≤ before + s.months.toNat then [⟨12, s.bsi, s.vrp⟩] else june30Segs rest (before + s.months.toNat)

def yearParamsJune30 (y : Nat) : YP :=
  let q := yearParams y
  match q.segs with
  | [] => q
  | [_] => q
  | ss => { q with segs := june30Segs ss 0 }

def country : Country :=
  { code := "LT", name := "Lithuania", currency := "EUR", year := "2025", compute := out }

end LtTax

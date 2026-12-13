import TaxKernel.World
import KzTax.OwnSocial
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Kazakhstan: individual income tax (Tax Code K1700000120, in force until 2025-12-31) with the mandatory pension
contribution (OPV) and the employee's medical-insurance contribution (VOSMS), tax year 2025

adilet.zan.kz serves a script page and its API needs credentials (not used); the texts were read from the Internet
Archive's copies of the official adilet pages (files in `kz/law/`, sha256 in PROGRESS):
* Tax Code, adilet K1700000120 as archived 2025-06-11: art. 320(1) "Доходы налогоплательщика облагаются налогом по
  ставке 10 процентов"; art. 342(1) deductions in this order: OPV, VOSMS contributions, standard deductions, the
  large-family deduction; art. 342(3) cap 564 MRP for the large-family and other deductions; note to art. 342: the MRP
  is that of the budget law in force on 1 January; art. 346(1)(1) "14-кратный размер месячного расчетного показателя
  ... за каждый календарный месяц", at most 168 MRP a year; art. 347(1)(1) large family (4+ minors on 1 January):
  "23-кратном размере ... за каждый месяц" for one parent, at most 282 MRP; art. 341(1)(2) bank-deposit interest,
  (1)(8) dividends from a resident within 30 000 MRP a year, (1)(27) age pensions excluded from income.
* Law Z2400000141 on the republican budget 2025-2027 (archived 2025-04-19), art. 9: "минимальный размер заработной
  платы – 85 000 тенге"; "месячный расчетный показатель – 3 932 тенге".
* Social Code K2300000224 (archived 2025-04-30), art. 249(1)(1): OPV "в размере 10 процентов от ежемесячного дохода",
  monthly income taken "не должен превышать 50-кратный минимальный размер заработной платы".
* Law Z1500000405 on mandatory social medical insurance (archived 2025-07-04), art. 28(1): employee contributions "с
  1 января 2021 года – 2 процентов"; art. 28(3) monthly income for contributions at most "10-кратный минимальный размер
  заработной платы".
Unit: individual.
-/

namespace KzTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def mrp : Int := 3932         -- budget law Z2400000141 art. 9(4)
def mzp : Int := 85000        -- art. 9(1)
def rate : Int := 1000        -- Tax Code art. 320(1)
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def opvRate : Int := 1000     -- Social Code art. 249(1)(1)
def opvCapYear : Int := 12 * 50 * mzp
def vosmsRate : Int := 200    -- Law on OSMS art. 28(1)
def vosmsCapYear : Int := 12 * 10 * mzp
/-- art. 346(1)(1): 14 MRP a month, at most 168 MRP a year. -/
def stdYear : Int := min (12 * 14 * mrp) (168 * mrp)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stdYear = 660576
/-- art. 347(1)(1): 23 MRP a month to one parent, at most 282 MRP; art. 342(3) overall cap 564 MRP. -/
def largeFamilyYear : Int := min (12 * 23 * mrp) (282 * mrp)
/-- art. 341(1)(8): dividends from a resident within 30 000 MRP a year are excluded. -/
def divExempt : Int := 30000 * mrp

/-- Monotonicity fix 2026-11-21 (global/monoscan): the standard deduction no longer depends on having wages.
Art. 342(1) gives the deductions to the individual ("Физическое лицо имеет право на применение следующих видов
налоговых вычетов"); art. 342(2)(1)-(2) applies them at the tax agent or "самостоятельно при неприменении у налогового
агента"; art. 636(2) builds the year's taxable income as income taxed by the individual + "налогооблагаемый доход
индивидуального предпринимателя" + income taxed at source, "минус налоговые вычеты, указанные в пункте 1 статьи 342".
So the 14 MRP a month (art. 346(1)(1), at most 168 MRP) is set once against the person's wages and IP income together,
in the order of art. 342(5) (OPV, VOSMS, standard, large family). Before, the first tenge of wages brought the whole
660 576 and a person with IP income only got none. -/
def adultRow (a : Adult) (large : Bool) (ownMedical : Int := 0) (ownPension : Int := 0) (rawAdult : Lean.Json := .null) (retirementRules : Bool := true) : Int × Int × Int :=
  let w := pos a.wages
  -- Social Code art.248(3)(1): persons at art.207(1) retirement age are exempt.
  let opv := if !retirementRules || OwnSocial.retirementAge? a rawAdult == some false then
    pct opvRate (min w opvCapYear) else 0
  -- OSMS arts.26(1)(7),28(7)(1): “получатели пенсионных выплат”.
  let vosms := if retirementRules && a.pension > 0 then 0 else pct vosmsRate (min w vosmsCapYear)
  let lf := if large then largeFamilyYear else 0
  -- TC2025 arts.356(1),(1-1),357(1): “уменьшается на 90 процентов”,
  -- accrued employee income at most “25-кратный размер” MRP3,932/month.
  -- Existing annual salary convention: twelve equal months; entrepreneur income is separate.
  let wageBase := pos (w - opv - vosms - ownMedical - stdYear - lf)
  let wageReduction := if w > 0 && w <= 12 * 25 * mrp then pct 9000 wageBase else 0
  -- TC2017art.342(1)(1),(2)(2): self-assessed OPV deduction when not applied at the agent.
  let base := pos (w + pos a.selfEmployment - opv - vosms - ownMedical - ownPension - stdYear - lf - wageReduction)
  -- TC2017 arts.353(1),357(1): “налоговым периодом ... является календарный месяц”.
  -- Apply the existing whole-tenge rounding per source-tax period, then sum twelve equal months.
  -- Self-assessed entrepreneur income retains its annual computation.
  let tax := if pos a.selfEmployment == 0 then
    12 * sched.tax Rule.unitHalfUp (base / 12)
    else sched.tax Rule.unitHalfUp base
  (tax, opv + vosms, base)

/-- SC248(3)(1), OSMS26(1)(7),28(7)(1): legacy profile with declared retirement facts.
Receipt activates the supported profile; SC207(1) age remains the OPV exemption test. -/
def retirementRulesFor (c : HouseholdLine) (a : Adult) (enabled : Bool) : Bool :=
  -- Social Code art. 248(3)(1) with art. 207(1): at 63 either sex has reached the age, so the exemption needs no further fact.
  enabled || a.pension > 0 || a.age >= 63 || TaxKernel.K.«kzPensionEmployerCategory».str c.raw "" == "retirementAge"

def out (c : HouseholdLine) (retirementRules : Bool := false) : Out :=
  let large := c.childrenUnder 18 ≥ 4
  let rows := (c.adults.zip (List.range c.adults.length)).map fun (a, i) => adultRow a (large && i = 0) (OwnSocial.medicalFor c a i) (OwnSocial.pensionFor c a i) (OwnSocial.adultRaw c i) (retirementRulesFor c a retirementRules)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2.1))
  let divTax := pct rate (pos (c.dividends - divExempt))
  let rentTax := pct rate (pos c.rentalIncome)
  let cgTax := pct rate (pos c.capitalGains)
  Out.make c "KZ" "KZT" (earnTax + divTax + rentTax + cgTax) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2.2))), Out.d "earningsTax" earnTax,
      Out.d "opvAndVosms" soc, Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "10 % (TC art. 320); base less OPV 10 % and VOSMS 2 % and 14 MRP a month (art. 342, 346); employee taxable income reduced 90 % at accrued pay <=25 MRP/month (art.356(1-1),357(1)); MRP 3 932, MZP 85 000 (budget law 2025 art. 9)"])
    (unsupported := (if c.adults.any (fun a => retirementRulesFor c a retirementRules) then OwnSocial.employeeNotes c else []) ++ OwnSocial.notes c ++ (if large then ["large-family deduction (art. 347) given to the first adult; the parents may split it 12+12 MRP"] else []) ++
      [(if retirementRules then "global/2.0: retirement-age OPV and pension-recipient medical exemptions modelled; twelve equal monthly salary payments, one employer" else "legacy salary contract: declared pension receipt or retirementAge category enables statutory age/medical exemptions; retirement wages without these profile facts unsupported; twelve equal monthly salary payments, one employer"),
       "self-employment taxed at 10 % on the given profit; ordinary IP medical payment deducted; special regimes not modelled; own pension requires independently declared contribution income",
       "interest assumed bank-deposit interest: excluded (art. 341(1)(2))",
       "pensions assumed age pensions: excluded (art. 341(1)(27))",
       "texts read from Internet Archive copies of adilet.zan.kz (the site serves scripts only)"])

def country : Country := { code := "KZ", name := "Kazakhstan (IIT + OPV + VOSMS)", currency := "KZT", year := "2025", compute := fun c => out c false }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- TC2017 arts.353(1),357(1), 300 000/month: annual base 2 507 424;
   monthly base 208 952, rounded monthly PIT 20 895, annual sum 250 740. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "k", adults := [{ wages := 3600000 }] }).incomeTax = 250740
/- IP income 1 020 000 alone: base 1 020 000 - 71 400 - 660 576 = 288 024, tax 28 802 (was 102 000 without the deduction);
   with wages 10 200: OPV 1 020, VOSMS 204, base 1 030 200 - 1 224 - 71 400 - 660 576 = 297 000, tax 29 700. -/
#guard (out { id := "k", adults := [{ selfEmployment := 1020000 }] }).incomeTax = 28802
#guard (out { id := "k", adults := [{ wages := 10200, selfEmployment := 1020000 }] }).incomeTax = 29700

end KzTax

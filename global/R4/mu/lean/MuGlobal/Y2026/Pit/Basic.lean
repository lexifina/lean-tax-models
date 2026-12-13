import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `MuTax/Basic.lean` by y2026/tools/pit_copy.py (namespace MuTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Mauritius: income tax, Fair Share Contribution and CSG social contribution, income year 1 July 2025 - 30 June 2026

Access tier A. Sources (Mauritius Revenue Authority, mra.mu/download/, fetched 2026-11-20, sha256 in `mu/law/SHA256SUMS`):
Income Tax Act 1995 consolidated up to Finance Act 2026 (ITAConsolidated.pdf; the endnotes print every earlier wording
with its effective income year), Finance (Miscellaneous Provisions) Act 2025, Act No. 18 of 2025 (Government Gazette
No. 66 of 9 August 2025), Finance Act 2026, Social Contribution and Social Benefits Act 2021 (Act 14 of 2021, as amended
to 14/26).
* Finance Act 2025 s. 26 (y): "in the First Schedule, by repealing Part I and replacing it by the following Part —
  First 500,000 rupees 0 per cent; Next 500,000 rupees 10 per cent; Remainder 20 per cent"; ITA endnote 1052: "FA 2025
  ... deemed to have come into operation in respect of the income year commencing on 1 July 2025"; FA 2026 replaced it
  (0/10/20/35 with "Next 11 million rupees 20") only from the income year commencing on 1 July 2026.
* ITA s. 16C (1)-(3) (Fair Share Contribution): "every individual whose Fair Share Contribution income threshold exceeds
  12 million rupees ... calculated at the rate of 15 per cent of the leviable income in excess of 12 million rupees ...
  payable with respect to income derived by the individual for the income year commencing on 1 July 2025"; s. 16B:
  threshold = net income + dividends from resident companies; leviable income = chargeable income + those dividends.
* ITA s. 27 (2), (5) and Third Schedule Part I para 1 (from FA 2023): deduction for dependents "One dependent 110,000;
  Two dependents 190,000; Three dependents 275,000; Four or more dependents 355,000"; s. 27 (4): where a person claims a
  dependent child "the spouse of that person shall not claim in that income year any deduction in respect of dependent
  child". (The model gives the children to the first adult; a spouse with net income of 110 000 or less is that
  adult's first dependent.)
* Second Schedule Part II Sub-Part B item 1: exempt "Dividends — (a) paid by a company resident in Mauritius".
* Social Contribution and Social Benefits Act 2021 s. 4 (1) (a)-(b) and First Schedule Part II "50,000 rupees": a
  participant earning "in a month, remuneration not exceeding" Rs 50 000 pays "1.5 per cent of that remuneration";
  above it "3 per cent of that remuneration" (whole remuneration: a notch).
W5 pattern A (2026-11-20): National Savings Fund employee contribution. **National Savings Fund Act 1995** (MRA
consolidation, amended to 18/25; `mu/law/w5/`) s. 5 (2): the employer of an employee referred to in item 2 (a) and (c)
of the First Schedule "shall, at the time of paying to the employee his basic wage or salary for any period, deduct
therefrom one per cent of the basic wage or salary"; s. 5 (3): where the remuneration "does not exceed 3,000 rupees"
in a month, no deduction is made and Government pays the employee's contribution; First Schedule: contributions
"rounded to the nearest rupee"; s. 2: "basic wage or salary" ... "shall not exceed the maximum basic wage or salary as
specified in the Fifth Schedule to the National Pensions Act"; **National Pensions Act 1976** (MRA consolidation,
amended to 14/26) Fifth Schedule (a): "in respect of a monthly pay period, the insurable wage or salary of the insured
person not exceeding 18,740 rupees" (last replaced by reg 3 of GN 268 of 2021 w.e.f. 1 July 2019; no later replacement
in the consolidation's notes). Not deductible: the ITA has no deduction for an employee's NSF contribution (s. 27D /
27DC refer to NSF contributions only for an employer of household employees or carers). Monthly: 1 % of min(wage,
18,740), nearest rupee, nil at or below 3,000; 12 equal months. `"w5Contrib": false` restores the pre-W5 model.
Unit: individual (s. 4; spouses separate). Rupees, rounded down.
-/

/- HH1: the historical18,740 ceiling cited above is superseded. MRA October2025 Guide to Employers p9 explicitly says from1July2025:28,570 monthly; its table subtitle says2024, a disclosed editorial conflict. Current MRA NPF/NSF page explicitly says from1July2026:29,710. The model labels2025/2026 as income years2025-26/2026-27. NSF Act s2 employee definition and Second Schedule require age18 to below65. This module uses 29,710. Sources: https://www.mra.mu/download/GuideToEmployersNPFNSF.pdf and https://www.mra.mu/index.php/employers/npf-nsf-contributions -/

namespace MuTax26
open TaxKernel

-- Y2026: First Schedule Part I as replaced by FA 2026 s. 7 (v) (income year 2026-27): 35 % above 12 million
def sched : Schedule := Schedule.ofList [(0, 0), (500000, 1000), (1000000, 2000), (12000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def fscThreshold : Int := 12000000
-- Y2026: s. 16C individual FSC ends with income year 2025-26 (FA 2026 s. 7 (b))
def fscRate : Int := 0

/-- Third Schedule Part I para 1: deduction by number of dependents. -/
def depDeduction (n : Nat) : Int :=
  match n with
  | 0 => 0 | 1 => 110000 | 2 => 190000 | 3 => 275000 | _ => 355000

/-- s. 4 (1) (a)-(b) SCSBA: monthly CSG employee contribution. -/
def csgMonthly (m : Int) : Int :=
  if m ≤ 50000 then divR .down (150 * pos m) BP else divR .down (300 * m) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard csgMonthly 50000 = 750 ∧ csgMonthly 50001 = 1500

/-- W5 pattern A: NSF Act s. 5 (2)-(3), First Schedule item 2 (c): 1 % of the basic wage, at most the NPA Fifth
Schedule, as administered by MRA: 29,710 a month for this income year; nil at or below 3,000 (Government pays), nearest rupee. NSF Act s. 2 covers ages 18 to below retirement age (65; Second Schedule). -/
def nsfMaxWage : Int := 29710
def nsfMonthly (m : Int) : Int :=
  if m ≤ 3000 then 0 else divR .halfUp (min m nsfMaxWage) 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nsfMonthly 3000 = 0 ∧ nsfMonthly 3001 = 30 ∧ nsfMonthly 18740 = 187 ∧ nsfMonthly 100000 = 297

def personTax (ti : Int) : Int := sched.tax Rule.unitDown (pos ti)

def fsc (net leviable : Int) : Int :=
  if net > fscThreshold then divR .down (fscRate * pos (leviable - fscThreshold)) BP else 0

def out (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  -- 2026-11-30: ITA 1995 s. 20 (1): a loss "in the production of gross income specified in section 10(1)(b), (c)
  -- and (d) ... (a) shall not be deducted from or set-off against his gross income specified in section 10(1)(a)"
  -- (emoluments, s. 10 (1) (a) (ii) pensions included) but (b) against other income of the year. A net loss of
  -- self-employment, rent and interest no longer lowers wages and pensions (income year 2026-27).
  /- ITA 1995 ss. 5 (1) (b), 5 (3) (a), 10 (1) (d): a resident's dividend from a company not resident in Mauritius is
  income « derived ... when it is received in Mauritius by him or on his behalf », taxed at the First Schedule scale;
  the exemption of the Second Schedule Part II Sub-Part B item 1 (a) is only for dividends « paid by a company resident
  in Mauritius ». `muForeignDividends` is set by the route from `incomes[]` dividend records with `foreign` = true and
  from `incomePayers.dividends.payerResident` = false (then the household `dividends` are all foreign). -/
  let fdiv : Int := pos ((c.int? "muForeignDividends").getD 0)
  let allForeign := (c.bool? "muDividendsAllForeign").getD false
  let nets := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    pos (a.wages + a.pension + pos (a.selfEmployment + share c.rentalIncome i + share c.interest i) + share fdiv i - share c.pensionContributions i)
  -- ITA 1995 s. 9 (1) (separate assessment of spouses), s. 27 (1) (resident in Mauritius required for Sub-part C
  -- reliefs), s. 27 (2), (4), (5) (a), (6), (7), Third Schedule Part I: either resident spouse may claim dependent
  -- children (s. 27 (4): only one spouse may claim dependent children) and, when married and the other spouse's net
  -- plus exempt income does not exceed 110,000 MUR (s. 27 (5) (a)), claim that spouse as a dependent and add that
  -- spouse's net income to the claimant's net income (s. 27 (6)). For a couple, evaluate either spouse as claimant
  -- and select the lower-tax claim (tie-breaking on lower income tax, then lower aggregate chargeable income, then adult 0).
  let depClaimed := (c.bool? "muDependentDeductionClaimed").getD true
  let isRes (i : Nat) : Bool :=
    match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr arr) =>
      match arr[i]? with
      | some j => match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => false | _ => true
      | none => true
    | _ => true
  let evalClaimant (claimant : Nat) :=
    let canClaim := depClaimed && isRes claimant
    let other : Nat := 1 - claimant
    let otherNet : Int := nets.getD other 0
    let spouseDep : Nat := if canClaim && c.married && c.isCouple &&
      decide (otherNet + pos (share c.dividends other) ≤ 110000) then 1 else 0
    -- ITA s. 27 (6): the claimed dependent spouse's net income is added to the claimant's net income.
    let claimNets := if spouseDep == 1 then
      (if claimant == 0 then [nets.getD 0 0 + nets.getD 1 0, 0] else [0, nets.getD 0 0 + nets.getD 1 0])
      else nets
    let deps (i : Nat) : Nat := if canClaim && i == claimant then c.nChildren + spouseDep else 0
    let rows := (claimNets.zip (List.range claimNets.length)).map fun (net, i) =>
      let ti := pos (net - depDeduction (deps i))
      let dv := if allForeign then 0 else share c.dividends i
      (net, ti, personTax ti, fsc (net + dv) (ti + dv))
    let it := sumInts (rows.map fun r => r.2.2.1)
    let f := sumInts (rows.map fun r => r.2.2.2)
    let sumTi := sumInts (rows.map fun r => r.2.1)
    (rows, it, f, sumTi)
  let (rows, it, f, _) :=
    if c.isCouple then
      let r0@(_, it0, f0, ti0) := evalClaimant 0
      let r1@(_, it1, f1, ti1) := evalClaimant 1
      let t0 := it0 + f0
      let t1 := it1 + f1
      if t1 < t0 || (t1 == t0 && (it1 < it0 || (it1 == it0 && ti1 < ti0))) then r1 else r0
    else evalClaimant 0
  let csg := sumInts (c.adults.map fun a => 12 * csgMonthly (divR .down a.wages 12))
  let w5 := (c.bool? "w5Contrib").getD true
  let nsf := if w5 then sumInts (c.adults.map fun a => if 18 ≤ a.age ∧ a.age < 65 then 12 * nsfMonthly (divR .down a.wages 12) else 0) else 0
  Out.make c "MU" "MUR" it (surtaxes := [("FairShareContribution", f)]) (employeeSocial := csg + nsf)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map fun r => r.2.1)), Out.d "taxBeforeCredits" it,
      Out.dStr "note" "ITA 1995 First Schedule Part I as replaced by FA 2026 s. 7 (v) (income year 2026-27); no individual FSC (s. 16C, FA 2026 s. 7 (b)); Third Schedule retained; NSF cap29,710 for income year2026-27 (MRA from1July2026), ages18-64 per NSF Act; Third Schedule dependents; SCSBA 2021 s. 4 CSG"])
    (unsupported := (if fdiv > 0 then ["dividends of non-resident companies: taken as received in Mauritius (ITA s. 5 (3) (a)) and taxed at the scale; foreign tax credit not modelled"] else []) ++ (if c.capitalGains ≠ 0 then ["capital gains: not taxed as income except as the Act provides; not modelled"] else []) ++
      (if c.pensionContributions ≠ 0 then ["pension contributions deducted in full: the relief limits were not read"] else []) ++
      [if w5 then "National Savings Fund 1 % (NSF Act ss. 2, 5 (2), Second Schedule; MRA income-year monthly cap 29,710) on wages of employees aged18-64, not deducted; minimum base, part-month employment and special residency exemptions not inferred; 'basic wage' (allowances excluded) taken as the whole wage" else "National Savings Fund contribution not read", "dependent child additional deduction for tertiary studies (para 2) not modelled",
       "dependent children assumed to have no net or exempt income; their own income and advanced-study facts require separate inputs"])

def country : Country := { code := "MU", name := "Mauritius (income year 2025-26)", currency := "MUR", year := "2025-26", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

end MuTax26

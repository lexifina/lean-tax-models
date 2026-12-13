import ZaTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # South Africa 2026: normal tax on individuals, 2027 year of assessment (1 March 2026 - 28 February 2027), and Child Support Grant

The 2026 calendar key uses the 2027 assessment period. Act 3 of 2026 s. 2(3)(a) and Schedule I para. 1
apply to assessment years commencing on or after 1 March 2025. The Income Tax Act s. 6(2) rebates are
as amended by Act 19 of 2023 s. 3. B34-2026 proposals are not reflected pending enactment.

Cash social assistance (2026 key): Child Support Grant under the Social Assistance Act 13 of 2004
(GG 26446, 10 June 2004), ss. 1, 4(a), 5(1), 6; Social Assistance Regulations, 2022 (GN R.2119,
GG 46459, 31 May 2022), regs. 1, 7, 20–22 and Annexure B; and GN R.7287 (GG 54397, 23 March 2026),
increasing the monthly grant from R560 to R580 effective 1 April 2026 (no October 2026 increase). -/

namespace ZaGlobal.Y2026.Pit
open TaxKernel

/-- Act 3 of 2026 s. 2(3)(a), Schedule I para. 1; the same enacted bands cover both calendar keys. -/
def sched26 : Schedule :=
  /- CALC-ZA-1 (2 Dec 2026): SARS, "Rates of Tax for Individuals", 2027 tax year (1 March 2026 - 28 February 2027),
     page updated 28.10.2026: 18 % to R245 100; 26 % to R383 100 (R44 118 at the band's start); 31 % to R530 200
     (R79 998); 36 % to R695 800 (R125 599); 39 % to R887 000 (R185 215); 41 % to R1 878 600 (R259 783); 45 % above
     (R666 339). The Budget 2026 rates announced on 25 February 2026 apply from 1 March 2026 (Income Tax Act
     s. 5 (2), Rates Bill B34-2026); the 2026 key had kept the 2025/26 table "pending enactment". -/
  Schedule.ofList [(0, 1800), (245100, 2600), (383100, 3100), (530200, 3600), (695800, 3900), (887000, 4100), (1878600, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [(245100, 44118), (383100, 79998), (530200, 125599), (695800, 185215), (887000, 259783), (1878600, 666339)].all
  (fun (x, t) => sched26.tax Rule.unitDown x = t)

/-- Income Tax Act s. 6(2)(a)–(c), as substituted by Act 19 of 2023 s. 3(1). -/
def rebate26 (age : Nat) : Int :=
  -- SARS 2027 tax year: primary R17 820, secondary (65 and older) R9 765, tertiary (75 and older) R3 249.
  17820 + (if age ≥ 65 then 9765 else 0) + (if age ≥ 75 then 3249 else 0)

def personTax26 (age : Nat) (ti : Int) : Int := pos (sched26.tax Rule.unitDown (pos ti) - rebate26 age)

-- SARS 2027 thresholds: R99 000 / R153 250 / R171 300 (guards changed from the 2026-year figures to these)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard personTax26 40 99000 = 0 ∧ personTax26 40 99006 > 0
#guard personTax26 65 153250 = 0 ∧ personTax26 65 153256 > 0
#guard personTax26 75 171300 = 0 ∧ personTax26 75 171306 > 0
#guard personTax26 40 1878600 - personTax26 40 1817000 = 25256

/-- Interest of a non-resident (in force for interest accruing from 1 March 2015, so for the whole 2027 year).
Income Tax Act s. 10(1)(h), as SARS states it ('Interest and dividends', 25 February 2026, official secondary, the
source of this model's other interest figures): "Interest earned by non-residents who are not physically present in
South Africa for more than 183 days during the 12 month period before the interest accrues, or the debt from which the
interest arises is not effectively connected to a fixed place of business of the non-resident in South Africa, is
exempt from income tax." An adult with `resident = false` is taken as not present unless `days.ZA` exceeds 183 (days in
the year stand for the 12 months before accrual); a fixed place of business is not an input (taken as absent). The
s. 6(2) rebates turn on age only (Act 19 of 2023 s. 3: "(b) a secondary rebate, if the taxpayer was ... 65 years of
age or older"), so they are unchanged for a non-resident. -/
def nonResNotPresent (j : Lean.Json) : Bool :=
  (match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false) &&
  (match j.getObjVal? TaxKernel.K.«days».name with | .ok d => decide (TaxKernel.K.«ZA».int d 0 ≤ 183) | _ => true)

/-- Withholding tax on interest paid to a foreign person (ss. 50A-50H; 15 % from 1 March 2015). SARS 'Withholding
Tax on Interest' (9.7.2025): "Interest paid is taxed at a final withholding tax rate of 15% where exemptions or reduced
rate does not apply." Exemptions (s. 50D; enacted as s. 37K by Act 7 of 2010 s. 58): "any amount of interest ...
(i) in respect of any government debt instrument; (ii) in respect of any listed debt instrument; (iii) in respect of
any debt owed by— (aa) any bank". Payer of the household aggregate: `incomePayers.interest.payer`; "bank" or
"government" is exempt, an absent or other payer bears 15 %. Treaty rates are not an input. -/
def wtiRate : Int := 1500

def interestPayerExempt (raw : Lean.Json) : Bool :=
  match raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => match o.getObjVal? TaxKernel.K.«interest».name with
    | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s == "bank" || s == "government" | _ => false)
    | _ => false
  | _ => false

/-- Child Support Grant (2026/27 rate in force from 1 April 2026; 2026 calendar key only).
Primary sources:
* Social Assistance Act 13 of 2004 (GG 26446, 10 June 2004; commenced 1 April 2006), ss. 1, 4(a), 5(1), 6:
  s. 1: `"child" means a person under the age of 18 years;` `"primary care giver" means a person older than 16 years`;
  s. 4(a): `"make available— (a) a child support grant"`; s. 5(1): resident in the Republic and SA citizen or prescribed
  category; s. 6: eligible if primary care giver of that child.
* Social Assistance Regulations, 2022 (GN R.2119, GG 46459, 31 May 2022), regs. 1, 7, 20–22 and Annexure B:
  reg. 7(1)(f): `"South African citizen, a permanent resident or a refugee residing in the Republic of South Africa"`;
  reg. 7(3): `"until the child reaches the age of 18 years"`;
  reg. 21(1): `"the income of the applicant is deemed to be the annual income for an applicant not in a spousal
  relationship, or half the annual income of the applicant and his or her spouse, where the applicant is in a spousal
  relationship"` (compensation, business/farm profits, employee payments, pensions/annuities excl. Act grants, rentals,
  interest, dividends);
  reg. 22: permissible deductions for (a) pension/provident/RA contributions, (b) employee's tax or standard income tax,
  (c) approved medical scheme membership fees, (d) UIF contributions;
  Annexure B(2)(a)–(b): eligible if net income is strictly below `A = B x 10`, where `B` is the annual value of the grant.
* Increase in respect of social grants (GN R.7287, GG 54397, 23 March 2026):
  `"Child Support: Current Amount R 560 | New Amount 01 April 2026 R 580 | October 2026 0"`.
Annualised 2026/27 rate effective 1 April 2026: `12 × R580 = R6,960` per qualifying child (`A = R69,600` single,
combined `2A = R139,200` married).

Conditions status:
* child under age 18 (s. 1, reg. 7(3)): modelled (`ch.age < 18`);
* primary caregiver older than 16 years (s. 1): modelled (`a.age > 16`);
* resident in RSA (s. 5(1)(b), reg. 7(1)(f)): input flag (`resident`/`taxResident`/`nonResident`, default true);
* citizen / permanent resident / refugee (s. 5(1)(c), reg. 7(1)(f)): input flag (`citizen` default true, or
  `permanentResident`/`refugee`);
* spousal relationship & combined income / 2 (reg. 1, reg. 20(2), reg. 21(1)): modelled (`c.married`);
* income types (reg. 21(1)(a)–(i)): wages, self-employment, pension, interest, dividends, rental modelled; capital gains
  not included;
* permissible deductions (reg. 22): income tax (b), UIF (d), pension contributions (a) modelled (22% non-obligatory cap
  not separately flagged); medical scheme fees (c) not modelled (no input);
* means-test threshold `A = B × 10` strictly below (Annexure B(2)): modelled;
* own child vs non-biological/non-adopted 6-child cap (reg. 7(1)(a), 7(2)), non-employment to care (reg. 7(1)(c)),
  non-institutionalised child (reg. 7(1)(d)), school enrolment 7–18 (reg. 7(6)), deserted spouse >= 3 months
  (reg. 20(3), Annexure B(3)), orphan Top-Up (+R290/mo): not modelled (no inputs). -/
def csgMonthly26 : Int := 580
def csgAnnual26 : Int := 12 * csgMonthly26
def csgThreshold26 : Int := 10 * csgAnnual26

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard csgAnnual26 = 6960
#guard csgThreshold26 = 69600

def csgStatusOk (j : Lean.Json) : Bool :=
  TaxKernel.K.«citizen».bool j true || TaxKernel.K.«permanentResident».bool j false || TaxKernel.K.«refugee».bool j false

def csgJsonResidentOk (j : Lean.Json) : Bool :=
  TaxKernel.K.«resident».bool j true && TaxKernel.K.«taxResident».bool j true && !TaxKernel.K.«nonResident».bool j false && csgStatusOk j

def csgAmount26 (c : HouseholdLine) (js : Array Lean.Json) (taxes : List Int) (it ss : Int) : Int :=
  let qualChildren : Nat := (c.children.filter fun ch => ch.age < 18).length
  if qualChildren == 0 || !csgJsonResidentOk c.raw then 0
  else
    let adultOk (a : Adult) (i : Nat) : Bool :=
      a.age > 16 && match js[i]? with | some j => csgJsonResidentOk j | none => true
    let indexed := c.adults.zip (List.range c.adults.length)
    let eligible : Bool :=
      if c.married then
        let hasCaregiver := indexed.any fun (a, i) => adultOk a i
        let combinedGross :=
          sumInts (c.adults.map fun a => a.wages + a.selfEmployment + a.pension) +
            c.interest + c.dividends + c.rentalIncome
        let combinedNet := combinedGross - it - ss - pos c.pensionContributions
        hasCaregiver && decide (combinedNet < 2 * csgThreshold26)
      else
        let n := c.adults.length
        indexed.any fun (a, i) =>
          if !adultOk a i then false
          else
            let tax_i := taxes[i]?.getD 0
            let uif_i := ZaTax.uif.amount a.wages
            let ownNet := a.wages + a.selfEmployment + a.pension - tax_i - uif_i
            let sharedNet := c.interest + c.dividends + c.rentalIncome - pos c.pensionContributions
            if n == 1 then
              decide (ownNet + sharedNet < csgThreshold26)
            else
              -- Exact half of shared household investment income / pension contributions (spouse-swap invariant)
              decide (2 * ownNet + sharedNet < 2 * csgThreshold26)
    if eligible then (qualChildren : Int) * csgAnnual26 else 0

def out26 (c : HouseholdLine) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let js := TaxKernel.K.«adults».arr c.raw
  let nr (i : Nat) : Bool := match js[i]? with | some j => nonResNotPresent j | none => false
  let tis := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    (a.age, ZaTax.personTI a (if nr i then 0 else share c.interest i) (share c.rentalIncome i))
  let nrInt := sumInts ((List.range c.adults.length).map fun i => if nr i then pos (share c.interest i) else 0)
  let wti := if interestPayerExempt c.raw then 0 else divR .down (wtiRate * nrInt) BP
  let taxes := tis.map fun (age, ti) => personTax26 age ti
  let it := sumInts taxes
  let dt := divR .down (ZaTax.dividendsTaxRate * c.dividends) BP
  let ss := sumInts (c.adults.map fun a => ZaTax.uif.amount a.wages)
  let csg := csgAmount26 c js taxes it ss
  Out.make c "ZA" "ZAR" it (surtaxes := [("dividendsTax", dt)] ++ (if wti ≠ 0 then [("withholdingTaxOnInterest", wti)] else []))
    (employeeSocial := ss)
    (benefits := csg)
    (detail := [Out.d "taxableIncome" (sumInts (tis.map (·.2))),
      Out.d "taxBeforeCredits" (sumInts (tis.map fun (_, ti) => sched26.tax Rule.unitDown (pos ti)))] ++
      (if csg ≠ 0 then [Out.d "childSupportGrant" csg] else []))
    (unsupported := (if c.capitalGains ≠ 0 then ["capital gains (Eighth Schedule inclusion and annual exclusion) not modelled"] else []) ++
      (if c.pensionContributions ≠ 0 then ["retirement-fund contribution deduction (s. 11F) not modelled"] else []) ++
      (if nrInt ≠ 0 then ["non-resident not present over 183 days: interest exempt from normal tax (s. 10(1)(h)); withholding tax on interest 15 % unless paid by a bank or government (ss. 50B, 50D); treaty rates and a fixed place of business are not inputs"] else []) ++
      ["medical scheme fees tax credit (s. 6A/6B): no contract input",
       "2027 year of assessment: uses the enacted schedule and rebates; the rates and rebates proposed in B34-2026 are not applied (at Introduction on 2026-11-27)",
       "2027 year: interest exemption (R23 800 / R34 500), UIF ceiling (R212 544) and dividends tax rate (20 %) not read for 2027; 2026-year values kept"])

def k26 : Country :=
  { ZaTax.country with
    name := "South Africa (2027 year of assessment)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "2027 year of assessment (1.3.2026-28.2.2027): SARS Rates of Tax for Individuals, 2027 tax year (page of 28.10.2026; Budget 2026, Rates Bill B34-2026, Income Tax Act s. 5 (2)): 18 % through R245 100; 45 % over R1 878 600; rebates R17 820 / R9 765 / R3 249 (s. 6 (2)). Child Support Grant (2026/27): Social Assistance Act 13 of 2004 ss. 1, 4(a), 5(1), 6; Social Assistance Regulations, 2022 (GN R.2119) regs. 7, 20–22, Annexure B; GN R.7287 (GG 54397, 23 March 2026): R580/month (R6,960/year) per child under 18 from 1 April 2026, means-test threshold A = B × 10 = R69,600 single / R139,200 married combined."

def h1 : HouseholdLine := { id := "h", adults := [{ age := 40, wages := 500000, selfEmployment := 0, pension := 0 }] }
-- CALC-ZA-1: 2027 table: 79 998 + 31 % x (500 000 - 383 100) - 17 820 = 98 417 (the 2026-year table gives 100 272)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax = 98417
#guard (ZaTax.country.computeWith [] h1).incomeTax = 100272
-- s. 10(1)(h): a non-resident's R100 000 of interest is left out of taxable income (resident: R76 200 taxable after
-- the R23 800 exemption); present more than 183 days, it is taxed as a resident's.
def rawNR (days : Option Int) : Lean.Json :=
  let dayF : List (String × Lean.Json) := match days with
    | some d => [("days", Lean.Json.mkObj [("ZA", Lean.Json.num (Lean.JsonNumber.fromInt d))])]
    | none => []
  Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj ([("resident", Lean.Json.bool false)] ++ dayF)])]
def hRes : HouseholdLine := { id := "h", adults := h1.adults, interest := 100000 }
def hNR (days : Option Int) : HouseholdLine := { id := "h", adults := h1.adults, interest := 100000, raw := rawNR days }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] (hNR none)).incomeTax = 98417
#guard (k26.computeWith [] (hNR (some 200))).incomeTax = (k26.computeWith [] hRes).incomeTax
#guard (k26.computeWith [] hRes).incomeTax > 98417

-- Child Support Grant (2026/27) guards:
-- Single caregiver, 3 children under 18, low wages (R30,000): 3 × R6,960 = R20,880; 0 children -> R0.
def hCsgSingle0 : HouseholdLine :=
  { id := "s0", year := 2026, adults := [{ age := 35, wages := 30000 }], married := false, children := [] }
def hCsgSingle3 : HouseholdLine :=
  { id := "s3", year := 2026, adults := [{ age := 35, wages := 30000 }], married := false,
    children := [{ age := 4 }, { age := 8 }, { age := 12 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hCsgSingle0).benefits = 0
#guard (k26.computeWith [] hCsgSingle3).benefits = 20880
-- Single means-test boundary (Annexure B(2): strictly < R69,600 after Reg 22 deductions; self-employment has no UIF):
#guard (k26.computeWith [] { hCsgSingle3 with adults := [{ age := 35, selfEmployment := 69599 }] }).benefits = 20880
#guard (k26.computeWith [] { hCsgSingle3 with adults := [{ age := 35, selfEmployment := 69600 }] }).benefits = 0
-- Single high-wage ordinary household (R300,000): above threshold -> R0.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] { hCsgSingle3 with adults := [{ age := 35, wages := 300000 }] }).benefits = 0
-- Married couple means-test boundary (Reg 21(1) combined / 2 < R69,600 <=> combined < R139,200) and spouse-swap invariance:
def hCsgMarriedA : HouseholdLine :=
  { id := "mA", year := 2026, adults := [{ age := 35, wages := 60000 }, { age := 35, wages := 40000 }],
    married := true, children := [{ age := 4 }, { age := 8 }, { age := 12 }] }
def hCsgMarriedB : HouseholdLine :=
  { id := "mB", year := 2026, adults := [{ age := 35, wages := 40000 }, { age := 35, wages := 60000 }],
    married := true, children := [{ age := 4 }, { age := 8 }, { age := 12 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hCsgMarriedA).benefits = 20880
#guard (k26.computeWith [] hCsgMarriedB).benefits = 20880
#guard (k26.computeWith [] { hCsgMarriedA with adults := [{ age := 35, selfEmployment := 69600 }, { age := 35, selfEmployment := 69599 }] }).benefits = 20880
#guard (k26.computeWith [] { hCsgMarriedA with adults := [{ age := 35, selfEmployment := 69600 }, { age := 35, selfEmployment := 69600 }] }).benefits = 0
-- Married single-earner R140,000 wages: PIT R7,380 + UIF R1,400 deducted under Reg 22(b),(d) -> net R131,220 < R139,200 -> eligible:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] { hCsgMarriedA with adults := [{ age := 35, wages := 140000 }, { age := 35, wages := 0 }] }).benefits = 20880
-- Child age boundary (s. 1, Reg 7(3): age < 18): age 17 qualifies, age 18 does not:
#guard (k26.computeWith [] { hCsgSingle3 with children := [{ age := 17 }, { age := 18 }] }).benefits = 6960
-- Non-resident caregiver (s. 5(1)(b), Reg 7(1)(f)): ineligible:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] { hCsgSingle3 with raw := rawNR none }).benefits = 0
-- 2025 key unchanged:
#guard (ZaTax.country.computeWith [] { hCsgSingle3 with year := 2025 }).benefits = 0

end ZaGlobal.Y2026.Pit

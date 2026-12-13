import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# India: income tax of a resident individual, financial year 2025-26 (assessment year 2026-27)

Access tier B. The Income-tax Act, 1961 governs FY 2025-26 (Global law holds only the new Income-tax Act, 2025, in force
from 2026-04-01, which does not apply to this year). Read, all saved in `in/law/` with sha256:
* Finance Bill 2025 (indiabudget.gov.in/budget2025-26/doc/Finance_Bill.pdf, sha256 78458589…), cl. 24: s. 115BAC (1A)
  new clause (iii) "for any previous year relevant to the assessment year beginning on or after the 1st April, 2026 …
  Upto Rs. 4,00,000 Nil; … 4,00,001 to 8,00,000 5 per cent … Above Rs. 24,00,000 30 per cent", and clause (ii) "or
  after" omitted; cl. 20: s. 87A first proviso "seven hundred thousand" → "twelve hundred thousand", "twenty-five
  thousand" → "sixty thousand" (clauses (a) rebate and (b) marginal relief), w.e.f. 1 April 2026.
* Memorandum to the Finance Bill 2025 (memo.pdf, sha256 7b8a4661…) IV: 87A proviso "rebate of income-tax … upto
  Rs.25,000 where the total income does not exceed Rs. 7,00,000 (clause (a)) and marginal relief where the total
  income exceeds (clause (b))"; cess "Health and Education Cess … 4% … inclusive of surcharge".
* Finance (No. 2) Bill 2024 cl. 10 (sha256 f95eed4c…): s. 16 (ia) proviso "where income-tax is computed under clause
  (ii) of sub-section (1A) of section 115BAC … "seventy-five thousand rupees"" (else fifty thousand: memo 2024).
* Income Tax Department, "Salaried Individuals for AY 2026-27" (incometax.gov.in, sha256 5ee84ddc…), official
  secondary for the enacted law: both regimes' slabs by age, surcharge 10 / 15 / 25 % (new) and 37 % (old, above 5
  crore) with marginal relief, 87A old regime "₹ 12,500 … shall not exceed 5,00,000", 80C "Combined deduction limit
  of ₹ 1,50,000".
The enacted Finance Act, 2025 text was not reached (egazette / indiacode are script-only); the Bill clauses agree
with the Department's published AY 2026-27 slabs.

* Rounding (W5 review pass 2, 2026-11-20): Income-tax Act 1961 s. 288A (Act 19 of 1968, w.e.f. 1.4.1969) "The amount of
  total income ... shall be rounded off to the nearest multiple of ten rupees ... if the last figure in that amount is
  five or more, the amount shall be increased to the next higher amount which is a multiple of ten and if the last figure
  is less than five, the amount shall be reduced ..."; s. 288B (Act 29 of 2006, w.e.f. 13.7.2006) "Any amount payable,
  and the amount of refund due, under the provisions of this Act shall be rounded off to the nearest multiple of ten
  rupees" (same rule). Bare-Act text from courtbook.in (incometaxindia.gov.in refused automated fetches), `in/law/w5/`,
  sha256 f76f2e1f… (288A), 964be79e… (288B). The rounding of s. 288B applies to the total payable (income tax +
  surcharge + cess of the person); the difference is booked on `incomeTax`.

Statute lead (FINDINGS F1): s. 16 (ia)'s 75,000 proviso refers to "clause (ii) of sub-section (1A) of section
115BAC", which after the Finance Bill 2025 covers AY 2025-26 only; AY 2026-27 is computed under the new clause (iii).
Read literally the new-regime standard deduction falls back to 50,000. Default here: 75,000 (the Department's
practice); `--sd-literal` gives the literal reading.
-/

namespace InTax
open TaxKernel

/-- s. 115BAC (1A) (iii) (Finance Bill 2025 cl. 24). -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (400000, 500), (800000, 1000), (1200000, 1500), (1600000, 2000), (2000000, 2500), (2400000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- Old regime (Department's AY 2026-27 table): under 60, 60-79, 80+. -/
def oldUnder60 : Schedule := Schedule.ofList [(0, 0), (250000, 500), (500000, 2000), (1000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem oldUnder60_valid : TaxKernel.Schedule.wf oldUnder60 = true := by decide
def old60 : Schedule := Schedule.ofList [(0, 0), (300000, 500), (500000, 2000), (1000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem old60_valid : TaxKernel.Schedule.wf old60 = true := by decide
def old80 : Schedule := Schedule.ofList [(0, 0), (500000, 2000), (1000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem old80_valid : TaxKernel.Schedule.wf old80 = true := by decide
def oldSched (age : Nat) : Schedule := if age ≥ 80 then old80 else if age ≥ 60 then old60 else oldUnder60

/-- The Department's printed cumulative amounts ("₹ 20,000 + 10% above ₹ 8,00,000", "₹ 1,12,500 + 30% above
₹ 10,00,000", …) equal the band sums. -/
def cumAt (s : Schedule) (x : Int) : Int := s.ticks x / BP
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cumAt sched 800000 = 20000 ∧ cumAt sched 1200000 = 60000 ∧ cumAt sched 1600000 = 120000 ∧ cumAt sched 2000000 = 200000 ∧
  cumAt sched 2400000 = 300000
#guard cumAt oldUnder60 1000000 = 112500 ∧ cumAt old60 1000000 = 110000 ∧ cumAt old80 1000000 = 100000

def sdNew : Int := 75000
def sdOld : Int := 50000
def cap80C : Int := 150000

/-- s. 87A: new regime (Finance Bill 2025 cl. 20): up to 60,000 if total income ≤ 12,00,000; above it the rebate is
the excess of the tax over the income above 12,00,000 (marginal relief, clause (b)). Old regime: up to 12,500 if
total income ≤ 5,00,000. -/
def rebateNew (ti tax : Int) (amountUnit : Int := 1) : Int :=
  if ti ≤ 1200000 then min tax (60000 * amountUnit) else pos (tax - (ti - 1200000) * amountUnit)
def rebateOld (ti tax : Int) (amountUnit : Int := 1) : Int := if ti ≤ 500000 then min tax (12500 * amountUnit) else 0

/-- Surcharge with marginal relief (tax + surcharge may not exceed the tax at the threshold plus the income above it). -/
def surcharge (newRegime : Bool) (f : Int → Int) (ti : Int) (amountUnit : Int := 1) : Int :=
  let tax := f ti
  let tiers : List (Int × Int) :=
    [(50000000, if newRegime then 2500 else 3700), (20000000, 2500), (10000000, 1500), (5000000, 1000)]
  match tiers.find? (fun (t, _) => ti > t) with
  | none => 0
  | some (t, r) =>
    let s := divR .down (r * tax) BP
    let prevRate := match tiers.find? (fun (t', _) => t' < t) with | some (_, r') => r' | none => 0
    let atT := f t + divR .down (prevRate * f t) BP
    let cap := atT + (ti - t) * amountUnit - tax
    pos (min s cap)

def cessRate : Int := 400

/-- Tax of one person under a regime (`true` = new): (income tax after rebate, surcharge, cess). -/
-- FY2025-26/AY2026-27: FinanceAct2026 s2(1),(2)(a),(b), Gazette30March2026.
-- https://egazette.gov.in/WriteReadData/2026/271439.pdf; SHA256f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f.
-- "Zo = Xo–Yo"; "net agricultural income exceeding five thousand rupees".
def regimeTax (newRegime : Bool) (age : Nat) (ti : Int) (ag : Int := 0) : Int × Int × Int :=
  let rates := if newRegime then sched else oldSched age
  -- s2(2)(a): Table4 "Rs.4,00,000"; Table1 "Rs.2,50,000"; Table2 "Rs.3,00,000",
  -- "sixty or more but less than eighty"; Table3 "Rs.5,00,000", "eighty years or more".
  let basic := if newRegime then 400000 else if age ≥ 80 then 500000 else if age ≥ 60 then 300000 else 250000
  let integrate := ag > 5000 && ti > basic
  let f : Int → Int := fun x => if integrate then
      pos (rates.ticks (pos x + ag) - rates.ticks (ag + basic)) / BP
    else if newRegime then sched.tax Rule.unitDown (pos x) else (oldSched age).tax Rule.unitDown (pos x)
  let tax := f ti
  let reb := if newRegime then rebateNew ti tax else rebateOld ti tax
  let t1 := pos (tax - reb)
  let sc := surcharge newRegime f ti
  let cess := divR .down (cessRate * (t1 + sc)) BP
  (t1, sc, cess)

/-- s. 288A / 288B: nearest multiple of ten, a last figure of five or more rounds up (amounts are whole rupees here). -/
def round10 (x : Int) : Int := 10 * ((x + 5) / 10)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard round10 1234 = 1230 ∧ round10 1235 = 1240 ∧ round10 0 = 0 ∧ round10 1239 = 1240

structure PersonIn where
  age : Nat
  salary : Int     -- wages + pension (head "Salaries")
  business : Int
  other : Int      -- interest + dividends (head "Income from other sources")
  c80 : Int
  /-- donations of the year (household `charitable`), old regime only: Income-tax Act, 2025 s. 133 -/
  don : Int := 0
  /-- the donations are to the funds of s. 133 (1) (a) (deducted in whole, no ceiling) -/
  donFull : Bool := false

/- Income-taxAct2025s109(1)(a), taxyear2026, Gazette21August2025p148:
"loss under the head ... Profits and gains of business or profession ... shall not be set off
against income assessable under the head ... Salaries".
https://egazette.gov.in/WriteReadData/2025/265620.pdf
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
Current-year business loss is limited to available positive ordinary non-salary income here;
other-source loss keeps its independent sign. Special-rate gains/losses and loss carry-forward
require separate computations. FY2025-26: Income-tax Rules1962 r12/AppendixII, notified FormITR-3 AY2026-27,
Schedule CYLA row ii "Salaries", column3 "Business Loss (other than speculation loss
or specified business loss) of the current year set off": that salary cell is disabled.
G.S.R.228(E), CBDT30March2026, effective31March2026 for returns AY2026-27, PDFp40.
https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-04/Notification_No_47_2026.pdf
SHA25625ef127233492a8821e20c8e9b1cb9ef95a879ecbf2b2b367cb7bf2681064d48. -/
def personTI (newRegime literal : Bool) (p : PersonIn) (protectSalary : Bool := false) : Int :=
  let sd := if newRegime then (if literal then sdOld else sdNew) else sdOld
  let sal := pos (p.salary - min (pos p.salary) sd)
  let nonSalary := if protectSalary && p.business < 0 then
    p.other + max p.business (-(pos p.other)) else p.business + p.other
  let c80d := min p.c80 cap80C
  -- Income-tax Act, 2025 s. 133 (1) (a): "the whole of the aggregate of the sum or the sums paid ... as donations" to
  -- the funds listed there; s. 133 (1) (b) (ii) and (2): 50 % of donations to other approved institutions, counted up
  -- to 10 % of the gross total income less the other deductions; s. 202 (2) (a) (xii): not in the new regime.
  let donDed := if p.don ≤ 0 then 0 else if p.donFull then p.don
    else min p.don (pos (sal + nonSalary - c80d) / 10) / 2
  let ded := if newRegime then 0 else c80d + donDed
  round10 (pos (sal + nonSalary - ded))

def personBest (literal : Bool) (p : PersonIn) (ag : Int := 0) (protectSalary : Bool := false) : Bool × Int × Int × Int × Int :=
  -- FormITR-3 AY2026-27, r12/AppendixII, CYLA3ii: ordinary business loss excludes salary.
  let tn := personTI true literal p protectSalary
  let to := personTI false literal p protectSalary
  let r288B (t : Int × Int × Int) : Int × Int × Int :=
    let tot := t.1 + t.2.1 + t.2.2
    (t.1 + (round10 tot - tot), t.2.1, t.2.2)
  let (a, b, c) := r288B (regimeTax true p.age tn ag)
  let (a', b', c') := r288B (regimeTax false p.age to ag)
  if a' + b' + c' < a + b + c then (false, to, a', b', c') else (true, tn, a, b, c)

/-- Tax year 2026: preserve fractions through tax, surcharge and cess, then round the total.
Income-tax Act 2025 s.516 (Gazette21August2025, https://egazette.gov.in/WriteReadData/2025/265620.pdf,
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c): "rounded off to the nearest
multiple of ₹10 ignoring any part of a rupee consisting of paise"; last figure five or more rounds up.
Amounts below carry a stated number of units per rupee. Component display rounding is booked on incomeTax after rounding
only the combined payable. Finance Act2026s3(15): "4% of such income-tax and surcharge". -/
def taxAmounts2026 (t : Int × Int × Int) (amountUnit : Int := BP) : Int × Int × Int :=
  let payable := round10 ((t.1 + t.2.1 + t.2.2) / amountUnit)
  let sc := t.2.1 / amountUnit
  let ce := t.2.2 / amountUnit
  (payable - sc - ce, sc, ce)

/- FinanceAct2026s3(2)(a),(b), FirstSchedulePartI-B ParagraphA; tax year1April2026.
Gazette30March2026 https://egazette.gov.in/WriteReadData/2026/271439.pdf
SHA256f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f.
"Aggregate Income (AIn) = Total income + Net agricultural income"; "Zn = Xn – Yn".
"agricultural net income exceeding ₹5000"; total income exceeds the maximum not chargeable.
Table4: s202 "₹400000"; Table1 "₹250000"; resident age60 to under80 Table2 "₹300000";
resident age80+ Table3 "₹500000". Net agricultural income is an assessed input, not gross receipts.
FirstSchedulePartI-B ParagraphA(I): "5%" above250000 to500000, "20%" above500000 to1000000,
"30%" above1000000. (II) resident60-79 exemption300000; (III) resident80+ exemption500000.
Agriculture affects rates only; rebate is Act2025s156, cess FinanceAct2026s3(15), rounding s516. -/
def regimeTax2026 (newRegime : Bool) (age : Nat) (ti : Int) (ag : Int := 0) : Int × Int × Int :=
  let rates := if newRegime then sched else oldSched age
  let basic := if newRegime then 400000 else if age ≥ 80 then 500000 else if age ≥ 60 then 300000 else 250000
  let integrate := ag > 5000 && ti > basic
  let f : Int → Int := fun x => if integrate then
      pos (rates.ticks (pos x + ag) - rates.ticks (ag + basic))
    else rates.ticks (pos x)
  let tax := f ti
  let rebate := if newRegime then rebateNew ti tax BP else rebateOld ti tax BP
  let it := pos (tax - rebate)
  let sc := surcharge newRegime f ti BP
  let ce := divR .down (cessRate * (it + sc)) BP
  taxAmounts2026 (it, sc, ce)

def personBest2026 (p : PersonIn) (ag : Int := 0) : Bool × Int × Int × Int × Int :=
  let tn := personTI true false p (protectSalary := true)
  let to := personTI false false p (protectSalary := true)
  let (a, b, c) := regimeTax2026 true p.age tn ag
  let (a', b', c') := regimeTax2026 false p.age to ag
  if a' + b' + c' < a + b + c then (false, to, a', b', c') else (true, tn, a, b, c)

/-- Tax year 2026: each resident owner's default-new-regime qualifying long-term domestic
listed-equity gain, with STT on acquisition and transfer and no duplicated disposal records.
The ordinary input conventions and conflicting explicit flags are checked below in compute.
Other capital-gain classes, deductions and loss classes are outside this calculation except
for the separately stated current ordinary business-loss setoff in personListedNew2026.
Income-tax Act 2025 ss.198(1)-(3),(6)-(7),156(2)-(3),202(1),516; Gazette 21 August 2025,
https://egazette.gov.in/WriteReadData/2025/265620.pdf (SHA256 7acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c).
s198(2)(a): "long-term capital gains exceeding ₹ 125000 at the rate of 12.5%";
s198(3): reduce gains by the unused basic exemption; s156(3) caps rebate at ordinary-band tax.
Finance Act2026s3(4)(b),Table10(i): "exceeds ₹ 5000000 but does not exceed ₹ 10000000, at the rate of 10%";
Table10(ii): "exceeds ₹ 10000000 but does not exceed ₹ 20000000, at the rate of 15%";
s3(15) cess is "4% of such income-tax and surcharge". Source https://egazette.gov.in/WriteReadData/2026/271439.pdf,
Act4,30March2026,SHA256f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f.
Table10(iii): total income "excluding dividend income or capital gains" above ₹20000000,
"at the rate of25%"; Table10(iv): total income including them above ₹20000000,
otherwise "at the rate of15%"; Table10(v): surcharge on income-tax in respect of
those dividends/gains "shall not exceed15%" (same official Gazette,pp13-14).
Use each gain owner's supplied taxable dividends for that exclusion. If non-dividend
ordinary income itself exceeds20M and dividends are also present, apportionment of
ordinary-band tax between those sources is not computed here; mark it unsupported.
High-income dividends with business losses likewise require an assessed attribution. -/
/-
Above ₹5000000, mixed-income cases require the sufficient nonbinding-relief bound of s3(5),
Tn=Rn+Sn, using monotone component bounds for threshold tax and surcharge. Pure-capital income
uses the exact s3(5) threshold calculation below. Mixed cases where the certificate does not
establish nonbinding relief remain unsupported. Ordinary and capital portions use their own rates.
Shared 12.5% computation: s198(2)(a) uses the ₹125000 annual exemption;
explicit long-term unlisted shares use zero under s197(1)(b). Both sections allow
resident unused basic exemption (ss197(2),198(3)). Act2025, in force1April2026,
Gazette265620 URL/hash above, pp221-223: "at the rate of 12.5%". -/
def listedTaxParts2026 (p : PersonIn) (gain : Int) (annualExemption : Int := 125000) : Int × Int × Int :=
  let gain := pos gain
  let ordinary := pos (pos (p.salary - min (pos p.salary) sdNew) + p.business + p.other)
  let ti := round10 (ordinary + gain)
  let ordinary := ti - gain
  (ti, sched.ticks (pos ordinary) * BP,
    1250 * pos (gain - pos (400000 - ordinary) - annualExemption) * BP)

/- Income-taxAct2025s109(1),(1)(a), national India, taxyear2026, Gazette21August2025p148:
"loss shall be set off against income of the assessee under any other head, including Capital gains";
business loss "shall not be set off against income assessable under the head Salaries".
https://egazette.gov.in/WriteReadData/2025/265620.pdf
SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
Here negative business is an eligible current-year ordinary operating loss, not speculative,
restricted or brought-forward loss; that classification is an assessed input fact. If no other
ordinary non-salary income exists, the supported capital gain is the only available head.
Set off the loss there, leave salary intact, then apply ss198(2)-(3),202 and FinanceAct2026s3
to the remaining income. Remaining loss carry-forward and allocation between competing
ordinary other-source and capital-gain heads are not computed here. FY2025 is unchanged. -/
def personListedNew2026 (p : PersonIn) (gain : Int) (annualExemption : Int := 125000)
    (dividends : Int := 0) : Option (Bool × Int × Int × Int × Int) :=
  let capitalLossSetoff := p.business < 0 && p.other == 0 && p.salary >= 0
  let gain := if capitalLossSetoff then pos (gain + p.business) else gain
  let p := if capitalLossSetoff then { p with business := 0 } else p
  let (ti, ordinaryTax, gainTax) := listedTaxParts2026 p gain annualExemption
  -- FA2026s3(4)(b),Table10(iii)-(v): exclude dividends as well as these gains from the25% test.
  let nonDividendOrdinary := pos (ti - pos gain - pos dividends)
  if ti > 20000000 && dividends > 0 && (nonDividendOrdinary > 20000000 || p.business < 0) then none else
  let amountUnit := BP * BP
  let rebate := min ordinaryTax (rebateNew ti (ordinaryTax + gainTax) amountUnit)
  let tax := pos (ordinaryTax - rebate) + gainTax
  -- FA2026Table10: common10%/15%; non-dividend ordinary income above20M:25%, gain tax capped15%.
  let rate := if ti > 10000000 then 1500 else if ti > 5000000 then 1000 else 0
  let ordinaryRate := if nonDividendOrdinary > 20000000 then 2500 else rate
  let sc := divR .down (ordinaryRate * pos (ordinaryTax - rebate) + rate * gainTax) BP
  let threshold := if ti > 20000000 then 20000000 else if ti > 10000000 then 10000000 else 5000000
  -- FinanceAct2026s3(5): "Tn = Rn + Sn", Rn is threshold income-tax and surcharge.
  -- At the threshold each income component is at least its current amount less the total excess.
  -- Ordinary tax and s198(2)-(3) gain tax are monotone in these components; their separate
  -- lower bounds give a conservative certificate, without choosing a threshold allocation.
  let excess := pos (ti - threshold)
  let ordinaryFloor := pos (ti - pos gain - excess)
  let gainFloor := pos (gain - excess)
  let thresholdTaxFloor := sched.ticks ordinaryFloor * BP +
    1250 * pos (gainFloor - pos (400000 - ordinaryFloor) - annualExemption) * BP
  -- FA2026Table10: at total20M both components carry15%; at10M they carry10%.
  let thresholdRate := if threshold == 20000000 then 1500 else if threshold == 10000000 then 1000 else 0
  let thresholdFloor := thresholdTaxFloor + divR .down (thresholdRate * thresholdTaxFloor) BP
  /- FinanceAct2026s3(5), Gazette30March2026p15, "Tn = Rn + Sn";
  Rn is "the total amount payable as income-tax and surcharge, if applicable" at the
  threshold; Sn is "the total income - amount as specified in column C".
  https://egazette.gov.in/WriteReadData/2026/271439.pdf
  SHA256f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f.
  With only capital-gain income, the threshold income has that same sole head, so its
  tax and previous surcharge are determined exactly. Mixed-income cases retain the
  conservative nonbinding-relief certificate above. The20M boundary uses its15%
  threshold surcharge while ordinary income above20M may carry25%. -/
  let pureCapital := pos (p.salary - min (pos p.salary) sdNew) == 0 &&
    p.business == 0 && p.other == 0
  -- ss197(1)(b),198(2)(a): "at the rate of12.5%"; s202(1): "Upto ₹400000 Nil".
  let thresholdCapitalTax := 1250 * pos (threshold - 400000 - annualExemption) * BP
  let thresholdCapital := thresholdCapitalTax + divR .down (thresholdRate * thresholdCapitalTax) BP
  let sc := if pureCapital then min sc (pos (thresholdCapital + excess * amountUnit - tax)) else sc
  if ti > 5000000 && !pureCapital && tax + sc > thresholdFloor + excess * amountUnit then none else
  let cess := divR .down (cessRate * (tax + sc)) BP
  let (it, sc, ce) := taxAmounts2026 (tax, sc, cess) amountUnit
  some (true, ti, it, sc, ce)

/- X-9217bcf9's independently supplied gain-tax figure, before surcharge/cess, under s198(2)(a). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (listedTaxParts2026 { age := 40, salary := 0, business := 0, other := 600000, c80 := 0 }
  12000000).2.2 = 1484375 * (BP * BP)

def compute (literal : Bool) (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  /- 2026: Income-tax Act2025 ss20(1),21,22(1)(a), effective1April2026.
  Gazette21August2025 https://egazette.gov.in/WriteReadData/2025/265620.pdf
  SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
  "30% of the annual value as determined under section 21".
  rentalIncome supplies the assessed annual value of owned, let, nonbusiness property,
  after s21 valuation/vacancy/local-tax adjustments; those facts are input assumptions.
  inLetPropertyBorrowingInterest supplies qualifying current-year interest payable on borrowing
  used for acquisition/construction of the owned, let, nonbusiness property under s22(1)(b):
  "the amount of any interest payable on such capital". Ordinary qualifying interest requires
  no separate confirmation election; explicit inLetPropertyInterestConfirmed=false means incomplete facts.
  This distinct input excludes main-home borrowing and prior-period instalments under s22(1)(c).
  Section22(6) overseas-interest tax/agent conditions are part of the supplied qualifying-interest facts.
  The current calculation accepts one adult and a nonnegative property base after interest;
  multi-person borrowing, property losses and arrears require separate computations. -/
  /- FY2025-26: Income-taxAct1961s24(a); CBDT ITR2 AY2026-27 validation rule67,
  version1.0 26May2026, PDFp10:
  https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-05/CBDT__e-Filing_ITR%202_Validation%20Rules_AY%202026-27_V1.0.pdf
  SHA2562321c5ba2469d3c9eaeee40d906b99abe56176782d547e6d0ec09ffdb529550b.
  "Standard deduction allowed on House property should be equal to 30% of Annual value."
  Thus 70% (7000 basis points) remains; rentalIncome supplies the owner's final net annual value
  before this deduction. Ownership, statutory valuation, local-tax payments and vacancy are input facts;
  The 2026 deduction remains Income-taxAct2025s22(1)(a), quoted above.
  FY2025-26 borrowing: Income-taxAct1961s24(b), CBDT "Salaried Individuals for AY2026-27",
  section A(1), year-specific page held27November2026 (publication date not stated):
  https://www.incometax.gov.in/iec/foportal/help/individual/return-applicable-1
  SHA2563e208695b9c199627a7789617f018504271830f920ae589632df265bdfe2f9f8.
  "Let Out"; "Construction or purchase of house property"; "Actual value without any limit".
  The supplied interest is qualifying current-year interest on the owner's construction/purchase
  borrowing; ownership, loan purpose and statutory payment/withholding conditions are input facts.
  Only one assessed adult with nonnegative property income is supported in both years.
  Prior-period instalments, self-occupied property and property losses remain outside this route. -/
  let propertyBeforeInterest := if c.year == 2025 || c.year == 2026 then 7000 * pos c.rentalIncome / BP else 0
  let interestSupplied := match c.raw.getObjVal? TaxKernel.K.«inLetPropertyBorrowingInterest».name with
    | .ok (.num _) => true | _ => false
  -- Act2025s22(1)(b): qualifying interest is deductible without an extra taxpayer election.
  let interestConfirmed := TaxKernel.K.«inLetPropertyInterestConfirmed».bool c.raw true
  let interestAmount := TaxKernel.K.«inLetPropertyBorrowingInterest».int c.raw
  -- FY2025-26 s24(b); FY2026-27 s22(1)(b): qualifying let-property borrowing interest.
  let interestYear := c.year == 2025 || c.year == 2026
  let interestRequested := interestYear &&
    (interestSupplied || TaxKernel.K.«inLetPropertyInterestConfirmed».bool c.raw)
  let interestValid := interestYear && n == 1 && interestSupplied && interestConfirmed &&
    interestAmount >= 0 && interestAmount <= propertyBeforeInterest
  let letInterest := if interestValid then interestAmount else 0
  let propertyIncome := propertyBeforeInterest - letInterest
  -- Income-tax Act2025 s92(2)(m)(i): confirmed cash receipts belong to their recipient.
  -- Cover supplies the per-adult amounts after the statutory annual threshold and exclusions.
  let receipts := TaxKernel.K.«inReceiptIncomeByAdult».arr c.raw
  let receiptIncome (i : Nat) : Int :=
    if c.year == 2026 && receipts.size == n then
      pos (TaxKernel.K.«amount».int (receipts.getD i Lean.Json.null)) else 0
  /- Act2025 ss20-25,92(2)(a),96-99, effective1April2026.
  Gazette21August2025 https://egazette.gov.in/WriteReadData/2025/265620.pdf
  SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
  s24(1): "income computed separately under this Part as per their respective share
  shall be included in their total income"; s92(2)(a): "any dividend".
  Confirmed per-adult amounts are final assessed allocations after owner/deemed-owner
  rules (s25), income transfers/revocation (ss96-98) and clubbing (s99).
  Those facts are input attestations; the model does not infer an asset transfer
  from marriage or household membership. Property column is statutory annual value;
  s22(1)(a) "30% of the annual value as determined under section21" applies per owner. -/
  let investments := TaxKernel.K.«inInvestmentIncomeByAdult».arr c.raw
  let allocationFlag := match c.raw.getObjVal? TaxKernel.K.«inInvestmentIncomeByAdultConfirmed».name with
    | .ok (.bool true) => true | _ => false
  let total (k : String) : Int := sumInts (investments.toList.map fun a => intField a k)
  /- FY2025-26 individual assessment, Income-taxAct1961s56(1),s115BAC(1A):
  CBDT "Salaried Individuals for AY2026-27", versionAY2026-27 held27November2026,
  https://www.incometax.gov.in/iec/foportal/help/individual/return-applicable-1
  SHA2563e208695b9c199627a7789617f018504271830f920ae589632df265bdfe2f9f8.
  "ITR-1 (SAHAJ) - Applicable only for Individual"; "Other sources (Interest, Family Pension, Dividend etc.)".
  Route final assessed ordinary interest to the confirmed taxpayer amounts instead of
  replacing them with equal household shares. No rate or ownership determination is introduced.
  For2025 this route is limited to interest-only investment allocations, no capital gains,
  no agricultural income and no business losses. Ownership, transfer and clubbing facts
  must already be reflected in the confirmed final amounts; they are not derived here. -/
  let interestAllocation2025 := c.year == 2025 && c.dividends == 0 && c.rentalIncome == 0 &&
    -- Keep legacy optional-source deltas outside this final ordinary-interest route.
    !TaxKernel.K.«inInterestAllocationOtherSources».bool c.raw && c.capitalGains == 0 && (TaxKernel.K.«adults».arr c.raw).all (fun a =>
      TaxKernel.K.«agriculturalIncome».int a == 0 && TaxKernel.K.«farmIncome».int a == 0 &&
      TaxKernel.K.«selfEmployment».int a >= 0)
  let allocated := (c.year == 2026 || interestAllocation2025) && allocationFlag && n > 0 && investments.size == n &&
    investments.toList.all (fun a => TaxKernel.K.«interest».int a ≥ 0 && TaxKernel.K.«dividends».int a ≥ 0 && TaxKernel.K.«rentalIncome».int a ≥ 0) &&
    total "interest" == c.interest && total "dividends" == c.dividends && total "rentalIncome" == c.rentalIncome
  let sharedOther := if c.year == 2026 then pos (TaxKernel.K.«inSharedOtherIncome».int c.raw) else 0
  let investmentIncome (i : Nat) : Int :=
    if allocated then
      let a := investments.getD i Lean.Json.null
      TaxKernel.K.«interest».int a + TaxKernel.K.«dividends».int a + 7000 * TaxKernel.K.«rentalIncome».int a / BP -
        (if n == 1 && i == 0 then letInterest else 0) + share sharedOther i
    -- FY2026-27, Act2025 ss20(1),24(1),92(2)(a): "owned by the assessee", "as per their respective share", "any dividend".
    -- Scalar rent and dividends belong to the first adult; other owners supply confirmed income allocations.
    else if c.year == 2026 then
      share (c.interest + sharedOther) i + (if i == 0 then c.dividends + propertyIncome else 0)
    else share (c.interest + c.dividends + propertyIncome + sharedOther) i
  /- Income-taxAct2025s16(e): "salary includes ... perquisites"; s17(1)(a):
  "the value of rent-free accommodation ... computed in such manner as may be prescribed".
  s19(1)Table2 supplies the ordinary salary deduction. Gazette21August2025, effective1April2026,
  https://egazette.gov.in/WriteReadData/2025/265620.pdf
  SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
  inAssessedHousingPerquisite supplies the final nonnegative taxable s17(1)(a) valuation,
  after prescribed valuation, employee payments and statutory exclusions, and not already
  included in wages or pension. These are input facts; no separate confirmation election
  is needed for this already-assessed value. Explicit inAssessedHousingPerquisiteConfirmed=false
  records incomplete facts. Valuation rules are not derived here;
  employerHousingValue remains annual rental value.
  FY2025-26: Income-tax Rules1962 r12/AppendixII, FormITR-3 AY2026-27, ScheduleS1b:
  "Value of perquisites as per section 17(2)" is included in "Gross Salary (1a + 1b + 1c+1d+1e+1f)".
  G.S.R.228(E), CBDT30March2026, effective31March2026 for returns AY2026-27, PDFp18;
  https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-04/Notification_No_47_2026.pdf
  SHA25625ef127233492a8821e20c8e9b1cb9ef95a879ecbf2b2b367cb7bf2681064d48. -/
  let assessedHousing (i : Nat) : Int :=
    let a := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    let supplied := match a.getObjVal? TaxKernel.K.«inAssessedHousingPerquisite».name with
      | .ok (.num _) => true | _ => false
    if (c.year == 2025 || c.year == 2026) && supplied &&
      -- FY2025 FormITR-3 AY2026-27 S1b (r12): assessed s17(2) perquisite is gross salary.
      -- FY2026 Act2025ss16(e),17(1)(a): assessed perquisite is salary without an election.
      TaxKernel.K.«inAssessedHousingPerquisiteConfirmed».bool a true &&
      TaxKernel.K.«inAssessedHousingPerquisite».int a >= 0 then
      TaxKernel.K.«inAssessedHousingPerquisite».int a else 0
  let ps := (c.adults.zip (List.range n)).map fun (a, i) =>
    ({ age := a.age, salary := a.wages + a.pension + assessedHousing i, business := a.selfEmployment,
       other := investmentIncome i + receiptIncome i, c80 := if i = 0 then c.pensionContributions else 0,
       don := if i = 0 && (c.year == 2026 || c.year == 2027) then max 0 c.charitable else 0,
       donFull := c.raw.getObjValD TaxKernel.K.«inDonationFullyDeductible».name == Lean.Json.bool true } : PersonIn)
  /- Income-tax Act2025 s198(1)(b)-(c),(2),(3),(7), effective 1 April 2026:
  "securities transaction tax ... been paid on acquisition and transfer";
  "long-term capital gains exceeding ₹ 125000 at the rate of 12.5%".
  India's default interpretation of an unclassified capitalGains aggregate is
  domestic long-held listed shares, a resident exchange transaction with STT paid.
  The shared aggregate field itself is not asset-specific. No blanket
  confirmation election is required. Nonstandard asset, holding-period, STT or
  residence facts must be supplied; explicit incomplete facts stay unsupported.
  Source and SHA256 are recorded beside listedTaxParts2026 above. The 2025 key
  (1961 Act s.112A) shares listedConfirmed below under the AY2026-27 official
  sources (Finance Act 2026 s.2, CBDT Notified ITR-3 G.S.R. 228(E) Schedule SI,
  and CBDT AY2026-27 individual guidance). -/
  /- Act2025s198(1)-(3),(7): "tax payable by an assessee on his total income";
  "such long-term capital gains shall be reduced by the amount by which the total income
  as so reduced falls short of the maximum amount which is not chargeable to income-tax".
  Gazette21August2025, effective1April2026, official265620 PDFpp222-223 (URL/hash above).
  The scalar gain is the assessed income of the principal adult, person0 by default.
  inCapitalGainsOwner may name another adult; it supplies final attribution after ownership,
  transfer/clubbing conditions. Adding a person with no income does not assign that person a gain
  or another share of the owner's annual threshold. The2025key remains unchanged. -/
  let gainOwnerOpt : Option Nat :=
    match c.raw.getObjVal? TaxKernel.K.«inCapitalGainsOwner».name with
    | .error _ => some 0
    | .ok _ => match c.raw.getObjValAs? Nat "inCapitalGainsOwner" with
      | .ok i => some i
      | .error _ => none
  let gainOwner := gainOwnerOpt.getD 0
  /- Act2025s198(1)-(3),(7): "tax payable by an assessee on his total income";
  "long-term capital gains exceeding ₹125000 at the rate of12.5%".
  Confirmed inInvestmentIncomeByAdult records may also supply each resident's
  nonnegative final capitalGains. Every adult must have a numeric amount and their
  sum must equal the aggregate. Existing ordinary investment totals must also match.
  Ownership, transfers and clubbing are reflected in these final input allocations;
  household membership alone does not allocate another person's gain or allowance.
  An explicit scalar owner must agree with the amounts. This route is for listed
  s198 gains in taxyear2026 only; FY2025 and scalar unlisted assessment stay separate.
  Gazette21August2025,effective1April2026,official PDFpp222-223:
  https://egazette.gov.in/WriteReadData/2025/265620.pdf
  SHA2567acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c. -/
  let capitalAllocationRequested := c.year == 2026 && investments.any (fun a =>
    match a.getObjVal? TaxKernel.K.«capitalGains».name with | .ok _ => true | _ => false)
  let explicitGainOwner := match c.raw.getObjVal? TaxKernel.K.«inCapitalGainsOwner».name with
    | .ok _ => true | _ => false
  let capitalAllocated := capitalAllocationRequested && allocated &&
    investments.all (fun a =>
      match a.getObjValAs? Int "capitalGains" with | .ok x => x >= 0 | _ => false) &&
    total "capitalGains" == c.capitalGains &&
    (!explicitGainOwner || (gainOwnerOpt.isSome && gainOwner < n &&
      investments.toList.zipIdx.all (fun (a, i) => i == gainOwner || TaxKernel.K.«capitalGains».int a == 0)))
  let capitalOwnerValid := if capitalAllocationRequested then capitalAllocated
    else gainOwnerOpt.isSome && gainOwner < n
  let assignedGain (i : Nat) : Int := if capitalAllocated then
      TaxKernel.K.«capitalGains».int (investments.getD i Lean.Json.null)
    else if i == gainOwner then c.capitalGains else 0
  let capitalOwnersResident := (List.range n).all (fun i => assignedGain i == 0 ||
    boolField ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) "resident" true)
  /- FY2025 (AY2026-27) listed-equity LTCG u/s 112A under default regime s.115BAC(1A) (national India):
  - Rate 12.5% above Rs 1,25,000: CBDT Notified ITR-3 G.S.R. 228(E), 30 March 2026, Schedule SI
    "Long Term Capital Gain chargeable @ 12.5% u/s 112A"
    (https://www.incometax.gov.in/iec/foportal/sites/default/files/2026-04/Notification_No_47_2026.pdf,
    SHA256 25ef127233492a8821e20c8e9b1cb9ef95a879ecbf2b2b367cb7bf2681064d48);
    CBDT AY2026-27 individual help page "Capital Gain income u/s 112 A (Income Tax Act,1961) up to ₹ 1,25,000" /
    "exceeding ₹1,25,000" and "the maximum rate of surcharge on tax payable on such incomes shall be 15%"
    (https://www.incometax.gov.in/iec/foportal/help/individual/return-applicable-1,
    SHA256 3e208695b9c199627a7789617f018504271830f920ae589632df265bdfe2f9f8).
  - Slabs & rebate: Finance Bill 2025 cl.24 (s.115BAC(1A)(iii)) and cl.20 (s.87A second proviso caps rebate at
    ordinary s.115BAC(1A) tax) (https://www.indiabudget.gov.in/budget2025-26/doc/Finance_Bill.pdf,
    SHA256 78458589dca5ad3152ae4e493cede2215678860c0af01578cb221f60eb355602).
  - Surcharge, marginal relief & 4% cess for AY2026-27: Finance Act 2026 s.2(3), s.2(4)(b) Table Sl. No. 10,
    s.2(5)-(6), Gazette 30 March 2026 (https://egazette.gov.in/WriteReadData/2026/271439.pdf,
    SHA256 f01136356e61b2534328153941a68f13afd06fe8587d347757c89101d9cc564f).
  Conditions: year in {2025, 2026} (modelled; --sd-literal stays on old path), resident owner (input flag),
  long-term >12 months listed equity with STT paid on acquisition and transfer (input flags/defaults). -/
  let listedConfirmed := (c.year == 2026 || (c.year == 2025 && !literal)) && capitalOwnerValid && c.capitalGains > 0 &&
    TaxKernel.K.«inListedShareLongTermCompleteFacts».bool c.raw true &&
    -- Accept both canonical listed equity asset tags ("listedShares", "listedEquity"):
    -- Act 2025 s.198(1)(b) "an equity share in a company"; 1961 Act s.112A (ITR-3 G.S.R. 228(E) Schedule SI).
    (match c.raw.getObjValAs? String "capitalGainsAssetKind" with
     | .ok k => k == "listedShares" || k == "listedEquity" | .error _ => true) &&
    -- Act2025 s2(67),(101)(b): listed securities substitute "twelve months"; long-term exceeds it.
    -- 13 is only a representative default for the canonical long-held input.
    TaxKernel.K.«capitalGainsHeldMonths».int c.raw 13 > 12 &&
    TaxKernel.K.«capitalGainsSttAcquisition».bool c.raw true &&
    TaxKernel.K.«capitalGainsSttTransfer».bool c.raw true &&
    TaxKernel.K.«resident».bool c.raw true && capitalOwnersResident
  -- Act2025s197(1)(b): long-term gain tax "at the rate of 12.5%"; s197(2) unused basic exemption.
  -- s2(101)(a): short-term means held "not more than twenty-four months"; the input period
  -- includes statutory acquisition-history adjustments. No s198 ₹125000 threshold for these shares.
  -- National India, taxyear2026, Gazette265620 pp20,221-223 (URL/hash above).
  -- Explicit unlisted equity and statutory holding period distinguish this from the listed route.
  -- The supplied net capital gain already reflects statutory basis and any applicable exemptions.
  -- Act2025 s197(1)-(2): tax is payable by "the assessee"; resident relief belongs to
  -- the stated gain owner, irrespective of other household adults (national India, FY2026).
  let unlistedConfirmed := c.year == 2026 && !capitalAllocationRequested && capitalOwnerValid && c.capitalGains > 0 &&
    (match c.raw.getObjValAs? String "capitalGainsAssetKind" with
     | .ok k => k == "unlistedShares" | .error _ => false) &&
    TaxKernel.K.«capitalGainsHeldMonths».int c.raw > 24 &&
    TaxKernel.K.«resident».bool c.raw true &&
    boolField ((TaxKernel.K.«adults».arr c.raw).getD gainOwner Lean.Json.null) "resident" true &&
    ps.all (fun p => p.salary >= 0 && p.business >= 0 && p.other >= 0 && p.c80 == 0) &&
    (TaxKernel.K.«adults».arr c.raw).all (fun a => TaxKernel.K.«agriculturalIncome».int a <= 5000 && TaxKernel.K.«farmIncome».int a <= 5000)
  let annualGainExemption := if unlistedConfirmed then 0 else 125000
  -- Act2025s92(2)(a); FA2026s3(4)(b)Table10(iii)-(v): "excluding dividend income".
  -- Confirmed amounts take precedence; match the scalar recipient used by investmentIncome.
  let dividendIncome (i : Nat) : Int := if allocated then
      pos (TaxKernel.K.«dividends».int (investments.getD i Lean.Json.null))
    else if c.year == 2026 then (if i == 0 then pos c.dividends else 0)
    else pos (share c.dividends i)
  let capitalConfirmed := listedConfirmed || unlistedConfirmed
  let capitalHandled := capitalConfirmed &&
    ps.zipIdx.all (fun (p, i) => assignedGain i == 0 ||
      (personListedNew2026 p (assignedGain i) annualGainExemption (dividendIncome i)).isSome)
  let rs := ps.zipIdx.map fun (p, i) =>
    let aj := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    -- FinanceAct2026s2(2)/s3(2): assessed net agriculture affects the ordinary-income rate.
    -- The 2025 route covers one taxpayer without capital gains; other combinations remain outside it.
    let ag := if (c.year == 2026 || (c.year == 2025 && n == 1 && c.capitalGains == 0)) && assignedGain i == 0 then
      pos (match aj.getObjVal? TaxKernel.K.«agriculturalIncome».name with
        | .ok _ => TaxKernel.K.«agriculturalIncome».int aj
        | _ => TaxKernel.K.«farmIncome».int aj) else 0
    -- FY2025 r12 FormITR-3 AY2026-27 CYLA3ii; FY2026 Act2025s109(1)(a).
    let ordinary := if c.year == 2026 then personBest2026 p ag else personBest literal p ag (c.year == 2025)
    -- Act2025s92(2)(a): "any dividend"; FA2026s3(4)(b)Table10(iv)-(v):
    -- "exceeds ₹20000000", "at the rate of 15%"; the limit also applies with no capital gain.
    let dividends := dividendIncome i
    -- Act2025s202(2)(a)(xii): "Chapter VIII other than" ss124(1)-(2),125(2),146;
    -- personal payments under ss123/124(3) do not change this selected default-regime base.
    let ordinary := if c.year == 2026 && ordinary.1 && assignedGain i == 0 && dividends > 20000000 &&
        TaxKernel.K.«resident».bool c.raw true && TaxKernel.K.«resident».bool aj true &&
        p.salary == 0 && p.business == 0 && p.other == dividends && ag == 0 then
      (personListedNew2026 p 0 annualGainExemption dividends).getD ordinary
      else ordinary
    if capitalHandled && assignedGain i > 0 then
      (personListedNew2026 p (assignedGain i) annualGainExemption (dividendIncome i)).getD ordinary
    else ordinary
  let it := sumInts (rs.map fun r => r.2.2.1)
  let sc := sumInts (rs.map fun r => r.2.2.2.1)
  let ce := sumInts (rs.map fun r => r.2.2.2.2)
  Out.make c "IN" "INR" it (surtaxes := [("surcharge", sc), ("healthEducationCess", ce)])
    (detail := [Out.d "taxableIncome" (sumInts (rs.map fun r => r.2.1)),
      Out.dStr "regime" (String.intercalate "," (rs.map fun r => if r.1 then "new(115BAC)" else "old")),
      Out.dStr "standardDeductionNew" (if literal then "50000 (literal s.16(ia))" else "75000")] ++
      (if c.year == 2026 && TaxKernel.K.«inListedDisposalsInCore».bool c.raw then
        [Out.dStr "listedGainsInPersonalTax" (if capitalHandled then "true" else "false")]
       else []))
    (unsupported := (if interestRequested && !interestValid then
        ["Income-taxAct1961s24(b) for2025 / Income-taxAct2025s22(1)(b) for2026: let-property borrowing interest requires qualifying current-year acquisition/construction facts, one assessed adult and a nonnegative resulting property base; property losses and multiple-owner borrowing are not computed"] else []) ++
      (if (c.year == 2025 || c.year == 2026) && (TaxKernel.K.«adults».arr c.raw).any (fun a =>
        (match a.getObjVal? TaxKernel.K.«inAssessedHousingPerquisite».name with
         | .ok _ => !TaxKernel.K.«inAssessedHousingPerquisiteConfirmed».bool a true ||
             TaxKernel.K.«inAssessedHousingPerquisite».int a < 0
         | _ => false)) then
        ["FY2025 FormITR-3 AY2026-27 S1b / FY2026 Act2025s17(1)(a): assessed housing perquisite requires a nonnegative final taxable valuation, separate from annual rent and amounts already included in salary; explicit incomplete facts or a negative amount are not reached"] else []) ++
      (if (c.year == 2025 || c.year == 2026) && allocationFlag && !allocated then
        ["Confirmed per-adult investment allocation requires one nonnegative entry per adult and exact agreement with household totals;2025 supports only interest investment income without capital gains, agricultural income, business losses or optional other-source adjustments; allocation not applied"] else []) ++
      (if capitalAllocationRequested && !capitalAllocated then
        ["Act2025s198: capital allocation requires confirmed final nonnegative amounts for every adult, matching aggregate capital and ordinary investment totals; any named scalar owner must agree; allocation not applied"] else []) ++
      (if c.year == 2026 && capitalConfirmed && ps.any (fun p => p.business < 0 && p.other != 0) then
        ["Income-taxAct2025s109(1): business-loss allocation between ordinary other income and capital gains is not resolved; this combination retains the ordinary-income treatment"] else []) ++
      (if c.year == 2026 && c.capitalGains ≠ 0 &&
        (TaxKernel.K.«adults».arr c.raw).any (fun a => TaxKernel.K.«agriculturalIncome».int a > 5000 || TaxKernel.K.«farmIncome».int a > 5000) then
        ["FinanceAct2026s3(2),(3): agricultural rate integration with special-rate capital gains is not computed"] else []) ++
      (if c.year == 2025 && (n != 1 || c.capitalGains != 0) &&
        (TaxKernel.K.«adults».arr c.raw).any (fun a => TaxKernel.K.«agriculturalIncome».int a > 5000 || TaxKernel.K.«farmIncome».int a > 5000) then
        ["FinanceAct2026s2(2): 2025 agricultural rate integration is computed only for one adult without capital gains"] else []) ++
      (if c.rentalIncome ≠ 0 then [if c.year == 2026 then "House-property input is the assessed annual value under Income-taxAct2025s21; qualifying current-year let-property borrowing interest is supported for one adult with nonnegative net property income; valuation adjustments, prior-period interest, property losses and multiple-owner borrowing are not computed" else if c.year == 2025 then "House-property input supplies final net annual value before Income-taxAct1961s24(a) 30% deduction; qualifying current-year s24(b) let-property borrowing interest is supported for one adult with nonnegative property income; ownership, valuation, vacancy and paid local taxes are input facts; prior-period interest, property losses and multiple-owner borrowing are not computed" else "house property income (s. 24 deductions) not modelled; rentalIncome ignored"] else []) ++
      (if c.capitalGains ≠ 0 && !capitalHandled then
        [if capitalConfirmed then "Income-tax Act 2025 ss197-198: mixed-dividend surcharge attribution or potential mixed-income surcharge marginal relief remains outside the supported calculation; capitalGains not reached"
         else "capital gains (special rates s. 111A/112/112A) not modelled; capitalGains ignored"] else []) ++
      ["employee provident fund (EPF Act 1952 / scheme para. 29) not reached: employeeSocial 0",
       "s. 80TTA/80TTB interest deductions not applied",
       "enacted Finance Act 2025 not reached: Finance Bill clauses + Department tables used (tier B)"])

def out (c : HouseholdLine) : Out := compute false c

def country : Country :=
  { code := "IN", name := "India (FY 2025-26, new and old regime)", currency := "INR", year := "2025-26", compute := out,
    computeWith := fun args c => compute (args.contains "--sd-literal") c }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- The rebate's marginal relief: just above 12,00,000 the tax is at most the income above 12,00,000. -/
/- s. 288A / 288B: salary 13,05,433 (new regime): total income 12,30,433 -> 12,30,430; tax 60,000 + 15 % x 30,430
= 64,564.5 -> 64,564 (unit down); 87A marginal relief: rebate 64,564 - 30,430 = 34,134, tax 30,430; cess 1,217;
payable 31,647 -> 31,650. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard let r := personBest false { age := 40, salary := 1305433, business := 0, other := 0, c80 := 0 }
  r.2.1 = 1230430 ∧ r.2.2.1 + r.2.2.2.1 + r.2.2.2.2 = 31650
#guard (List.range 20).all fun k => let ti := 1200000 + 5000 * (k : Int)
  let t := sched.tax Rule.unitDown ti; t - rebateNew ti t ≤ ti - 1200000

end InTax

-- B8 statute tests: begin
/- B8 (wrong-number detection): tax year 2026 (regimeTax2026, personTI, compute), by hand from the Finance Act 2026
(Act 4 of 2026, Gazette 30.3.2026, law/in_egazette_271439_finance_act_2026_2026-03-30.txt).
First Schedule Part I-B Paragraph A (I) (old rates): nil to 250000, 5 % to 500000, "₹ 12500 plus 20%" to 1000000, "₹ 112500
plus 30%" above; (II) resident 60 to under 80: nil to 300000, "₹ 10000 plus 20%", "₹ 110000 plus 30%"; (III) 80 or more:
nil to 500000, "₹ 100000 plus 30%". Total income 1500000: 112500 + 150000 = 262500 (ages 40, 59), 110000 + 150000 =
260000 (60, 79), 100000 + 150000 = 250000 (80); s. 3 (15) cess 4 %: 10500 / 10400 / 10000. Income-tax Act 2025 s. 156
rebate up to 12500 at a total income of at most 500000: 500000 -> nil; 500001 -> 12500.2 + 500.008 cess, payable
13000.208 -> s. 516 rounding 13000 -> (12500, 0, 500). s. 3 Table surcharge 10 / 15 / 25 / 37 % (s. 202 default rates
capped at 25 %): 25000000 old: 7312500, 25 % = 1828125 (marginal-relief cap 6684375 + 5000000 - 7312500 = 4371875 not
binding), cess 4 % of 9140625 = 365625; new: 300000 + 30 % x 22600000 = 7080000, 1770000, 354000; 60000000 old:
17812500, 37 % = 6590625, 976125; new: 17580000, 25 % = 4395000, 879000. s. 3 (2) agricultural income above ₹5000
(rates on total + agricultural less the tax on agricultural + exemption limit): old, 1000000 with 100000:
142500 - 5000 = 137500 (cess 5500); age 60: 140000 - 5000 = 135000; age 80: 130000 - 20000 = 110000; new (s. 202:
4 / 8 / 12 / 16 / 20 / 24 lakh at 5 % steps to 30 %), 2000000 with 100000: 225000 - 5000 = 220000; with exactly 5000
no integration: 200000. Standard deduction 50000 old / 75000 default, Chapter VIII (s. 123) 150000 ceiling: salary
1500000 with 200000 of qualifying payments -> old 1300000, default 1425000. -/
-- provenance: statute (Finance Act 2026 First Schedule Part I-B Paragraph A (I)-(III), s. 3 (2), (4) Table, (15); Income-tax Act 2025 ss. 19, 123, 156, 202, 516, law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard InTax.regimeTax2026 false 40 1500000 == (262500, 0, 10500)
#guard InTax.regimeTax2026 false 59 1500000 == (262500, 0, 10500)
#guard InTax.regimeTax2026 false 60 1500000 == (260000, 0, 10400)
#guard InTax.regimeTax2026 false 79 1500000 == (260000, 0, 10400)
#guard InTax.regimeTax2026 false 80 1500000 == (250000, 0, 10000)
#guard InTax.regimeTax2026 false 40 500000 == (0, 0, 0)
#guard InTax.regimeTax2026 false 40 500001 == (12500, 0, 500)
#guard InTax.regimeTax2026 false 40 25000000 == (7312500, 1828125, 365625)
#guard InTax.regimeTax2026 true 40 25000000 == (7080000, 1770000, 354000)
#guard InTax.regimeTax2026 false 40 60000000 == (17812500, 6590625, 976125)
#guard InTax.regimeTax2026 true 40 60000000 == (17580000, 4395000, 879000)
#guard InTax.regimeTax2026 false 40 1000000 100000 == (137500, 0, 5500)
#guard InTax.regimeTax2026 false 60 1000000 100000 == (135000, 0, 5400)
#guard InTax.regimeTax2026 false 80 1000000 100000 == (110000, 0, 4400)
#guard InTax.regimeTax2026 true 40 2000000 100000 == (220000, 0, 8800)
#guard InTax.regimeTax2026 true 40 2000000 5000 == (200000, 0, 8000)
#guard InTax.personTI false false { age := 40, salary := 1500000, business := 0, other := 0, c80 := 200000 } == 1300000
#guard InTax.personTI true false { age := 40, salary := 1500000, business := 0, other := 0, c80 := 200000 } == 1425000
/- Income-tax Act 2025 s. 22 (1) (a) 30 % of the annual value and (b) let-property borrowing interest, 2026: rent 3000000
with interest 500000 -> 2100000 - 500000 = 1600000; s. 202: 120000, no rebate (above 1200000), cess 4800, payable
124800; the old rates give more (292500). Finance Act 2026 s. 3 (2) for 2026 through compute: wages 2075000 less
75000 = 2000000 with agricultural income 100000 -> 220000 (old: 2025000, 450000 - 5000 = 445000, higher). -/
-- provenance: statute (Income-tax Act 2025 s. 22 (1) (a)-(b), s. 202; Finance Act 2026 s. 3 (2), law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard (InTax.compute false { id := "r", year := 2026, adults := [{ age := 40 }], rentalIncome := 3000000, raw := Lean.Json.mkObj [("inLetPropertyBorrowingInterest", Lean.toJson (500000 : Int))] }).incomeTax == 120000
#guard (InTax.compute false { id := "a", year := 2026, adults := [{ age := 40, wages := 2075000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("agriculturalIncome", Lean.toJson (100000 : Int))]])] }).incomeTax == 220000
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection): Income-tax Act 2025 s. 198 (2) (a) "long-term capital gains exceeding ₹ 125000 at the
rate of 12.5%", s. 198 (3) (gains reduced by the unused basic exemption of s. 202, ₹ 400000), Finance Act 2026 s. 3 (4)
Table 10 (15 % above ₹ 10000000 for capital gains) and s. 3 (5) marginal relief ("Tn = Rn + Sn"), s. 3 (15) cess 4 %,
s. 516 rounding to ten rupees. Other income 300000 with a gain of 1000000: 1000000 - 100000 - 125000 = 775000 at 12.5 % =
96875; total income 1300000 (rebate: 96875 < 100000 above 1200000, none); cess 3875; payable 100750. A gain of 10010000
alone: 12.5 % x (10010000 - 525000) = 1185625; surcharge 15 % = 177843.75 capped at the threshold amount 1184375 + 10 %
plus the 10000 excess, 1312812.5 - 1185625 = 127187.5; cess 4 % of 1312812.5 = 52512.5; payable 1365325 -> 1365330;
income-tax shown 1365330 - 127187 - 52512 = 1185631. -/
-- provenance: statute (Income-tax Act 2025 ss. 156, 198 (2)-(3), 202, 516; Finance Act 2026 s. 3 (4) Table 10, (5), (15), law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard InTax.listedTaxParts2026 { age := 40, salary := 0, business := 0, other := 300000, c80 := 0 } 1000000 == (1300000, 0, 1250 * 775000 * TaxKernel.BP)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 300000, c80 := 0 } 1000000 == some (true, 1300000, 96875, 0, 3875)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 0, c80 := 0 } 10010000 == some (true, 10010000, 1185631, 127187, 52512)
-- B8 statute tests (2): end

-- B8 statute tests (3): begin
/- B8 (wrong-number detection): tax year 2026, Income-tax Act 2025 s. 92 (2) (m) (i) (law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt):
a confirmed receipt of 1500000 taxed as income from other sources of the adult who received it (per-adult input
inReceiptIncomeByAdult), at the s. 202 rates: 20000 + 40000 + 15 % of 300000 = 105000; no s. 156 rebate (total income
above 1200000 and the tax exceeds the excess, so no marginal relief either). -/
-- provenance: statute (Income-tax Act 2025 ss. 92 (2) (m), 156, 202; Finance Act 2026 s. 3 (15), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard (InTax.compute false { id := "r", year := 2026, adults := [{ age := 40 }, { age := 38 }], raw := Lean.Json.mkObj [("inReceiptIncomeByAdult", Lean.Json.arr #[Lean.Json.mkObj [("amount", Lean.toJson (1500000 : Int))], Lean.Json.mkObj [("amount", Lean.toJson (0 : Int))]])] }).incomeTax == 105000
-- B8 statute tests (3): end

-- B8 statute tests (4): begin
/- B8 (wrong-number detection): tax year 2026, Income-tax Act 2025 s. 24 (1) ("income computed separately under this Part as
per their respective share shall be included in their total income"): other income of 3000000 owned in equal shares by two
adults (inSharedOtherIncome) is 1500000 each, at the s. 202 rates 105000 each (no s. 156 rebate) -> 210000. -/
-- provenance: statute (Income-tax Act 2025 ss. 24 (1), 156, 202, law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard (InTax.compute false { id := "s", year := 2026, adults := [{ age := 40 }, { age := 38 }], raw := Lean.Json.mkObj [("inSharedOtherIncome", Lean.toJson (3000000 : Int))] }).incomeTax == 210000
-- B8 statute tests (4): end

-- O3C statute tests: begin
/- O3C (wrong-number detection), tax year 2026, Income-tax Act 2025 s. 156 (rebate: new regime up to 60000 when total
income does not exceed 1200000, above it marginal relief; old regime up to 12500 at 500000), s. 202 rates
(4 / 8 / 12 / 16 / 20 / 24 lakh, 5 % steps), Finance Act 2026 s. 3 (15) cess 4 %, s. 516 rounding.
New regime 1200000: tax 20000 + 40000 = 60000, rebate 60000 -> (0, 0, 0). 1210000: 60000 + 15 % of 10000 = 61500,
rebate 61500 - 10000 = 51500, tax 10000, cess 400. rebateOld 500000 with tax 13000 -> 12500; at 500001 -> 0. -/
-- provenance: statute (Income-tax Act 2025 ss. 156, 202, 516; Finance Act 2026 s. 3 (15), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard InTax.regimeTax2026 true 40 1200000 == (0, 0, 0)
#guard InTax.regimeTax2026 true 40 1210000 == (10000, 0, 400)
#guard InTax.regimeTax true 40 1210000 == (10000, 0, 400)
#guard InTax.rebateNew 1200000 61000 == 60000
#guard InTax.rebateNew 1210000 70000 == 60000
#guard InTax.rebateOld 500000 13000 == 12500
#guard InTax.rebateOld 500001 13000 == 0
/- Finance Act 2026 s. 3 (4) surcharge 10 % above 50 lakh, 15 % above 1 crore, 25 % above 2 crore, 37 % (old) / 25 %
(new) above 5 crore, with marginal relief (s. 3 (5): tax + surcharge at most the amount at the threshold plus the
excess). With tax f(x) = 30 % of x (integer division): 6000000 -> 1800000, 10 % = 180000 (cap 1500000 + 1000000 -
1800000 = 700000); 5000001 -> tax 1500000, 150000 capped at 1500000 + 1 - 1500000 = 1. 12000000 -> 3600000, 15 % =
540000 (cap 3300000 + 2000000 - 3600000); 10000001 -> 450000 capped at 3300000 + 1 - 3000000 = 300001. 24000000 ->
7200000, 25 % = 1800000; 20000001 -> 1500000 capped at 6900000 + 1 - 6000000 = 900001. 60000000 -> 18000000, new 25 % =
4500000, old 37 % = 6660000 (cap 18750000 + 10000000 - 18000000 = 10750000); old 50000001 -> 5550000 capped at
18750000 + 1 - 15000000 = 3750001. -/
-- provenance: statute (Finance Act 2026 s. 3 (4) Table, (5), law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard InTax.surcharge true (fun x => x * 3 / 10) 6000000 == 180000
#guard InTax.surcharge true (fun x => x * 3 / 10) 5000001 == 1
#guard InTax.surcharge true (fun x => x * 3 / 10) 12000000 == 540000
#guard InTax.surcharge true (fun x => x * 3 / 10) 10000001 == 300001
#guard InTax.surcharge true (fun x => x * 3 / 10) 24000000 == 1800000
#guard InTax.surcharge true (fun x => x * 3 / 10) 20000001 == 900001
#guard InTax.surcharge true (fun x => x * 3 / 10) 60000000 == 4500000
#guard InTax.surcharge false (fun x => x * 3 / 10) 60000000 == 6660000
#guard InTax.surcharge false (fun x => x * 3 / 10) 50000001 == 3750001
/- Income-tax Act 2025 s. 133 (1) (b) (ii), (2): 50 % of donations counted up to 10 % of gross total income less other
deductions, old regime: other income 1000000, donations 200000 -> min(200000, 100000) / 2 = 50000; total 950000. -/
-- provenance: statute (Income-tax Act 2025 s. 133 (1) (b) (ii), (2), law/in_egazette_265620_income_tax_act_2025_2025-08-21.txt)
#guard InTax.personTI false false { age := 40, salary := 0, business := 0, other := 1000000, c80 := 0, don := 200000 } == 950000
/- Income-tax Act 2025 s. 198 (2) (a) 12.5 % above 125000, s. 198 (3) with the s. 202 400000 exemption; Finance Act 2026
s. 3 (4) Table 10 and (5) marginal relief. Gain 6000000 alone: 12.5 % x 5475000 = 684375; 10 % = 68437.5; cess 4 % of
752812.5 = 30112.5; payable 782925 -> 782930; shown 782930 - 68437 - 30112 = 684381. Gain 5000010: 12.5 % x 4475010 =
559376.25; threshold tax 12.5 % x 4475000 = 559375, relief cap 559375 + 10 - 559376.25 = 8.75; cess 4 % of 559385 =
22375.4; payable 581760.4 -> 581760; shown 581760 - 8 - 22375 = 559377. Gain 20000010: 12.5 % x 19475010 =
2434376.25; 15 % = 365156.4375 (cap 2434375 x 1.15 + 10 - 2434376.25 = 365165); cess 4 % = 111981.3075; payable
2911513.99 -> 2911513 -> 2911510; shown 2911510 - 365156 - 111981 = 2434373. Other income 30000000: s. 202 300000 +
30 % x 27600000 = 8580000, surcharge 25 % (non-dividend ordinary income above 2 crore) 2145000, cess 429000.
Other income 20000010 with dividends 9: non-dividend ordinary income 20000001 above 2 crore with dividends -> outside
the supported case (none). -/
-- provenance: statute (Income-tax Act 2025 ss. 198 (2)-(3), 202, 516; Finance Act 2026 s. 3 (4) Table 10, (5), (15), law/in_egazette_271439_finance_act_2026_2026-03-30.txt)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 0, c80 := 0 } 6000000 == some (true, 6000000, 684381, 68437, 30112)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 0, c80 := 0 } 5000010 == some (true, 5000010, 559377, 8, 22375)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 0, c80 := 0 } 20000010 == some (true, 20000010, 2434373, 365156, 111981)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 30000000, c80 := 0 } 0 == some (true, 30000000, 8580000, 2145000, 429000)
#guard InTax.personListedNew2026 { age := 40, salary := 0, business := 0, other := 20000010, c80 := 0 } 0 125000 9 == none
-- O3C statute tests: end

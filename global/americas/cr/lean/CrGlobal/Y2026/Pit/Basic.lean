import CrGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `CrTax/Basic.lean` by y2026/tools/pit_copy.py (namespace CrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Costa Rica 2025: schedular income tax of an individual

Costa Rica taxes by category (Ley 7092 Título I utilidades, Título II salarios, Capítulo XI rentas y ganancias de
capital) with no annual global return for the categories modelled here (kernel `Cedula`, no overlay), on a territorial
basis (art. 1: "rentas ... de fuente costarricense"; optional input `foreignIncome` is excluded, kernel `sourceBase`).

* Salary tax (art. 32-35), monthly, on each of 12 monthly salaries `s`; the year's pay is taken to include the
  statutory aguinaldo (Ley 2412), `wages = 13 s`, the 13th payment exempt (art. 35 b). Option `--no-aguinaldo`:
  `wages = 12 s` (convention; see conventions.json). Credits per child (minors) and for the spouse, monthly,
  non-refundable, each claimed by one spouse (art. 34: "cada hijo sólo podrá ser deducido por uno de ellos"; the
  spouse credit "sólo podrá ser deducido, en su totalidad, por uno de ellos"): the model gives them to the spouse with
  the larger salary.
* Pensions (art. 32 ch): the same monthly scale, applied by the paying entity separately (reading: no aggregation
  with a salary from another payer; the statute has no annual reconciliation for the salary tax).
* Self-employment (art. 15 c): annual scale with the art. 15 c credits, which are not available to someone who used
  the art. 34 credits (art. 34 last paragraph).
* Capital (art. 29, 29 bis, 31 ter): 15 % on interest and dividends (gross), on capital gains, and on 85 % of rent.
* Employee contributions (CCSS): health 5,50 %, IVM 4,17 %, Banco Popular 1 % on the 12 salaries (the aguinaldo is
  "un aguinaldo y no ... un salario", Ley 2412 considerando 7°); pensioners 5 % health.
-/

namespace CrTax26
open TaxKernel

/-- Monthly salary from the annual wage. -/
def monthlySalary (aguinaldo : Bool) (w : Int) : Int := if aguinaldo then w / paymentsWithAguinaldo else w / 12

/-- Salary tax for a month, before credits (colones, half-up: reading). -/
def salaryTaxMonth (s : Int) : Int := salaryScale.tax Rule.unitHalfUp s

structure Person where
  salary : Int := 0          -- monthly salary
  salaryTax : Int := 0       -- year, after credits
  pensionTax : Int := 0
  profitTax : Int := 0
  capitalTax : Int := 0
  social : Int := 0
  creditsUsed : Int := 0
  taxBeforeCredits : Int := 0
  childTaxCredit : Int := 0
  spouseTaxCredit : Int := 0
  aguinaldoExempt : Int := 0
  deriving Repr

def ivm (x : Int) : Int := divR .halfUp (x * rateIVMcBp) (BP * 100)

def person (aguinaldo : Bool) (wage pension se interest dividends gains rent : Int) (kids : Nat) (spouse : Bool)
    (penContrib : Int := 0) (charContrib : Int := 0) :
    Person :=
  let s := monthlySalary aguinaldo (pos wage)
  let sal12 := 12 * s
  -- Ley 7983 art. 71 (SINALEVI v145867): voluntary pension contributions exempt from ISR and CCSS/BP up to 10 % of gross
  let penDedSal := min (pos penContrib) (divR .down (sal12 * 1000) BP)
  let sal12Net := pos (sal12 - penDedSal)
  let sNet := sal12Net / 12
  let credM := (kids : Int) * creditChildMonth + (if spouse then creditSpouseMonth else 0)
  let tM := salaryTaxMonth sNet
  let pm := pos pension / 12
  let pM := salaryTaxMonth pm
  -- Ley 7092 art. 32 ch), art. 34: Title II credits apply to salary tax and (if unused) pension tax
  let usedSalM := min tM credM
  let usedPenM := min pM (pos (credM - usedSalM))
  let salaryTax := 12 * pos (tM - usedSalM)
  let pensionTax := 12 * pos (pM - usedPenM)
  let used := 12 * (usedSalM + usedPenM)
  let usesArt34 := (usedSalM + usedPenM) > 0
  -- Ley 7983 art. 71 (SE 10 % cap) + Ley 7092 art. 8 q) (charitable donations up to 10 % of SE net income)
  let penDedSe := min (pos (pos penContrib - penDedSal)) (divR .down (pos se * 1000) BP)
  let seAfterPen := pos (pos se - penDedSe)
  let charDed := min (pos charContrib) (divR .down (seAfterPen * 1000) BP)
  let seNet := pos (seAfterPen - charDed)
  -- Ley 7092 art. 15 c) (Ley 8114 art. 21 b)): subtract Title II exempt band used on salary/pension from SE exempt band
  let title2ExemptUsed := min sal12Net (12 * salaryExemptMonth) + min (12 * pm) (12 * salaryExemptMonth)
  let profit0 := (profitScaleFor title2ExemptUsed).tax Rule.unitHalfUp seNet
  let credY := if usesArt34 || seNet ≤ 0 then 0 else (kids : Int) * creditChildYear + (if spouse then creditSpouseYear else 0)
  let profitTax := pos (profit0 - credY)
  let capBase := pos interest + pos dividends + pos gains + (pos rent - divR .down (pos rent * rentLumpRate) BP)
  let capitalTax := divR .halfUp (capBase * capitalRate) BP
  let social := divR .halfUp (sal12Net * rateSEM) BP + ivm sal12Net + divR .halfUp (sal12Net * rateBP) BP +
    divR .halfUp (pos pension * rateSEMPension) BP
  let taxBeforeCredits := 12 * tM + 12 * pM + profit0 + capitalTax
  let childTaxCredit := 12 * (kids : Int) * creditChildMonth
  let spouseTaxCredit := if spouse then 12 * creditSpouseMonth else 0
  let aguinaldoExempt := if aguinaldo then divR .halfUp (pos wage) paymentsWithAguinaldo else 0
  { salary := sNet, salaryTax, pensionTax, profitTax, capitalTax, social, creditsUsed := used + min profit0 credY,
    taxBeforeCredits, childTaxCredit, spouseTaxCredit, aguinaldoExempt }

def out (args : List String) (c : HouseholdLine) : Out :=
  let aguinaldo := !(args.contains "--no-aguinaldo" || (c.bool? "noAguinaldo").getD false)
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let kids := c.childrenUnder 18
  let claimant : Nat := match c.adults with
    | [a, b] => if b.wages > a.wages || (b.wages == a.wages && b.pension > a.pension) then 1 else 0
    | _ => 0
  let rows := ((((c.adults.zip (sh c.interest)).zip (sh c.dividends)).zip (sh c.capitalGains)).zip (sh c.rentalIncome))
  let penShare (k : Nat) : Int :=
    match c.adults with
    | [a, b] =>
      let t0 := pos a.wages + pos a.selfEmployment
      let t1 := pos b.wages + pos b.selfEmployment
      let tot := t0 + t1
      if tot == 0 then 0 else
      let p0 := (pos c.pensionContributions * t0) / tot
      if k == 0 then p0 else pos c.pensionContributions - p0
    | _ => pos c.pensionContributions
  let charShare (k : Nat) : Int :=
    match c.adults with
    | [a, b] =>
      let t0 := pos a.selfEmployment
      let t1 := pos b.selfEmployment
      let tot := t0 + t1
      if tot == 0 then 0 else
      let c0 := (pos c.charitable * t0) / tot
      if k == 0 then c0 else pos c.charitable - c0
    | _ => pos c.charitable
  let ps := rows.zipIdx.map fun (((((a, i), d), g), r), k) =>
    person aguinaldo a.wages a.pension a.selfEmployment i d g r (if k == claimant then kids else 0)
      -- DE 43198-H arts. 25, 58: «demostrar ... su condición de casado»; an explicit false excludes the spouse credit.
      (k == claimant && c.married && n == 2 && (c.bool? "crSpouseCreditClaimed").getD true) (penShare k) (charShare k)
  let cedulas : List Cedula :=
    [⟨"salary", 0, fun _ => sumInts (ps.map (·.salaryTax))⟩, ⟨"pension", 0, fun _ => sumInts (ps.map (·.pensionTax))⟩,
     ⟨"profits", 0, fun _ => sumInts (ps.map (·.profitTax))⟩, ⟨"capital", 0, fun _ => sumInts (ps.map (·.capitalTax))⟩]
  let unsup :=
    (if c.foreignIncome != 0 then ["foreignIncome: not taxed (territorial source, Ley 7092 art. 1); excluded"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as renta imponible (art. 15 c); CCSS contributions of independents (scale set by the Junta Directiva) not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: 15 % on the gain (art. 31 ter); the 2,25 % option on assets held before the chapter took effect and the art. 28 bis exemptions not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: each payer applies the monthly scale separately (reading); special-regime pension contributions not modelled"] else []) ++
    (if c.charitable != 0 && !(c.adults.any (·.selfEmployment > 0)) then ["charitable: Ley 7092 art. 8 q) 10 % deduction applies to Title I lucrative activities only, not Title II salary tax"] else [])
  Out.make c "CR" "CRC" (cedularTotal cedulas) (employeeSocial := sumInts (ps.map (·.social)))
    (detail := (cedularDetail cedulas).map (fun (k, v) => Out.d (k ++ "Tax") v) ++
               [Out.d "monthlySalary" (sumInts (ps.map (·.salary))), Out.d "creditsUsed" (sumInts (ps.map (·.creditsUsed))),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.taxBeforeCredits))),
                Out.d "childTaxCredit" (sumInts (ps.map (·.childTaxCredit))),
                Out.d "spouseTaxCredit" (sumInts (ps.map (·.spouseTaxCredit))),
                Out.d "totalTaxCredits" (sumInts (ps.map fun p => p.childTaxCredit + p.spouseTaxCredit)),
                Out.d "aguinaldoExempt" (sumInts (ps.map (·.aguinaldoExempt))),
                Out.dBool "aguinaldoIncluded" aguinaldo,
                Out.d "taxableIncome" (sumInts (ps.map fun p => 12 * p.salary)) ])
    (unsupported := unsup)

def country : Country :=
  { code := "CR", name := "Costa Rica (impuesto al salario, utilidades, rentas de capital)", currency := "CRC",
    -- Y2026 (builder 2)
    year := "2026", compute := out [], computeWith := out }

-- Ley 7092 art. 15 c) mixed wage + SE exempt-band offset (2026: SE exempt 6.244.000):
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 13000000 0 4000000 0 0 0 0 0 false).profitTax == 400000
#guard (person true 2600000 0 4000000 0 0 0 0 0 false).profitTax == 15600
#guard (person true 0 0 4000000 0 0 0 0 0 false).profitTax == 0
-- Ley 7092 art. 32 ch) & art. 34 (2026): pension 12.000.000/yr = 1.000.000/mo -> (1.000.000-918.000)*10%=8.200/mo; credits 1.710+2.590=4.300 -> 12*3.900=46.800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 0 12000000 0 0 0 0 0 1 true).pensionTax == 46800

-- Ley 7983 art. 71 (2026, 10 % cap): wage 26.000.000 (sal12=24.000.000), penContrib 3.000.000 -> cap 2.400.000 -> sNet=1.800.000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 26000000 0 0 0 0 0 0 0 false 3000000 0).salary == 1800000
-- Ley 7092 art. 8 q) (2026, 10 % cap on SE net income): se 10.000.000, charitable 2.000.000 -> seNet 9.000.000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 0 0 10000000 0 0 0 0 0 false 0 2000000).profitTax == (profitScale.tax Rule.unitHalfUp 9000000)


-- Ley 7092 arts. 32-34: taxBeforeCredits equals gross tax before art. 34 credits (salaryTax + creditsUsed)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 13000000 0 0 0 0 0 0 1 true).taxBeforeCredits == (person true 13000000 0 0 0 0 0 0 1 true).salaryTax + (person true 13000000 0 0 0 0 0 0 1 true).creditsUsed

-- Ley 7092 art. 34 i/ii (DE 45333-H art. 2) & art. 35 b (aguinaldo) on 2026 key:
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person true 10340494 0 0 0 0 0 0 2 true).childTaxCredit == 41040
#guard (person true 10340494 0 0 0 0 0 0 2 true).spouseTaxCredit == 31080
#guard (person true 10340494 0 0 0 0 0 0 2 true).aguinaldoExempt == 795423
#guard (person false 10340494 0 0 0 0 0 0 2 true).aguinaldoExempt == 0

end CrTax26

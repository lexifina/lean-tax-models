import SiGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# SI 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Finančna uprava RS (FURS), brochure "Prispevki za socialno varnost" (2025 edition, with the long-term-care contribution from 1 July 2025), `central/si/refs/fu_Brosura_prispevki.doc` (kept by the 1.x model), section 2.2 table.
* 2.2 Vrste in stopnje prispevkov (delavci v delovnem razmerju), Stopnja prispevka delodajalca: "za pokojninsko in invalidsko zavarovanje 8,85 %; za zdravstveno zavarovanje 6,56 %; za dolgotrajno oskrbo** 1,00 %; za starševsko varstvo 0,10 %; za primer brezposelnosti 0,06 %; za poškodbe pri delu in poklicne bolezni 0,53 %; Skupaj 17,10 %"
* "**Prispevek se plačuje za obdobje od 1. julija 2025 dalje."
-/

namespace SiGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "Prispevek za pokojninsko in invalidsko zavarovanje (delodajalec)", sched := Schedule.flat 885, ceiling := -1 }) ⟨"SiGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Prispevek za zdravstveno zavarovanje (delodajalec)", sched := Schedule.flat 656, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := { name := "Prispevek za poškodbe pri delu in poklicne bolezni", sched := Schedule.flat 53, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { name := "Prispevek za starševsko varstvo (delodajalec)", sched := Schedule.flat 10, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := { name := "Prispevek za primer brezposelnosti (delodajalec)", sched := Schedule.flat 6, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide
def c5 : Contribution := Contribution.withContribId ( { name := "Prispevek za dolgotrajno oskrbo (delodajalec, od 1. 7. 2025)", sched := Schedule.flat 50, ceiling := -1 }) ⟨"SiGlobal.Social.c5"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c5_valid : TaxKernel.Contribution.wf c5 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "FURS 2025: 8,85 % (ZPIZ-2)"),
   (c1, .sscEmployer, "FURS 2025: 6,56 % (ZZVZZ)"),
   (c2, .sscEmployer, "FURS 2025: 0,53 % (ZZVZZ)"),
   (c3, .sscEmployer, "FURS 2025: 0,10 %"),
   (c4, .sscEmployer, "FURS 2025: 0,06 %"),
   (c5, .sscEmployer, "ZDOsk-1; FURS 2025: 1,00 % od 1. julija 2025 (6 of 12 months: 0,50 % of the year's pay)")]

/- Slovenia national, 2025/2026.
ZPIZ-2 čl. 156, NPB26 (28.12.2023-31.12.2025), NPB27 (from 01.01.2026):
https://pisrs.si/pregledPredpisa?id=ZAKO6280
"oproščeni plačila prispevkov delodajalcev v višini 30 % ... ki so dopolnili 60 let starosti".
FURS employment guidance §7.1 excludes supplementary employment, foreign-employer
insurance and income outside ordinary employment. Exclusions are asserted by
siEmployerPizReliefExcluded. At age 60, the eligible wage base must be supplied;
older ages use ordinary full-year wages. Variable eligible pay can be supplied.
Held official source hashes: jobs/ownsi/employer_age_sources.json.
-/
def olderEmployeeBase (r : Lean.Json) (age : Nat) (base : Int) : Int :=
  if age < 60 || TaxKernel.K.«siEmployerPizReliefExcluded».bool r false then 0 else
  max 0 (min base (TaxKernel.K.«siEmployerPizReliefBase».int r (if age > 60 then base else 0)))

/-- ZPIZ-2 čl. 156: "v višini 30 %"; exemption affects employer pension insurance only. -/
def olderEmployeeAmount (c : Contribution) (eligible base : Int) : Int :=
  if !c.isContrib c0 || eligible <= 0 then c.amount base else
  let grossCents := c.amount (base * 100)
  let reliefCents := (c.amount (eligible * 100) * 30 + 50) / 100
  (max 0 (grossCents - reliefCents) + 50) / 100

/- Slovenia national, 2025/2026.
ZPIZ-2 čl. 144(4): "Najnižja ... osnova ... znesek 60 % ... povprečne ... plače".
FURS employment guide §5.2.1: January-February uses the prior-prior year PP;
from March the prior-year PP, proportional to insured hours.
Official FURS monthly workbooks: "Povprečna mesečna bruto plača za leto 2023
(PP): 2.220,95 EUR"; "... za leto 2024 ... 2.394,92 EUR";
"... za leto 2025 ... 2.536,03 EUR". Values are cents below.
URLs, periods and hashes: jobs/ownsi/employer_minimum_sources.json.
siEmploymentShare supplies actual insured hours as percent of full time (0-100 %).
For this annual ordinary-employment profile, twelve evenly paid periods are used
with full-time (100 %) default when siEmploymentShare is omitted or negative;
explicit 0-100 % prorates the floor, and siEmployeeMinimumAnnual=false disables it.
-/
def minimumProfile (r : Lean.Json) (y : Nat) : Bool :=
  -- ZPIZ-2 čl. 144(4), FURS §5.2.1: minimum applies to ordinary full-time employment (100 % default),
  -- prorated when siEmploymentShare is given (0-100 %), or disabled when siEmployeeMinimumAnnual is false.
  TaxKernel.K.«siEmployeeMinimumAnnual».bool r true && (y == 2025 || y == 2026)

def employeeMinimumMonth (r : Lean.Json) (y month : Nat) : Int :=
  let pp : Int := if y == 2025 then (if month < 2 then 222095 else 239492)
                  else (if month < 2 then 239492 else 253603)
  let full := (pp * 60 + 50) / 100  -- čl. 144(4): "60 %"
  let rawShare := TaxKernel.K.«siEmploymentShare».int r (-1)
  let share := if rawShare < 0 then 100 else min 100 rawShare
  (full * share + 50) / 100

def equalMonthlyPay (base : Int) (month : Nat) : Int :=
  let cents := max 0 base * 100
  cents / 12 + (if (month : Int) < cents % 12 then 1 else 0)

def minimumMonthlyBase (r : Lean.Json) (y : Nat) (base : Int) (month : Nat) : Int :=
  max (equalMonthlyPay base month) (employeeMinimumMonth r y month)

def minimumShortfall (r : Lean.Json) (y : Nat) (base : Int) (month : Nat) : Int :=
  max 0 (minimumMonthlyBase r y base month - equalMonthlyPay base month)

def minimumAnnualBase (r : Lean.Json) (y : Nat) (base : Int) : Int :=
  ((List.range 12).map (minimumMonthlyBase r y base)).foldl (· + ·) 0

def minimumAnnualGap (r : Lean.Json) (y : Nat) (base : Int) : Int :=
  ((List.range 12).map (minimumShortfall r y base)).foldl (· + ·) 0

def useEmployeeMinimum (r : Lean.Json) (y : Nat) (base : Int) : Bool :=
  minimumProfile r y && minimumAnnualGap r y base > 0

def monthlyEmployerContribution (c : Contribution) (y month : Nat) (base : Int) : Int :=
  let sched := if c.isContrib c5 then
    Schedule.flat (if y == 2026 || month >= 6 then 100 else 0) else c.sched
  sched.tax Rule.unitHalfUp base

def olderMinimumEligible (r : Lean.Json) (age : Nat) (base : Int) : Int :=
  if age < 60 || TaxKernel.K.«siEmployerPizReliefExcluded».bool r false then 0 else
  let requested := match r.getObjVal? TaxKernel.K.«siEmployerPizReliefBase».name with
    | .ok _ => TaxKernel.K.«siEmployerPizReliefBase».int r 0 * 100
    | .error _ => if age > 60 then base else 0
  max 0 (min base requested)

def minimumOrdinaryAmount (c : Contribution) (r : Lean.Json) (age y : Nat) (base : Int) : Int :=
  let gross := ((List.range 12).map fun m =>
    monthlyEmployerContribution c y m (minimumMonthlyBase r y base m)).foldl (· + ·) 0
  let eligible := olderMinimumEligible r age (minimumAnnualBase r y base)
  let relief := if c.isContrib c0 then
    ((c.sched.tax Rule.unitHalfUp eligible) * 30 + 50) / 100 else 0
  (max 0 (gross - relief) + 50) / 100

/-- FURS §5.2.1/§2.3, ZPIZ-2 čl. 152: employer pays employee PIZ, ZZ, DO on the shortfall.
§2.2: "za pokojninsko ... 15,50 %"; "za zdravstveno ... 6,36 %";
"za dolgotrajno oskrbo ... 1,00 %", "od 1. julija 2025 dalje". -/
def employeeShortfallAmount (kind : Nat) (r : Lean.Json) (y : Nat) (base : Int) : Int :=
  let total := ((List.range 12).map fun m =>
    let rate := if kind == 0 then 1550 else if kind == 1 then 636
                else if y == 2026 || m >= 6 then 100 else 0
    (Schedule.flat rate).tax Rule.unitHalfUp (minimumShortfall r y base m)).foldl (· + ·) 0
  (total + 50) / 100

def minimumHouseholdCharges (cs : List (Contribution × Oecd × String)) (r : Lean.Json)
    (age y : Nat) (base : Int) (i : Nat) : List Charge :=
  let ordinary := cs.map fun (c, o, st) =>
    charge o c.name ((minimumAnnualBase r y base + 50) / 100) id
      (fun _ => minimumOrdinaryAmount c r age y base)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := st ++ "; ZPIZ-2 čl. 144(4), 156; monthly minimum and declared insured hours")
  let transferred := ([0, 1, 2] : List Nat).map fun k =>
    let name := if k == 0 then "Prispevek zavarovanca za PIZ od razlike (delodajalec)"
                else if k == 1 then "Prispevek zavarovanca za ZZ od razlike (delodajalec)"
                else "Prispevek zavarovanca za DO od razlike (delodajalec)"
    charge .sscEmployer name ((minimumAnnualGap r y base + 50) / 100) id
      (fun _ => employeeShortfallAmount k r y base)
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := "ZPIZ-2 čl. 144(4), 152; FURS employment §5.2.1 and contribution guide §2.2-2.3: employee PIZ/ZZ/DO shortfall paid by employer")
  ordinary ++ transferred

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let rawAdult := ((TaxKernel.K.«adults».arr g.household.raw).toList).getD i Lean.Json.null
    let eligible := olderEmployeeBase rawAdult a.age a.wages
    if useEmployeeMinimum rawAdult 2025 a.wages then
      minimumHouseholdCharges contribs rawAdult a.age 2025 a.wages i
    else contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => olderEmployeeAmount c eligible x)
        (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st ++ (if c.isContrib c0 && eligible > 0 then "; ZPIZ-2 čl. 156: employer PIZ exemption 30 %" else ""))

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["SI 2200/3000: FURS brochure, 2025 (long-term care from 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["employer minimum base defaults to full-time 12-month pay (prorate with siEmploymentShare, disable with siEmployeeMinimumAnnual=false); employee parental/unemployment shortfall is not modelled; long-term care taken as 1 % on half the year's pay (evenly paid)"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 4425
#guard c0.amount 200000 == 17700
#guard c1.amount 50000 == 3280
#guard c1.amount 200000 == 13120
#guard c2.amount 50000 == 265
#guard c2.amount 200000 == 1060
#guard c3.amount 50000 == 50
#guard c3.amount 200000 == 200
#guard c4.amount 50000 == 30
#guard c4.amount 200000 == 120
#guard c5.amount 50000 == 250
#guard c5.amount 200000 == 1000

end SiGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/zpsv_npb14_pisrs.txt: "ninsko in invalidsko zavarovanje 8. člen Prispevek za pokojninsko in invalidsko zavarovanje plačujejo: - zavarovanci po stopnji 15,50% - delodajalci po stopnji 8,85% 9. člen (črtan) 10. člen Prispevek", quoted; PIZ delodajalec 8,85 %): earnings 10,000 and 50,000, below any ceiling, bear 885 and 4,425
#guard SiGlobal.Social.c0.amount 10000 == 885
#guard SiGlobal.Social.c0.amount 50000 == 4425
-- provenance: statute (law/zpiz2_npb27_20261211.txt: "ih stroškov v zvezi z uveljavljanjem zdravstvenih storitev, pogrebnino in posmrtnino. Prispevek zavarovanca po stopnji 6,36 %, prispevek delodajalca po stopnji 6,56 % ter prispevek za poškodbo pri del", quoted; ZZ delodajalec 6,56 %): earnings 10,000 and 50,000, below any ceiling, bear 656 and 3,280
#guard SiGlobal.Social.c1.amount 10000 == 656
#guard SiGlobal.Social.c1.amount 50000 == 3280
-- provenance: statute (law/zpiz2_npb27_20261211.txt: "stvenih storitev, pogrebnino in posmrtnino. Prispevek zavarovanca po stopnji 6,36 %, prispevek delodajalca po stopnji 6,56 % ter prispevek za poškodbo pri delu 0,53 % plačuje Republika Slovenija od os", quoted; poškodbe pri delu 0,53 %): earnings 10,000 and 50,000, below any ceiling, bear 53 and 265
#guard SiGlobal.Social.c2.amount 10000 == 53
#guard SiGlobal.Social.c2.amount 50000 == 265
-- provenance: statute (law/zpsv_npb14_pisrs.txt: ". člena ZZZ po stopnji 0,20% 4. Prispevki za zaposlovanje 14. člen Prispevek za zaposlovanje plačujejo: - zavarovanci po stopnji 0,14% - delodajalci po stopnji 0,06% IV. SKUPNE DOLOČBE 15. člen ( deln", quoted; zaposlovanje delodajalec 0,06 %): earnings 10,000 and 50,000, below any ceiling, bear 6 and 30
#guard SiGlobal.Social.c4.amount 10000 == 6
#guard SiGlobal.Social.c4.amount 50000 == 30
-- B3 social statute tests: end

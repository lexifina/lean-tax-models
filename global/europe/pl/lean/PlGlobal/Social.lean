import PlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# PL 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Dz.U. 2025 poz. 350 (tekst jednolity ustawy z 13.10.1998 o systemie ubezpieczeń społecznych, api.sejm.gov.pl ELI PDF, `pl/law/sus_tj2025.pdf`) and M.P. 2024 poz. 1051 (`pl/law/mp2024_1051_ograniczenie.pdf`).
* art. 22 ust. 1: "1) 19,52 % podstawy wymiaru – na ubezpieczenie emerytalne ...; 2) 8,00 % podstawy wymiaru – na ubezpieczenia rentowe; 3) 2,45 % podstawy wymiaru – na ubezpieczenie chorobowe; 4) od 0,40 % do 8,12 % podstawy wymiaru – na ubezpieczenie wypadkowe"
* art. 16 ust. 1: emerytalne "finansują z własnych środków, w równych częściach, ubezpieczeni i płatnicy składek"; ust. 1b: rentowe "w wysokości 1,5 % podstawy wymiaru ubezpieczeni i w wysokości 6,5 % podstawy wymiaru płatnicy składek"
* M.P. 2024 poz. 1051: "kwota ograniczenia rocznej podstawy wymiaru składek na ubezpieczenia emerytalne i rentowe w roku 2025 wynosi 260 190 zł"
-/

namespace PlGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Składka na ubezpieczenie emerytalne (płatnik)", sched := Schedule.flat 976, ceiling := 260190 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Składka na ubezpieczenia rentowe (płatnik)", sched := Schedule.flat 650, ceiling := 260190 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "ustawa o systemie ubezpieczeń społecznych art. 22 ust. 1 pkt 1 (19,52 %), art. 16 ust. 1 (w równych częściach), art. 19 ust. 1; M.P. 2024 poz. 1051: 260 190 zł"),
   (c1, .sscEmployer, "ustawa o systemie ubezpieczeń społecznych art. 22 ust. 1 pkt 2 (8,00 %), art. 16 ust. 1b (6,5 % płatnicy), art. 19 ust. 1; M.P. 2024 poz. 1051")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/-- Accident Act arts.28(1)-(4),33(3), Dz.U.2025poz257:
https://api.sejm.gov.pl/eli/acts/DU/2025/257/text/O/D20250257.pdf
Small payers and payers outside REGON: half maximum group rate3.33%, rounded
to1.67% under Regulation6(2), Dz.U.2022poz740;2024poz451 annex.
https://api.sejm.gov.pl/eli/acts/DU/2024/451/text.html
The2025poz1292 amendment changes PKD/form notes, not rates.
The insured-count input is the statutory count, not a calculated payroll average.
Household headline assumes a small payer; company headcount is the default
insured-count proxy. Larger registered payers require their assessed rate. -/
def accidentRate2025 (g : CanonGlobal) : Option Int :=
  if g.year != 2025 then none else
  let n := (g.raw.getObjValAs? Nat "plAccidentInsuredCount").toOption.getD
    (if g.entity == .company then max 1 g.company.employees else 1)
  let exempt := (g.raw.getObjValAs? Bool "plAccidentRegonExempt").toOption.getD false
  if n <= 9 || exempt then some 167 else
  match (g.raw.getObjValAs? Int "plAssessedAccidentRateBp").toOption with
  | some r => if 40 <= r && r <= 812 then some r else none
  | none => none

/-- SUS art.16(3): payer finances all; art.20(1)-(2): same wage base as
pension/disability, without the art.19 annual cap. Ordinary employee wages.
https://api.sejm.gov.pl/eli/acts/DU/2025/350/text/O/D20250350.pdf -/
def accidentCharges2025 (g : CanonGlobal) : List Charge :=
  match accidentRate2025 g with
  | none => []
  | some r =>
    let st := "Accident Act28/33, Dz.U.2025poz257; Regulation6(2)/Annex2024poz451: small/nonREGON1.67%, otherwise supplied assessed rate; SUS16(3),20(1)-(2): employer, uncapped"
    if g.entity == .company then
      if g.company.payroll <= 0 then [] else
      [charge .sscEmployer "Składka na ubezpieczenie wypadkowe (płatnik)" g.company.payroll pos
        (fun b => divR .down (r * b) BP) (event := "payroll") (level := .social) (statute := st)]
    else
      (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
        charge .sscEmployer "Składka na ubezpieczenie wypadkowe (płatnik)" a.wages pos
          (fun b => divR .down (r * b) BP) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st)

/-- 2025 employment funds, ordinary full-year employment.
Market/EmploymentServicesAct2025 arts.259-265 (effective1June), BudgetAct2025 arts.25-27:
https://api.sejm.gov.pl/eli/acts/DU/2025/620/text/O/D20250620.pdf
https://api.sejm.gov.pl/eli/acts/DU/2025/63/text/O/D20250063.pdf
FP1%, FS1.45% share uncapped pension wage base and monthly minimum4666;
FSAct4 imports FP rules. FGSP0.10% has no minimum and no annual cap:
ClaimsProtectionAct9-10,29; age and temporary relief in9a-9c.
https://api.sejm.gov.pl/eli/acts/DU/2024/1848/text/O/D20241848.pdf
https://api.sejm.gov.pl/eli/acts/DU/2025/433/text/O/D20250433.pdf
https://api.sejm.gov.pl/eli/acts/DU/2024/1362/text.html
FP and FGSP finance employment benefits (2200); FS finances general support
under FSAct1 without an individual contribution entitlement (3000).
All included workers share supplied employer/relief/sex facts; household ages
remain individual. With no sex fact the headline worker is male. Company age
defaults40. Ages/status are constant all year; monthly changes are not inferred. -/
-- Labour Market Act art. 259 ust. 2: an active ordinary trade supplies a compulsory
-- pension/disability base for the same person when employment is below the monthly minimum.
def ordinaryTradeMeetsFundsMinimum (g : CanonGlobal) (i : Nat) (a : Adult) : Bool :=
  let aj := (TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null
  let activity := (aj.getObjValAs? String "businessActivity").toOption.getD ""
  let zus := (aj.getObjValAs? String "plZus").toOption.getD "standard"
  activity != "" && zus == "standard" && a.pension == 0 &&
    !TaxKernel.K.«businessSuspended».bool aj && !TaxKernel.K.«plBusinessSuspended».bool aj

def employmentFunds2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then [] else
  let female := (g.raw.getObjValAs? Bool "plFundsFemale").toOption.getD false
  let temporary := (g.raw.getObjValAs? Bool "plFundsTemporaryExemption").toOption.getD false
  let disabled := (g.raw.getObjValAs? Bool "plFpDisabledEmployerExemption").toOption.getD false
  let covered := (g.raw.getObjValAs? Bool "plFgspCoveredEmployer").toOption.getD true
  let aggregateMinimum := (g.raw.getObjValAs? Bool "plFpAggregateMinimumMet").toOption.getD false
  let ageLimit : Nat := if female then 55 else 60
  let make := fun (w : Int) (age : Nat) (n : Int) (event : String) (tradeMinimum : Bool) =>
    if w <= 0 || age >= ageLimit || temporary then [] else
    let basis := pos w
    let fp := if !disabled && (aggregateMinimum || tradeMinimum || basis >= 12 * 4666) then
      [charge .sscEmployer "Fundusz Pracy" (n * basis) id
        (fun _ => n * divR .down (100 * basis) BP) (event := event) (level := .social) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "2025MarketAct259-265; Budget2025art25: FP1%, uncapped ordinary wagebase, monthlyminimum4666, age55female/60male and statutory reliefs"),
       -- Art. 1 ust. 1, art. 3 ust. 1 pkt 1, art. 4 ust. 1 FS Act: "Fundusz Solidarnościowy ... ma na celu wsparcie";
       -- "Do obowiązkowych składek na Fundusz stosuje się odpowiednio przepisy dotyczące obowiązkowych składek na Fundusz Pracy."
       charge .payroll "Fundusz Solidarnościowy" (n * basis) id
        (fun _ => n * divR .down (145 * basis) BP) (event := event) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "FSAct1/3/4, Dz.U.2024poz1848; Budget2025art26:1.45%, FP base and exemptions")]
      else []
    let fgsp := if covered then
      [charge .sscEmployer "Fundusz Gwarantowanych Świadczeń Pracowniczych" (n * basis) id
        (fun _ => n * divR .down (10 * basis) BP) (event := event) (level := .social) (bearer := if g.entity == .company then .entity else .employer)
        (statute := "ClaimsProtectionAct9-10,29, Dz.U.2025poz433; Budget2025art27:0.10%, uncapped, no minimum; age and9a-9c exemptions")]
      else []
    fp ++ fgsp
  if g.entity == .company then
    let n : Int := max 1 (g.company.employees : Int)
    let age := (g.raw.getObjValAs? Nat "plFundsEmployeeAge").toOption.getD 40
    make (pos g.company.payroll / n) age n "payroll" false
  else
    g.household.adults.zipIdx.flatMap fun (a, i) =>
      make a.wages a.age 1 s!"adult {i + 1}" (ordinaryTradeMeetsFundsMinimum g i a)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer, .payroll],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ accidentCharges2025 g ++ employmentFunds2025 g }]

def absent : List Absent :=
  []

def notes : List String := ["PL 2200/3000: Dz.U. 2025 poz. 350 (tekst jednolity of 14.2.2025); M.P. 2024 poz. 1051"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.year != 2025 then
    (if g.household.adults.any (fun a => 0 < a.wages) then ["ubezpieczenie wypadkowe (0,40-8,12 %, by the payer's risk category), Fundusz Pracy (2,45 %), FGŚP (0,10 %) and FEP not modelled (their acts not read)"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  else
    (if g.household.adults.any (fun a => 0 < a.wages) then ["FEP not modelled (its act not read)"] else [])
    ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
    ++ ["2025 accident insurance: household headline assumes small payer; company employees proxy the statutory insured count unless plAccidentInsuredCount is supplied. REGON exemption may be declared. Larger registered payers need plAssessedAccidentRateBp; ordinary employee wage base, no annual cap. Monthly payroll rounding and special insured categories are not represented."]
    ++ ["2025 FP1% and FS1.45% require monthly aggregate pension-base minimum4666; plFpAggregateMinimumMet declares satisfaction from other jobs. FGSP0.10% has no minimum; ordinary private covered employer is assumed unless plFgspCoveredEmployer=false. Male headline unless plFundsFemale=true; household ages individual, company plFundsEmployeeAge defaults40. plFundsTemporaryExemption declares a qualifying12/36month relief period; plFpDisabledEmployerExemption declares art264 relief. All statuses apply all year and all included workers; partialmonths, mixed employer facts and special insured categories need further inputs. FS is reported separately as3000payroll; FP/FGSP as2200."]


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 4880
#guard c0.amount 200000 == 19520
#guard c1.amount 50000 == 3250
#guard c1.amount 200000 == 13000

end PlGlobal.Social

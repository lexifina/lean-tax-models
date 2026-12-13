import EsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# ES 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/ESTax/Params.lean`, vendored, sha256 in VENDORED.sha256): Orden PJC/178/2025 (cotización 2025).
* ESTax.Params `ssEmployer`: "Employer shares ...: CC 23,60 %, desempleo 5,50 %, FP 0,60 %, MEI 0,67 % (same Orden)"
* `baseMaxima`: Orden PJC/178/2025 arts. 1-2 "tope máximo 4.909,50 euros mensuales" (annual 58 914 €)
-/

namespace EsGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Contingencias comunes (empresa)", sched := Schedule.flat 2360, ceiling := 58914 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := { name := "Desempleo (empresa)", sched := Schedule.flat 550, ceiling := 58914 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := { name := "Formación profesional (empresa)", sched := Schedule.flat 60, ceiling := 58914 }

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { name := "MEI (empresa)", sched := Schedule.flat 67, ceiling := 58914 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Orden PJC/178/2025: CC 23,60 % empresa; tope 4.909,50 €/mes"),
   (c1, .sscEmployer, "Orden PJC/178/2025: desempleo 5,50 % empresa"),
   (c2, .sscEmployer, "Orden PJC/178/2025: FP 0,60 % empresa"),
   (c3, .sscEmployer, "Orden PJC/178/2025 art. 17 bis: MEI 0,67 % empresa")]

/-- Orden PJC/178/2025 arts.1-4,16,17,33:
https://www.boe.es/eli/es/o/2025/02/25/pjc178
Ordinary monthly General Regime, annual earnings including prorated extra payments,
no overtime. Explicit full-year/full-time facts enable monthly contribution floors.
Groups1-7 are monthly occupational categories; special systems require separate facts. -/
def commonFloorCents (group : Nat) : Int :=
  if group == 1 then 2314800 else if group == 2 then 1919520
  else if group == 3 then 1670040 else if group >= 4 && group <= 7 then 1657440 else 0

def officeEmployerEligible (g : CanonGlobal) (w common professional it ims : Int) : Bool :=
  let flag := fun name => (g.raw.getObjValAs? Bool name).toOption.getD false
  let group := (g.raw.getObjValAs? Nat "esContributionGroup").toOption.getD 0
  let monthly := professional / 12
  let monthlyProfile := group >= 1 && group <= 7 &&
    ["esEmployerFinalMonthlyCashBase", "esEmployerSingleFullCalendarEmployment", "esFullYearFullTime",
     "esEmployerOfficeTariffConfirmed"].all flag && professional % 12 == 0 &&
    monthly * it % BP == 0 && monthly * ims % BP == 0
  let finalBase := (g.raw.getObjValAs? Int "esEmployerOfficeAnnualBase").toOption == some w
  if g.entity == .company || g.household.adults.length != 1 ||
      !(["esEmployerMonthlyOfficeOrdinary", "esEmployerOfficeExclusive", "esEmployerOfficeOnlyAtPremises",
         "esEmployerOfficeNoActivityRisk"].all flag) ||
      ["esEmployerTemporaryStandard", "esEmployerForeignCoverage", "esEmployerSpecialSystem",
       "esEmployerContributionIncentive", "esEmployerOvertime", "esEmployerPartialYear",
       "esEmployerVariableMonthlyBase", "esEmployerOtherEmployment", "esEmployerSuspension"].any flag ||
      g.household.adults.any (fun a => a.age < 18 || a.age >= 65 || a.selfEmployment != 0 || a.pension != 0) ||
      w <= 0 || common != w * 100 || professional != w * 100 then false
  else monthlyProfile || (finalBase && (g.raw.getObjValAs? Bool "esEmployerOfficeTariffConfirmed").toOption != some false)

def officeEmployerCharges (eligible : Bool) (w professional carry : Int) (ev : String)
    (it ims : Int) (statute : String) : List Charge :=
  if !eligible then [] else
    [charge .sscEmployer "Accidentes de trabajo y enfermedades profesionales (empresa)" w id
      (fun _ => divR .down (carry + (it + ims) * professional) 1000000)
      (event := ev) (level := .social) (bearer := .employer) (statute := statute)]

def employerFloorCents (g : CanonGlobal) (adultIndex : Option Nat) (byGroup : Nat → Int) (ordinaryMinimum : Int) : Int :=
  let rootFull := (g.raw.getObjValAs? Bool "esFullYearFullTime").toOption.getD false
  let rootGroup := (g.raw.getObjValAs? Nat "esContributionGroup").toOption.getD 0
  match adultIndex with
  | none => if rootFull then byGroup rootGroup else 0
  | some index =>
    let adult := (TaxKernel.K.«adults».arr g.household.raw).toList.getD index Lean.Json.null
    let full := (adult.getObjValAs? Bool "esFullYearFullTime").toOption.getD rootFull
    let group := (adult.getObjValAs? Nat "contributionGroup").toOption.getD rootGroup
    if !full then 0 else if (adult.getObjValAs? Bool "esFullYearFullTime").toOption == some true then
      max ordinaryMinimum (byGroup group) -- PJC/178/2025 and PJC/297/2026 arts. 2–3: an individual full-year worker has a lower bound before the occupation is known.
    else byGroup group

structure EmployerHourlyBases where
  common : Int
  professional : Int

def employerHourlyBases (g : CanonGlobal) (adultIndex : Option Nat) (pay : Int)
    (hourly : Option Nat → Int) : Option EmployerHourlyBases := do
  let index ← adultIndex
  let adult ← (TaxKernel.K.«adults».arr g.household.raw).toList[index]?
  let employee ← g.household.adults[index]?
  let flagged := fun key => boolField g.raw key || boolField adult key
  guard (g.entity != .company && employee.age ≥ 18 && employee.age < 65 && pay > 0 &&
    ESTax.centsField adult "wages" == pay * 100 && employee.pension == 0 && employee.selfEmployment == 0 &&
    ESTax.ordinaryPlanTaxpayer adult && !(["esFullYearFullTime", "esEmployerPartialYear", "esEmployerVariableMonthlyBase",
      "esEmployerForeignCoverage", "esEmployerOtherEmployment", "esEmployerSpecialSystem", "esEmployerOvertime",
      "esEmployerContributionIncentive", "esEmployerSuspension", "esEmployerMonthlyOfficeOrdinary"].any flagged))
  let hours ← ESTax.optionalCentsField adult "hoursPerWeek"
  guard (hours > 0 && hours < 4000)
  let group := (ESTax.optionalGroupField adult "contributionGroup").orElse (fun _ => ESTax.optionalGroupField g.raw "esContributionGroup")
  guard (group.isSome || (!(adult.getObjVal? TaxKernel.K.«contributionGroup».name).isOk && !(g.raw.getObjVal? TaxKernel.K.«esContributionGroup».name).isOk))
  let floor := fun rate => divR .halfUp (rate * hours * 52) 100
  return ⟨floor (hourly group), floor (hourly none)⟩ -- PJC/178 and PJC/297 arts. 38.3, 39.1–2: «horas realmente trabajadas»; 52 regular weeks is the annual-profile assumption.

def employerHoursNote (bases : Option EmployerHourlyBases) : String :=
  match bases with
  | none => ""
  | some _ => "; arts. 38–39: reported weekly hours annualised over 52 regular weeks; lowest common floor if occupation unspecified"

def ordinaryPortions (annual : Bool) (pay : Int) (event : String) (payer : Bearer)
    (parts : List (String × Int × String)) : List Charge × Int := Id.run do
  let mut carry : Int := if annual then 500000 else 0
  let mut charges := #[]
  for (name, numerator, statute) in parts do
    let amount := carry + numerator
    let due := amount / 1000000
    carry := if annual then amount % 1000000 else 0
    charges := charges.push (charge .sscEmployer name pay id (fun _ => due)
      (event := event) (level := .social) (bearer := payer) (statute := statute))
  return (charges.toList, carry)

def ordinaryEmployer2025 (g : CanonGlobal) (w n : Int) (ev : String) (payer : Bearer)
    (adultIndex : Option Nat := none) : List Charge :=
  let professionalMinimum := 1657440 -- PJC/178/2025 art. 2.2: «sin que pueda ser inferior a 1.381,20 euros», for twelve months.
  let floor := employerFloorCents g adultIndex commonFloorCents professionalMinimum
  let hourly := employerHourlyBases g adultIndex w (ESTax.ssMinimumHourlyY ESTax.yp2025)
  let ceiling := 5891400 * n
  let common := min ceiling (max (pos w * 100) (max (floor * n) (hourly.elim 0 (·.common))))
  let professional := min ceiling (max (pos w * 100) (max (if floor > 0 then professionalMinimum * n else 0) (hourly.elim 0 (·.professional))))
  let temporary := (g.raw.getObjValAs? Bool "esEmployerTemporaryStandard").toOption.getD false
  let band1 := pos (min (pos w * 100) (6480540 * n) - 5891400 * n)
  let band2 := pos (min (pos w * 100) (8837100 * n) - 6480540 * n)
  let band3 := pos (pos w * 100 - 8837100 * n)
  let mk := fun (name : String) (cents bp : Int) (st : String) => (name, bp * cents, st ++ employerHoursNote hourly)
  let office := officeEmployerEligible g w common professional 80 70 -- Ley 42/2006 DA 4, cuadro II(a): «Personal en trabajos exclusivos de oficina. 0,80 0,70 1,50».
  let finalOffice := office && (g.raw.getObjValAs? Int "esEmployerOfficeAnnualBase").toOption == some w
  let cappedWorker := adultIndex.isSome && common == ceiling && professional == ceiling -- PJC/178/2025 arts. 2, 4, 16–17, 33: both bases at «4.909,50 euros mensuales» independently of group.
  let (ordinary, remainder) := ordinaryPortions (floor > 0 || hourly.isSome || finalOffice || cappedWorker) w ev payer [
   mk "Contingencias comunes (empresa)" common 2360 "PJC/178/2025 arts.1-4: employer23.60%, monthly group base",
   mk "Desempleo (empresa)" professional (if temporary then 670 else 550)
     "PJC/178/2025 art.33(2)(a): employer5.50%; declared ordinary fixed-term6.70%, excluding listed reduced-rate categories",
   mk "Formacion profesional (empresa)" professional 60 "PJC/178/2025 art.33(2)(c): employer0.60%",
   mk "MEI (empresa)" common 67 "PJC/178/2025 art.16: employer0.67% on common-contingency base",
   mk "FOGASA (empresa)" professional 20 "PJC/178/2025 art.33(2)(b): employer0.20%, ordinary General Regime"]
  ordinary ++
   [flatCharge .sscEmployer "Cotizacion adicional de solidaridad (empresa)"
     (divR .down (remainder + 77 * band1 + 83 * band2 + 98 * band3) 1000000) -- PJC/178/2025 art. 17.1: include the additional contribution before projecting annual employer dues to whole euros.
     (event := ev) (level := .social) (bearer := payer)
     (statute := "PJC/178/2025 art.17(1): employer0.77/0.83/0.98% above monthly4909.50/5400.45/7364.25; annual steady earnings")] ++
  officeEmployerCharges office w professional (if finalOffice then remainder else 0) ev 80 70
    "PJC/178/2025 art. 4(b); Ley 42/2006 DA 4, cuadro II(a), dos.3.ª y tres: IT 0,80 %, IMS 0,70 %"

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if g.year == 2025 then ordinaryEmployer2025 g a.wages 1 s!"adult {i + 1}" .employer (some i) else
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  if g.year == 2025 then ordinaryEmployer2025 g g.company.payroll n "payroll" .entity else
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

def notes : List String := ["ES 2200/3000: Orden PJC/178/2025 (2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.year == 2025 then ["Ordinary General Regime: accident tariffs, special systems, overtime and individual contribution incentives remain uncomputed unless separately declared and supported. Full-year monthly floors and ordinary household part-time hourly estimates are distinct. esEmployerTemporaryStandard means the 6.70% category excluding art. 33 reduced-rate cases. Company employees share these facts and equal pay; absent headcount retains the one-worker assumption."]
   else if g.entity == .household then ["accidentes de trabajo (tarifa by activity), FOGASA 0,20 % and the base mínima not modelled; monthly tope taken as 12 × 4 909,50 €"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 11800
#guard c0.amount 200000 == 13903
#guard c1.amount 50000 == 2750
#guard c1.amount 200000 == 3240
#guard c2.amount 50000 == 300
#guard c2.amount 200000 == 353
#guard c3.amount 50000 == 335
#guard c3.amount 200000 == 394

end EsGlobal.Social

-- B2 statute tests: begin (whole euros, rounded down as the module reports; expected values hand-computed from Orden PJC/178/2025; not the model's output)
-- provenance: statute (Orden PJC/178/2025 art. 3: base máxima 4.909,50 euros mensuales (58.914 a year); employer rates contingencias comunes 23,60 %, desempleo 5,50 % (contrato indefinido), formación profesional 0,60 %, MEI 0,67 % for 2025): pay 30.000 and 100.000 euros a year (above the ceiling)
#guard EsGlobal.Social.c0.amount 30000 == 7080
#guard EsGlobal.Social.c0.amount 100000 == 13903
#guard EsGlobal.Social.c1.amount 100000 == 3240
#guard EsGlobal.Social.c2.amount 100000 == 353
#guard EsGlobal.Social.c3.amount 100000 == 394
-- B2 statute tests: end

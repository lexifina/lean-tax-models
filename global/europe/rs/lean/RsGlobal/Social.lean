import RsGlobal.Pit

/-!
# RS 2025 & 2026: 2200 Доприноси за обавезно социјално осигурање на терет послодавца (ПИО 10 %, здравство 5,15 %)

Source: Закон о доприносима за обавезно социјално осигурање ("Службени гласник РС" 84/2004 ... 109/2025),
official PIO Fund PDF (pio_zakon_o_doprinosima_2023.pdf) and official published bases (pio.rs/sr/osnovice-za-uplatu-doprinosa):
* чл. 13 ст. 1: "Основица доприноса за запослене и за послодавце је зарада"
* чл. 36 ст. 1-2, чл. 37: minimum monthly base (35 % of average monthly wage):
  - 2025 ("Сл. гласник РС" 99/2024, 01.01.2025-31.12.2025): 45 950 RSD
  - 2026 ("Сл. гласник РС" 112/2025, 01.01.2026-31.12.2026): 51 297 RSD
* чл. 39 ст. 1-3: proportional minimum base for periods shorter than a month or disability reduced hours:
  "Када је период за који се обрачунава допринос краћи од месец дана, а испуњени су услови за примену најниже месечне
  основице доприноса, обрачун доприноса се врши на сразмерни износ најниже месечне основице доприноса... Сразмерни
  износ најниже месечне основице доприноса утврђује се од најниже месечне основице доприноса сразмерно броју дана,
  односно броју часова рада у месецу за који постоји обавеза обрачуна доприноса."
* чл. 40 ст. 1-3: part-time work with one employer uses full minimum base; with two or more employers each applies the
  proportional minimum base ("сразмерно радном времену запосленог код тог послодавца у односу на пуно радно време").
  Floor is therefore applied only when `"rs_fullTime": true` or `"rs_workingTimeBp"` (0..10000) is stated; otherwise
  actual wage is charged (up to the maximum base) with an `unsupported` line when below the monthly floor.
* чл. 41-42: maximum monthly base (5 × average monthly wage), applies unconditionally even for part-month or part-time
  work (чл. 41 ст. 3: "обрачун доприноса се врши на износ највише месечне основице доприноса"):
  - 2025 ("Сл. гласник РС" 99/2024, 01.01.2025-31.12.2025): 656 425 RSD (annual 7 877 100 RSD)
  - 2026 ("Сл. гласник РС" 112/2025, 01.01.2026-31.12.2026): 732 820 RSD (annual 8 793 840 RSD)
* чл. 44 ст. 2: employer pension and disability 10 % ("10% за послодавца"), employer health 5,15 %.
-/

namespace RsGlobal.Social
open TaxKernel TaxKernel.Global

def minMonthlyBase25 : Int := 45950
def maxMonthlyBase25 : Int := 656425
def minMonthlyBase26 : Int := 51297
def maxMonthlyBase26 : Int := 732820

def months : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthOf (annual : Int) (m : Int) : Int := annual * m / 12 - annual * (m - 1) / 12

def workingTimeBpJson? (j : Lean.Json) : Option Int :=
  match j.getObjVal? "rs_workingTimeBp" with
  | .ok (.num n) => some (min BP (max 0 (numToInt n)))
  | _ => match j.getObjVal? "rs_fullTime" with
    | .ok (.bool true) => some BP
    | _ => none

def workingTimeBpOf (g : CanonGlobal) : Option Int :=
  match workingTimeBpJson? g.household.raw with
  | some bp => some bp
  | none => workingTimeBpJson? g.raw

def contribBaseMonth (minB maxB : Int) (floorBp? : Option Int) (g : Int) : Int :=
  match floorBp? with
  | some bp => min maxB (max (divR .halfUp (minB * bp) BP) g)
  | none => min maxB g

def clampedAnnualBase (minB maxB : Int) (floorBp? : Option Int) (annual : Int) : Int :=
  if annual ≤ 0 then 0 else sumInts (months.map fun m => contribBaseMonth minB maxB floorBp? (monthOf annual m))

def empContribYear (minB maxB rateBp : Int) (floorBp? : Option Int) (annual : Int) : Int :=
  if annual ≤ 0 then 0 else
  sumInts (months.map fun m => divR .halfUp (contribBaseMonth minB maxB floorBp? (monthOf annual m) * rateBp) BP)

def belowFloor (minB annual : Int) : Bool :=
  0 < annual && months.any (fun m => monthOf annual m < minB)

def gxSpecs : List (String × Int × Oecd × String) :=
  [("Допринос за ПИО на терет послодавца", 1000, .sscEmployer,
    "Закон о доприносима чл. 13, 36-42, 44 ст. 2 т. 1: 10 % за послодавца (основица до највише месечне основице; најнижа месечна основица кад је радно време наведено)"),
   ("Допринос за здравствено осигурање на терет послодавца", 515, .sscEmployer,
    "Закон о доприносима чл. 13, 36-42, 44 ст. 2 т. 2: 5,15 % за послодавца (основица до највише месечне основице; најнижа месечна основица кад је радно време наведено)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let floorBp? := workingTimeBpOf g
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    gxSpecs.map fun (nm, rateBp, o, st) =>
      charge o nm a.wages (clampedAnnualBase minB maxB floorBp?) (fun _ => empContribYear minB maxB rateBp floorBp? a.wages)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (per-employee monthly ceiling; floor when working time stated). -/
def gxCompanyCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let floorBp? := workingTimeBpOf g
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  gxSpecs.map fun (nm, rateBp, o, st) =>
    charge o nm g.company.payroll (fun _ => n * clampedAnnualBase minB maxB floorBp? avg)
      (fun _ => n * empContribYear minB maxB rateBp floorBp? avg) (event := "payroll") (level := .social) (statute := st)

set_option linter.unusedVariables false in
def family25 : Family :=
  { name := "2200 employer contributions (gap)", covers := [.sscEmployer],
    run := fun args g prev =>
      gxHouseholdCharges minMonthlyBase25 maxMonthlyBase25 g ++ gxCompanyCharges minMonthlyBase25 maxMonthlyBase25 g }

set_option linter.unusedVariables false in
def family26 : Family :=
  { name := "2200 employer contributions (gap)", covers := [.sscEmployer],
    run := fun args g prev =>
      gxHouseholdCharges minMonthlyBase26 maxMonthlyBase26 g ++ gxCompanyCharges minMonthlyBase26 maxMonthlyBase26 g }

def families : List Family := [family25]

def absent : List Absent := []

def notes : List String :=
  ["RS 2200: Доприноси за обавезно социјално осигурање на терет послодавца (ПИО 10 %, здравство 5,15 %; чл. 13, 36-42, 44; 2025 основице 45 950–656 425 СГ РС 99/2024, 2026 основице 51 297–732 820 СГ РС 112/2025, PIO Фонд)"]

set_option linter.unusedVariables false in
def unsupportedFor (minB : Int) (args : List String) (g : CanonGlobal) : List String :=
  let floorBp? := workingTimeBpOf g
  let hhBelow := g.entity != .company && g.household.adults.any (fun a => belowFloor minB a.wages)
  let coBelow := g.entity == .company && g.company.payroll > 0 &&
    belowFloor minB (g.company.payroll / max 1 (g.company.employees : Int))
  (if floorBp?.isNone && (hhBelow || coBelow) then ["lowest monthly base not applied: working time not stated"] else []) ++
  (if g.entity == .company && g.company.payroll > 0 then ["2200: company payroll spread evenly over its employees (per-employee monthly ceiling applied to the average wage)"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor minMonthlyBase25 args g

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor minMonthlyBase26 args g

-- 2025 guards: mid-range (100k/mo), low wages unstated (actual wage), low wage full-time / 50 % pro-rated, above cap (general), zero
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 none 1200000 == 120000
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 515 none 1200000 == 61800
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 none 10000 == 996
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 515 none 10000 == 516
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 none 360000 == 36000
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 (some BP) 360000 == 55140
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 (some 5000) 120000 == 27576
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 none 10000000 == 787716
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 515 none 10000000 == 405672
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 none 0 == 0
-- 2026 guards: low wage unstated (actual), full-time floor (51 297), 50 % pro-rated, above cap (732 820)
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 none 360000 == 36000
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 (some BP) 360000 == 61560
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 (some 5000) 120000 == 30780
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 none 10000000 == 879384
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 515 none 10000000 == 452880

end RsGlobal.Social

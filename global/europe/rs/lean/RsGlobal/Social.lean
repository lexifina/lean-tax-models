import RsGlobal.Pit

/-!
# RS 2025 & 2026: 2200 Доприноси за обавезно социјално осигурање на терет послодавца (ПИО 10 %, здравство 5,15 %)

Source: Закон о доприносима за обавезно социјално осигурање ("Службени гласник РС" 84/2004 ... 109/2025),
official PIO Fund PDF (pio_zakon_o_doprinosima_2023.pdf) and official published bases (pio.rs/sr/osnovice-za-uplatu-doprinosa):
* чл. 13 ст. 1: "Основица доприноса за запослене и за послодавце је зарада"
* чл. 36 ст. 1-2, чл. 37: minimum monthly base (35 % of average monthly wage):
  - 2025 ("Сл. гласник РС" 99/2024, 01.01.2025-31.12.2025): 45 950 RSD
  - 2026 ("Сл. гласник РС" 112/2025, 01.01.2026-31.12.2026): 51 297 RSD
* чл. 41-42: maximum monthly base (5 × average monthly wage):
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

def clampedAnnualBase (minB maxB annual : Int) : Int :=
  if annual ≤ 0 then 0 else sumInts (months.map fun m => min maxB (max minB (monthOf annual m)))

def empContribYear (minB maxB rateBp annual : Int) : Int :=
  if annual ≤ 0 then 0 else
  sumInts (months.map fun m => divR .halfUp (min maxB (max minB (monthOf annual m)) * rateBp) BP)

def gxSpecs : List (String × Int × Oecd × String) :=
  [("Допринос за ПИО на терет послодавца", 1000, .sscEmployer,
    "Закон о доприносима чл. 13, 36-37, 41-42, 44 ст. 2 т. 1: 10 % за послодавца (основица у границама најниже и највише месечне основице)"),
   ("Допринос за здравствено осигурање на терет послодавца", 515, .sscEmployer,
    "Закон о доприносима чл. 13, 36-37, 41-42, 44 ст. 2 т. 2: 5,15 % за послодавца (основица у границама најниже и највише месечне основице)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    gxSpecs.map fun (nm, rateBp, o, st) =>
      charge o nm a.wages (clampedAnnualBase minB maxB) (fun _ => empContribYear minB maxB rateBp a.wages)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (per-employee monthly floor and ceiling). -/
def gxCompanyCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  gxSpecs.map fun (nm, rateBp, o, st) =>
    charge o nm g.company.payroll (fun _ => n * clampedAnnualBase minB maxB avg)
      (fun _ => n * empContribYear minB maxB rateBp avg) (event := "payroll") (level := .social) (statute := st)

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
  ["RS 2200: Доприноси за обавезно социјално осигурање на терет послодавца (ПИО 10 %, здравство 5,15 %; чл. 13, 36-37, 41-42, 44; 2025 основице 45 950–656 425 СГ РС 99/2024, 2026 основице 51 297–732 820 СГ РС 112/2025, PIO Фонд)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then ["2200: company payroll spread evenly over its employees (per-employee monthly floors and ceilings applied to the average wage)"] else [])

-- 2025 guards: mid-range (100k/mo), below floor (30k/mo -> 45 950/mo), above cap (10M/yr -> 656 425/mo), zero
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 1200000 == 120000
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 515 1200000 == 61800
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 360000 == 55140
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 10000000 == 787716
#guard empContribYear minMonthlyBase25 maxMonthlyBase25 1000 0 == 0
-- 2026 guards: below floor (30k/mo -> 51 297/mo), above cap (10M/yr -> 732 820/mo)
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 360000 == 61560
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 10000000 == 879384

end RsGlobal.Social

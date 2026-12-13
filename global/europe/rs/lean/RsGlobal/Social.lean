import RsGlobal.Pit
import TaxKernel.Keys

/-!
# RS 2025 & 2026: 2200 Employer SSC (ПИО 10 %, здравство 5,15 %) & 2300 Self-Employed SSC (ПИО 24 %, здравство 10,3 %, незапосленост 0,75 %)

Source: Закон о доприносима за обавезно социјално осигурање ("Службени гласник РС" 84/2004 ... 94/2024, 109/2025),
official PIO Fund PDF (`owners/RS/law/pio_zakon_o_doprinosima_2023.pdf`, SHA-256 `c6600853...`), 2024/2025 parliamentary
amendments (`parlament_zdoso_2578_24.pdf`, `parlament_zdoso_2165_25.pdf`), and official PIO Fund published bases
(`pio_osnovice_2025_wb20250204.html`, `pio_osnovice_2026.html`, `pio_najvise_godisnje_2003_2026.pdf`):
* чл. 7(1)(6), 8(1)(6), 9(1)(6): entrepreneurs (preduzetnici) are insured persons for PIO, health, and unemployment.
* чл. 12(1): concurrent employment + self-employment pays PIO across all bases up to the highest annual base (чл. 43, 66);
  health and unemployment are not duplicated when already mandatorily insured through employment (`wages > 0`).
* чл. 13(1): employee/employer base is gross wage ("Основица доприноса за запослене и за послодавце је зарада").
* чл. 22(1)(2), чл. 52а(3): book-keeping entrepreneur not electing personal salary pays on taxable net profit
  ("опорезива добит ако предузетник не исплаћује личну зараду").
* чл. 36–37, 39–40: minimum monthly base (35 % avg monthly wage):
  - 2025 (SG RS 99/2024): 45 950 RSD/mo (551 400 RSD/yr); 2026 (SG RS 112/2025): 51 297 RSD/mo (615 564 RSD/yr).
  - Household wages use the minimum in the existing twelve-month single-employer calculation (чл. 36, 40(1));
    an actual-profit entrepreneur uses full-year registration and the annual minimum (чл. 22, 36), including with wage employment.
    Concurrent PIO respects the remaining annual base across both incomes (чл. 12, 43).
    rs_workingTimeBp supplies proportional periods (чл. 39). Company payroll retains its existing treatment.
* чл. 41–43, 66: maximum monthly base (5 × avg monthly wage) / highest annual base (12 × max monthly base), general:
  - 2025 (SG RS 99/2024): 656 425 RSD/mo (7 877 100 RSD/yr); 2026 (SG RS 112/2025): 732 820 RSD/mo (8 793 840 RSD/yr).
* чл. 44(1): self-employed rates: PIO 24 %, health 10,3 %, unemployment 0,75 %.
* чл. 44(2): employer rates: PIO 10 %, health 5,15 %.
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
  match j.getObjVal? TaxKernel.K.«rs_workingTimeBp».name with
  | .ok (.num n) => some (min BP (max 0 (numToInt n)))
  | _ => match j.getObjVal? TaxKernel.K.«rs_fullTime».name with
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

/-- Annual self-employment contribution base (Zakon o doprinosima arts. 12, 22(1)(2), 36–43, 66).
The entrepreneur minimum applies also with wage employment; the PIO annual cap uses the remaining base after wages. -/
def selfAnnualBase (minB maxB : Int) (floorBp? : Option Int) (wages selfInc : Int) : Int :=
  if selfInc ≤ 0 then 0
  else
    let maxAnn := 12 * maxB
    let floored := match floorBp? with
      | some bp => max (divR .halfUp (12 * minB * bp) BP) selfInc
      -- ZDOSO чл. 22 ст. 1 т. 2: "опорезива добит ако предузетник не исплаћује личну зараду".
      -- Чл. 36: "Месечна основица доприноса не може бити нижа од најниже месечне основице доприноса"; annual calculation uses full-year registration by default.
      | none => max (12 * minB) selfInc
    if 0 < wages then
      -- Чл. 12: "по свим тим основима, до износа највише годишње основице"; wage usage includes its applicable minimum (чл. 36, 40).
      let wageUsed := clampedAnnualBase minB maxB (some (floorBp?.getD BP)) wages
      min (pos (maxAnn - wageUsed)) floored
    else
      min maxAnn floored

def gxSpecs : List (String × Int × Oecd × String) :=
  [("Допринос за ПИО на терет послодавца", 1000, .sscEmployer,
    "Закон о доприносима чл. 13, 36-42, 44 ст. 2 т. 1: 10 % за послодавца (основица до највише месечне основице; најнижа месечна основица кад је радно време наведено)"),
   ("Допринос за здравствено осигурање на терет послодавца", 515, .sscEmployer,
    "Закон о доприносима чл. 13, 36-42, 44 ст. 2 т. 2: 5,15 % за послодавца (основица до највише месечне основице; најнижа месечна основица кад је радно време наведено)")]

def selfPioSpec : String × Int × String :=
  ("Допринос за ПИО предузетника", 2400,
    "Закон о доприносима чл. 7(1)(6), 12(1), 22(1)(2), 36-43, 44(1)(1), 52а(3), 66: 24 % на опорезиву добит (до највише годишње основице)")

def selfHealthSpec : String × Int × String :=
  ("Допринос за здравствено осигурање предузетника", 1030,
    "Закон о доприносима чл. 8(1)(6), 22(1)(2), 36-43, 44(1)(2), 52а(3); Закон о здравственом осигурању чл. 11(1)(18)(24), 15(1): 10,3 % за предузетнике без приоритетног основа осигурања")

def selfUnemploymentSpec : String × Int × String :=
  ("Допринос за осигурање за случај незапослености предузетника", 75,
    "Закон о доприносима чл. 9(1)(6), 22(1)(2), 36-43, 44(1)(3), 52а(3): 0,75 % за предузетнике који нису осигурани по основу радног односа")

def selfAllSpecs : List (String × Int × String) :=
  [selfPioSpec, selfHealthSpec, selfUnemploymentSpec]

def selfPensionSpecs : List (String × Int × String) :=
  [selfPioSpec, selfUnemploymentSpec]

def selfPioOnlySpecs : List (String × Int × String) :=
  [("Допринос за ПИО предузетника (уз радни однос)", 2400,
    "Закон о доприносима чл. 7(1)(6), 12(1), 22(1)(2), 43, 44(1)(1), 66: 24 % ПИО на опорезиву добит до преосталог износа највише годишње основице (здравство и незапосленост се не дуплирају уз радни однос)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def gxHouseholdCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  -- ZDOSO чл. 36, 40(1): "основица доприноса је најнижа месечна основица доприноса"; same twelve-month wage convention as employee SSC.
  let floorBp? := some ((workingTimeBpOf g).getD BP)
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    gxSpecs.map fun (nm, rateBp, o, st) =>
      charge o nm a.wages (clampedAnnualBase minB maxB floorBp?) (fun _ => empContribYear minB maxB rateBp floorBp? a.wages)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st)

/-- Health contribution borne by the domestic compulsory-pension payer (ZDOSO arts. 8(4), 20, 36, 41, 44). -/
def pensionPayerCharges (maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.pension)).map fun (a, i) =>
    -- Чл. 20: "је износ пензије, односно накнаде"; чл. 36 excludes this base from the minimum, чл. 41 retains the maximum.
    charge .sscEmployer "Допринос за здравствено осигурање на терет исплатиоца пензије" a.pension
      (clampedAnnualBase 0 maxB none) (fun v => divR .halfUp (v * 1030) BP) -- Чл. 44 ст. 1 т. 2: "за обавезно здравствено осигурање - 10,3%".
      (event := s!"adult {i + 1} pension payer") (level := .social) (bearer := .employer)
      (statute := "Закон о доприносима чл. 8 ст. 4, 20, 36, 41, 44 ст. 1 т. 2: 10,3 % на основицу исплатиоца пензије из обавезног ПИО")

/-- On a company's payroll, spread evenly over its employees (per-employee monthly ceiling; floor when working time stated). -/
def gxCompanyCharges (minB maxB : Int) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let floorBp? := workingTimeBpOf g
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  gxSpecs.map fun (nm, rateBp, o, st) =>
    charge o nm g.company.payroll (fun _ => n * clampedAnnualBase minB maxB floorBp? avg)
      (fun _ => n * empContribYear minB maxB rateBp floorBp? avg) (event := "payroll") (level := .social) (statute := st)

/-- 2300 Self-employed social contributions (preduzetnici paying on actual taxable profit, art. 22(1)(2) & 44(1)). -/
def selfCharges (minB maxB : Int) (g : CanonGlobal) (inclLoss : Bool := false) : List Charge :=
  if g.entity == .company then [] else
  let floorBp? := workingTimeBpOf g
  -- 2026: Закон о доприносима чл. 22 (base: taxable profit), 36: «Месечна основица доприноса не може бити нижа од
  -- најниже месечне основице доприноса»: a preduzetnik with a loss pays on the lowest base too.
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.selfEmployment || (inclLoss && a.selfEmployment < 0))).flatMap fun (a, i) =>
    -- a loss: taxable profit 0, the lowest base applies (чл. 36)
    let b := selfAnnualBase minB maxB floorBp? a.wages (if a.selfEmployment < 0 then 1 else a.selfEmployment)
    -- ЗЗО чл. 11(1)(18)(24), 15(1)(2)-(3): "приоритетни основ осигурања, који искључује друге основе осигурања"; domestic pension precedes entrepreneur health (CROSO held 25/2019, unchanged by 92/2023).
    let specs := if 0 < a.wages then selfPioOnlySpecs
      else if 0 < a.pension then selfPensionSpecs else selfAllSpecs
    specs.map fun (nm, rateBp, st) =>
      charge .sscSelf nm a.selfEmployment (fun _ => b) (fun v => divR .halfUp (v * rateBp) BP)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .entity) (statute := st)

set_option linter.unusedVariables false in
def family25 : Family :=
  { name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
    run := fun args g prev =>
      gxHouseholdCharges minMonthlyBase25 maxMonthlyBase25 g ++ pensionPayerCharges maxMonthlyBase25 g ++ gxCompanyCharges minMonthlyBase25 maxMonthlyBase25 g }

set_option linter.unusedVariables false in
def family26 : Family :=
  { name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
    run := fun args g prev =>
      gxHouseholdCharges minMonthlyBase26 maxMonthlyBase26 g ++ pensionPayerCharges maxMonthlyBase26 g ++ gxCompanyCharges minMonthlyBase26 maxMonthlyBase26 g }

set_option linter.unusedVariables false in
def selfFamily25 : Family :=
  { name := "2300 Доприноси предузетника (self-employed SSC)", covers := [.sscSelf],
    run := fun args g prev => selfCharges minMonthlyBase25 maxMonthlyBase25 g }

set_option linter.unusedVariables false in
def selfFamily26 : Family :=
  { name := "2300 Доприноси предузетника (self-employed SSC)", covers := [.sscSelf],
    run := fun args g prev => selfCharges minMonthlyBase26 maxMonthlyBase26 g (inclLoss := true) }

def families : List Family := [family25, selfFamily25]

def absent : List Absent := []

def notes : List String :=
  ["RS 2200: Доприноси за обавезно социјално осигурање на терет послодавца (ПИО 10 %, здравство 5,15 %; чл. 13, 36-42, 44; 2025 основице 45 950–656 425 СГ РС 99/2024, 2026 основице 51 297–732 820 СГ РС 112/2025, PIO Фонд)",
   "RS 2300: Доприноси предузетника (ПИО 24 %, здравство 10,3 %, незапосленост 0,75 %; чл. 7-9, 12, 22(1)(2), 36-44, 52а, 66; 2025 макс. год. основица 7 877 100 СГ РС 99/2024, 2026 8 793 840 СГ РС 112/2025)"]

set_option linter.unusedVariables false in
def unsupportedFor (minB : Int) (args : List String) (g : CanonGlobal) : List String :=
  let floorBp? := workingTimeBpOf g
  let hhBelow := g.entity != .company && g.household.adults.any (fun a => belowFloor minB a.wages)
  let coBelow := g.entity == .company && g.company.payroll > 0 &&
    belowFloor minB (g.company.payroll / max 1 (g.company.employees : Int))
  let selfBelow := g.entity != .company && g.household.adults.any (fun a => 0 < a.selfEmployment && a.selfEmployment < 12 * minB)
  let hasSelf := g.entity != .company && g.household.adults.any (fun a => 0 < a.selfEmployment)
  (if floorBp?.isNone && hhBelow then ["monthly wage calculation uses twelve single-employer months and the minimum base (Zakon o doprinosima arts. 36, 40(1)); rs_workingTimeBp supplies the proportional base under arts. 39, 40(2)-(3); separate employment months and employers are not represented"] else []) ++
  (if floorBp?.isNone && coBelow then ["lowest monthly base not applied (default charges actual wage): household states neither months/hours worked nor number of employers (Zakon o doprinosima arts. 36, 39-40: full floor for 12-month single-employer work incl. part-time art. 40(1), pro-rated for part-month/disability art. 39 or multi-employer part-time art. 40(2)-(3))"] else []) ++
  (if floorBp?.isNone && selfBelow then ["2300 annual actual-profit calculation uses full-year registration and the annual minimum base, also with wage employment (PIO remains subject to the combined annual cap) (Zakon o doprinosima arts. 22(1)(2), 36); rs_workingTimeBp supplies a shorter operating-period fraction (art. 39); separate registration dates are not represented"] else []) ++
  (if g.entity != .company && g.household.adults.any (fun a => 0 < a.pension) then ["2200 pension-payer health contribution uses domestic compulsory-insurance pensions (arts. 8(4), 20); foreign/private pension payers and special coverage elections are not represented; monthly maximum uses twelve evenly allocated payments (art. 41)"] else []) ++
  (if hasSelf && g.household.adults.any (fun a => 0 < a.selfEmployment && 0 < a.pension) then ["2300 entrepreneur health is excluded when a domestic compulsory pension supplies the priority health-insurance basis (Health Insurance Act arts. 11(1)(18),(24), 15(1)); foreign/private pensions and coverage elections are not represented; the unemployment contribution has not been independently validated for retired entrepreneurs"] else []) ++
  (if hasSelf then ["2300 self-employed SSC assumes book-keeping entrepreneur taxed on actual profit without personal salary (art. 22(1)(2)); lump-sum (paušalno) regime (art. 22(3)) and personal-salary election (lična zarada, art. 22(1)(1)) not modelled"] else []) ++
  (if g.entity == .company && g.company.payroll > 0 then ["2200 (gap pass): company payroll spread evenly over its employees (per-employee monthly ceiling applied to the average wage)"] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor minMonthlyBase25 args g

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  unsupportedFor minMonthlyBase26 args g

-- 2025 employer SSC guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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
-- 2026 employer SSC guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 none 360000 == 36000
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 (some BP) 360000 == 61560
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 (some 5000) 120000 == 30780
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 1000 none 10000000 == 879384
#guard empContribYear minMonthlyBase26 maxMonthlyBase26 515 none 10000000 == 452880
-- 2025 & 2026 self-employed SSC (2300) guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (selfCharges minMonthlyBase25 maxMonthlyBase25 { id := "s1", household := { id := "s1", adults := [{ selfEmployment := 2000000 }] } }).map (·.due) == [480000, 206000, 15000]
#guard (selfCharges minMonthlyBase25 maxMonthlyBase25 { id := "s2", household := { id := "s2", adults := [{ selfEmployment := 10000000 }] } }).map (·.due) == [1890504, 811341, 59078]
#guard (selfCharges minMonthlyBase26 maxMonthlyBase26 { id := "s3", year := 2026, household := { id := "s3", adults := [{ selfEmployment := 10000000 }] } }).map (·.due) == [2110522, 905766, 65954]
#guard (selfCharges minMonthlyBase25 maxMonthlyBase25 { id := "s4", household := { id := "s4", adults := [{ wages := 6000000, selfEmployment := 3000000 }] } }).map (·.due) == [450504]
#guard (selfCharges minMonthlyBase26 maxMonthlyBase26 { id := "s5", year := 2026, household := { id := "s5", adults := [{ wages := 6000000, selfEmployment := 3000000 }] } }).map (·.due) == [670522]
#guard (selfCharges minMonthlyBase25 maxMonthlyBase25 { id := "s6", household := { id := "s6", adults := [{ selfEmployment := 360000 }] } }).map (·.due) == [132336, 56794, 4136] -- Чл. 36/44: full-year minimum at the published 2025 base.
#guard (selfCharges minMonthlyBase25 maxMonthlyBase25 { id := "s7", household := { id := "s7", adults := [{ selfEmployment := 360000 }], raw := Lean.Json.mkObj [("rs_fullTime", Lean.Json.bool true)] } }).map (·.due) == [132336, 56794, 4136]
#guard (selfCharges minMonthlyBase26 maxMonthlyBase26 { id := "s8", year := 2026, household := { id := "s8", adults := [{ selfEmployment := 360000 }], raw := Lean.Json.mkObj [("rs_fullTime", Lean.Json.bool true)] } }).map (·.due) == [147735, 63403, 4617]

end RsGlobal.Social

-- B6 statute tests: begin (dinars, 2026, lowest / highest monthly base 51 297 / 732 820; expected values by arithmetic from the anchored rates and bases (RsGlobal/Anchors.lean) and the quoted Закон о доприносима articles; not the model's output)
/- Закон о доприносима чл. 44 ст. 2: employer 10 % PIO and 5,15 % health on the monthly wage up to the highest base.
   pay 100 000 a month: 120 000 and 61 800 a year; pay 800 000 a month (capped at 732 820): 73 282 x 12 = 879 384 and
   37 740,23 -> 37 740 x 12 = 452 880. -/
-- provenance: statute (Закон о доприносима чл. 44 ст. 2 т. 1-2, via anchors anchor_RsGlobal_Social_gxSpecs / anchor_RsGlobal_Social_maxMonthlyBase26)
#guard (RsGlobal.Social.gxHouseholdCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ wages := 1200000 }] } }).map (·.due) == [120000, 61800]
#guard (RsGlobal.Social.gxHouseholdCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ wages := 9600000 }] } }).map (·.due) == [879384, 452880]
/- чл. 44 ст. 1, 22, 36, 41: an entrepreneur pays PIO 24 %, health 10,3 % and unemployment 0,75 % on the taxable profit,
   at least the lowest annual base (12 x 51 297 = 615 564) and at most the highest (12 x 732 820 = 8 793 840).
   profit 1 200 000: 288 000, 123 600, 9 000; profit 300 000 (base 615 564): 147 735,36 -> 147 735, 63 403,09 -> 63 403,
   4 616,73 -> 4 617; profit 10 000 000 (base 8 793 840): 2 110 521,6 -> 2 110 522, 905 765,52 -> 905 766, 65 953,8 -> 65 954;
   a pensioner (health insured as pensioner, ЗЗО чл. 15): PIO and unemployment only, 288 000 and 9 000. -/
-- provenance: statute (Закон о доприносима чл. 44 ст. 1 т. 1-3, via anchors anchor_RsGlobal_Social_selfPioSpec / _selfHealthSpec / _selfUnemploymentSpec; чл. 36-41 bases, via anchors anchor_RsGlobal_Social_minMonthlyBase26 / _maxMonthlyBase26)
#guard (RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ selfEmployment := 1200000 }] } }).map (·.due) == [288000, 123600, 9000]
#guard (RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ selfEmployment := 300000 }] } }).map (·.due) == [147735, 63403, 4617]
#guard (RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ selfEmployment := 10000000 }] } }).map (·.due) == [2110522, 905766, 65954]
#guard (RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 { id := "r", year := 2026, household := { id := "r", year := 2026, adults := [{ selfEmployment := 1200000, pension := 500000 }] } }).map (·.due) == [288000, 9000]
-- B6 statute tests: end

-- B7 statute tests: begin (dinars, 2026; expected values by arithmetic from the anchored Закон о доприносима rates (RsGlobal/Anchors.lean); not the model's output)
section B7Self
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Закон о доприносима чл. 44 ст. 1: ПИО 24 %, здравствено 10,3 %, незапосленост 0,75 % on a предузетник's taxable profit
   (чл. 22 ст. 1 т. 2), within the lowest and highest monthly bases (чл. 36-43); ЗЗО чл. 11, 15: a pensioner is insured
   through the pension, so no health contribution on the business. Profit 1 200 000 a year (100 000 a month, inside the
   2026 bases): 288 000, 123 600 and 9 000; with a pension: 288 000 and 9 000 only. -/
-- provenance: statute (Закон о доприносима чл. 22, 44 ст. 1, ЗЗО чл. 11, 15, via anchors anchor_RsGlobal_Social_selfPioSpec / anchor_RsGlobal_Social_selfHealthSpec / anchor_RsGlobal_Social_selfUnemploymentSpec)
#guard (let cs := RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 (b7g "{\"id\":\"r\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"selfEmployment\":1200000}]}}");
  cs.map (·.due) == [288000, 123600, 9000] && cs.map (·.tax) == RsGlobal.Social.selfAllSpecs.map (·.1))
#guard (let cs := RsGlobal.Social.selfCharges RsGlobal.Social.minMonthlyBase26 RsGlobal.Social.maxMonthlyBase26 (b7g "{\"id\":\"r\",\"year\":2026,\"household\":{\"adults\":[{\"age\":70,\"selfEmployment\":1200000,\"pension\":300000}]}}");
  cs.map (·.due) == [288000, 9000] && cs.map (·.tax) == RsGlobal.Social.selfPensionSpecs.map (·.1))
end B7Self
-- B7 statute tests: end

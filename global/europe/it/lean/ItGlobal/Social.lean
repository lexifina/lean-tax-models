import ItGlobal.Pit

/-!
# IT 2025: employer social contributions (2200) and payroll taxes (3000)

Source: INPS (official): "Aliquote contributive" (inps.it, page updated 27 September 2024), circolare n. 88 del 31.10.2023, circolare n. 26 del 30.1.2025; D.Lgs. 148/2015 art. 23 as read for the 1.x model (normattiva, vigente al 1.1.2025).
* INPS page: the IVS rate for workers insured with the Fondo pensioni lavoratori dipendenti (AGO) is 33 %; the rates of the other insurances (sickness, maternity, unemployment, CIG) depend on the sector, the size of the firm and grade
* Circolare 88/2023: the 33 % is split as in the AGO for employees (D.Lgs. 166/1997 art. 1, commi 1 e 2): 23,81 % on the employer and 9,19 % on the worker
* Circolare 26/2025: massimale annuo della base contributiva 2025 = 120 607 EUR (workers first insured after 1995, as in the 1.x model); prima fascia di retribuzione pensionabile 55 448 EUR (the +1 % above it is the employee's)
* D.Lgs. 148/2015 art. 23 c. 1-bis: from 1.1.2022 employers with on average more than fifteen employees pay the CIGS ordinary contribution of 0,90 %, 0,30 % of it on the worker (so 0,60 % on the employer)
* Convention (declared): an industrial employer with more than fifteen and at most fifty employees, as the 1.x model's employee (who pays the 0,30 % CIGS share); worker first insured after 1995 (massimale applies)
* D.Lgs. 148/2015 art. 13 c. 1 (normattiva, vigente al 1.7.2025): the ordinary CIGO contribution is 1,70 % of the pay subject to contributions for industrial firms with up to 50 employees (2,00 % above 50); no ceiling: circolare 26/2025 par. 6 says the minor contributions are also due on pay above the massimale
* Read, not modelled: maternità, D.Lgs. 151/2001 art. 79 c. 1 a): 0,46 % for industry before the reductions of L. 266/2005 art. 1 c. 361 (not read); NASpI, L. 92/2012 art. 2 c. 25-26: financed by the contributions of L. 160/1975 art. 12 and 28 with the L. 388/2000 art. 120 and L. 266/2005 reductions (not read), 1,4 % extra on fixed-term contracts (c. 28); CUAF: rate act not read
-/

namespace ItGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Contributo IVS al Fondo pensioni lavoratori dipendenti (quota datore di lavoro)", sched := Schedule.flat 2381, ceiling := 120607 }
def c1 : Contribution := { name := "Contributo ordinario CIGS (quota impresa)", sched := Schedule.flat 60, ceiling := -1 }
def c2 : Contribution := { name := "Contributo ordinario CIGO (imprese industriali fino a 50 dipendenti)", sched := Schedule.flat 170, ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "INPS, Aliquote contributive (updated 27.9.2024): IVS for the FPLD (AGO) 33 %; INPS circolare 88/2023: the AGO split, 23,81 % employer and 9,19 % employee (D.Lgs. 166/1997 art. 1); massimale 120 607 EUR for 2025 (L. 335/1995 art. 2 c. 18; INPS circolare 26/2025)"),
   (c1, .sscEmployer, "D.Lgs. 148/2015 art. 23 c. 1, 1-bis (text in force from 1.1.2022, read at 1.1.2025): 0,90 % of which 0,60 % on the employer, for employers with more than fifteen employees"),
   (c2, .sscEmployer, "D.Lgs. 148/2015 art. 13 c. 1 a) (vigente al 1.7.2025): 1,70 per cento della retribuzione imponibile ai fini previdenziali, imprese industriali fino a 50 dipendenti")]

/-- D.Lgs.148/2015 arts.10,13,20(3-bis)-(3-ter),23(1-bis), in force2025.
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148!vig=2025-07-01
Supplied classifications are final scheme scope and worker grade, uniform across
the represented workers for the year. Mean headcounts are thousandths of a worker:
CIGO uses the previous year; CIGS the preceding six months. This distinguishes
fractional means from current integer company headcount. -/
def explicitSchemeFacts2025 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (((g.raw.getObjValAs? String "itCigsScope").toOption.getD "") != "" ||
    ((g.raw.getObjValAs? String "itCigoWorkerClass").toOption.getD "") != "")

def declaredSchemeRate2025 (g : CanonGlobal) (c : Contribution) : Option Int :=
  if g.year != 2025 then none else
  if c.name == c1.name then
    let scope := (g.raw.getObjValAs? String "itCigsScope").toOption.getD ""
    let mean := (g.raw.getObjValAs? Int "itCigsPriorSixMonthMeanMilliEmployees").toOption.getD (-1)
    if scope == "article20_3ter" then some 60
    else if scope == "solidarityFund" then some 0
    else if scope == "ordinary" && mean >= 0 then some (if mean > 15000 then 60 else 0)
    else none
  else if c.name == c2.name then
    let cls := (g.raw.getObjValAs? String "itCigoWorkerClass").toOption.getD ""
    let mean := (g.raw.getObjValAs? Int "itCigoPriorYearMeanMilliEmployees").toOption.getD (-1)
    if cls == "constructionManual" then some 470
    else if cls == "stoneManual" then some 330
    else if ["industrial", "constructionOffice", "stoneOffice"].contains cls && mean >= 0 then
      some (if mean > 50000 then 200 else 170)
    else none
  else none

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      match declaredSchemeRate2025 g c with
      | some rate => charge o (if c.name == c2.name then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) a.wages pos (fun x => divR .down (rate * x) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "D.Lgs.148/2015 arts10,13,20(3-bis,3-ter),23(1-bis);declared finalscheme/workerclass and applicable prior-period meanheadcount;2025 employer share")
      | none => charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    match declaredSchemeRate2025 g c with
    | some rate => charge o (if c.name == c2.name then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) g.company.payroll pos (fun x => divR .down (rate * x) BP)
        (event := "payroll") (level := .social)
        (statute := "D.Lgs.148/2015 arts10,13,20(3-bis,3-ter),23(1-bis);uniform finalscheme/workerclass and applicable prior-period meanheadcount;2025 employer share on assessable payroll")
    | none => if g.year == 2025 && c.name == c2.name then
      charge o (if n > 50 then "Contributo ordinario CIGO (imprese industriali oltre 50 dipendenti)" else c.name)
        g.company.payroll pos (fun bill => divR .down (bill * (if n > 50 then 200 else 170)) BP)
        (event := "payroll") (level := .social)
        (statute := "D.Lgs. 148/2015 art.13(1)(a),(b): industrial CIGO 1.70% up to50, 2.00% above50; art.13(2): prior-year mean headcount, assumed equal to company.employees; https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art13!vig=2025-07-01")
    else charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["IT 2200/3000: INPS page updated 2024-09-27; circolari 88/2023 and 26/2025; D.Lgs. 148/2015 art. 23 vigente 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["2200 INPS minor employer contributions not modelled: NASpI (L. 92/2012 art. 2 c. 25: the L. 160/1975 rates less the L. 388/2000 and L. 266/2005 reductions, not read), maternità (D.Lgs. 151/2001 art. 79: 0,46 % industry before the L. 266/2005 reductions), CUAF, malattia (operai) and the INAIL premium (CIGO is modelled)"] else [])
  ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["2200 INPS: the employer's exemptions (esonero contributivo, decontribuzione Sud) and the pre-1996 workers without massimale not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 && !explicitSchemeFacts2025 g then ["industrial CIGO: company.employees is treated as the previous-year average headcount under D.Lgs.148/2015 art.13(2); unknown headcount retains the small-employer convention. Construction and stone-industry worker rates need a separate classification and are not represented."] else [])

  ++ (if explicitSchemeFacts2025 g then ["2025 CIGO/CIGS: declared final covered industry and worker grade; uniform annual status. CIGO mean headcount uses previous year, CIGS preceding six months, both in thousandths. CIGS ordinary excludes solidarity funds; article20_3ter requires final airline/airport or registered-political-body eligibility, solidarityFund means fund coverage without that exception. No automatic eligibility or transition inference. Employee CIGS uses the same declared scope on household input; other contribution components retain existing treatment. Whole-EUR result convention retained; cents and varying monthly assessment are outside this profile."] else [])

#guard c0.amount 50000 == 11905
#guard c0.amount 200000 == 28716
#guard c1.amount 50000 == 300
#guard c1.amount 200000 == 1200
#guard c2.amount 50000 == 850
#guard c2.amount 200000 == 3400

end ItGlobal.Social

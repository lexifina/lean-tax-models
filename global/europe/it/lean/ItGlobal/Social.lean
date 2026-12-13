import ItGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IT 2025: employer social contributions (2200) and payroll taxes (3000)

Sources (official held copies in `it/law/` and `owners/IT/sources/`):
* INPS "Aliquote contributive" (inps.it, updated 27.9.2024, `it/law/inps_aliquote_contributive.html`), circolare n. 88 del 31.10.2023 (`it/law/inps_circ88_2023.pdf`), circolare n. 26 del 30.1.2025 (`it/law/inps_circ26_2025.pdf`):
  - IVS FPLD (AGO) 33 % split 23,81 % employer / 9,19 % worker (D.Lgs. 166/1997 art. 1 c. 1-2; circ. 88/2023); massimale 120.607 EUR for 2025 (L. 335/1995 art. 2 c. 18; circ. 26/2025 § 6); minor contributions remain due above the massimale (circ. 26/2025 § 6).
* D.Lgs. 148/2015 art. 23 c. 1, 1-bis (normattiva, vigente 2025/2026): CIGS ordinary contribution 0,90 % (0,60 % employer, 0,30 % worker) for employers with > 15 employees.
* D.Lgs. 148/2015 art. 13 c. 1 a)-b) (normattiva, vigente 2025/2026): industrial CIGO ordinary contribution 1,70 % up to 50 employees, 2,00 % above 50 employees.
* NASpI ordinary 1,31 % (L. 160/1975 art. 12 c. 6: 1,30 % + art. 28 c. 1: 0,01 %; L. 92/2012 art. 2 c. 25; D.Lgs. 22/2015 art. 14; INPS circ. 88/2023) + training fund 0,30 % (L. 845/1978 art. 25 c. 4; L. 388/2000 art. 118 c. 3; INPS circ. 88/2023). Note: 0,30 % mobilità (L. 223/1991 art. 16 c. 2 a)) was repealed from 1.1.2017 by L. 92/2012 art. 2 c. 71 d).
* Maternità 0,46 % for industry (D.Lgs. 151/2001 art. 79 c. 1 a); INPS circ. 88/2023).
* Malattia 2,22 % for industrial manual workers / operai (L. 41/1986 art. 31 c. 5, Tabella G "Industria"; INPS circ. 88/2023).
* Ex CUAF 0,68 %: 2,48 % (D.M. 21.2.1996, L. 335/1995 art. 3 c. 23) less 0,80 % (L. 388/2000 art. 120) less 1,00 % (L. 266/2005 art. 1 c. 361-362) = 0,68 % (INPS circ. 88/2023).
* Fondo di garanzia TFR 0,20 % (L. 297/1982 art. 2; D.Lgs. 80/1992 art. 4; INPS circ. 88/2023; Ministero del Lavoro DD 103/2025 & DD 94/2026: industrial operai INPS total 31,58 %).
* Convention (declared): an industrial employer with more than 50 employees, blue-collar worker (operaio) on a permanent contract, first insured after 1995 (massimale applies to IVS only); total statutory employer INPS rate = 31,58 % (company input dispatches CIGO on company.employees > 50 vs <= 50; explicit CIGO/CIGS scope fields override).
-/

namespace ItGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "Contributo IVS al Fondo pensioni lavoratori dipendenti (quota datore di lavoro)", sched := Schedule.flat 2381, ceiling := 120607 }) ⟨"ItGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := Contribution.withContribId ( { name := "Contributo ordinario CIGS (quota impresa)", sched := Schedule.flat 60, ceiling := -1 }) ⟨"ItGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide
def c2 : Contribution := Contribution.withContribId ( { name := "Contributo ordinario CIGO (imprese industriali oltre 50 dipendenti)", sched := Schedule.flat 200, ceiling := -1 }) ⟨"ItGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_valid : TaxKernel.Contribution.wf c2 = true := by decide
def c3 : Contribution := { name := "Contributo ordinario NASpI", sched := Schedule.flat 131, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_valid : TaxKernel.Contribution.wf c3 = true := by decide
def c4 : Contribution := { name := "Contributo integrativo NASpI (formazione professionale)", sched := Schedule.flat 30, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c4_valid : TaxKernel.Contribution.wf c4 = true := by decide
def c5 : Contribution := { name := "Contributo maternità (settore industria)", sched := Schedule.flat 46, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c5_valid : TaxKernel.Contribution.wf c5 = true := by decide
def c6 : Contribution := { name := "Contributo malattia (operai industria)", sched := Schedule.flat 222, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c6_valid : TaxKernel.Contribution.wf c6 = true := by decide
def c7 : Contribution := { name := "Contributo ex CUAF (Cassa Unica Assegni Familiari)", sched := Schedule.flat 68, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c7_valid : TaxKernel.Contribution.wf c7 = true := by decide
def c8 : Contribution := Contribution.withContribId ( { name := "Contributo Fondo di garanzia TFR", sched := Schedule.flat 20, ceiling := -1 }) ⟨"ItGlobal.Social.c8"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c8_valid : TaxKernel.Contribution.wf c8 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "INPS, Aliquote contributive (updated 27.9.2024): IVS for the FPLD (AGO) 33 %; INPS circolare 88/2023: the AGO split, 23,81 % employer and 9,19 % employee (D.Lgs. 166/1997 art. 1); massimale 120 607 EUR for 2025 (L. 335/1995 art. 2 c. 18; INPS circolare 26/2025)"),
   (c1, .sscEmployer, "D.Lgs. 148/2015 art. 23 c. 1, 1-bis (text in force from 1.1.2022, read at 1.1.2025): 0,90 % of which 0,60 % on the employer, for employers with more than fifteen employees"),
   (c2, .sscEmployer, "D.Lgs. 148/2015 art. 13 c. 1 b) (vigente al 1.7.2025): 2,00 per cento della retribuzione imponibile ai fini previdenziali, imprese industriali oltre 50 dipendenti (1,70 % fino a 50)"),
   (c3, .sscEmployer, "L. 92/2012 art. 2 c. 25, D.Lgs. 22/2015 art. 14, L. 160/1975 artt. 12 c. 6 (1,30 %) e 28 c. 1 (0,01 %): contributo ordinario NASpI 1,31 % (INPS circolare 88/2023); contribuzione minore dovuta anche oltre il massimale (circolare 26/2025 § 6)"),
   (c4, .sscEmployer, "L. 845/1978 art. 25 c. 4, L. 388/2000 art. 118 c. 3: contributo integrativo 0,30 % per la formazione continua (INPS circolare 88/2023)"),
   (c5, .sscEmployer, "D.Lgs. 151/2001 art. 79 c. 1 a): contributo maternità 0,46 % per il settore dell'industria (INPS circolare 88/2023)"),
   (c6, .sscEmployer, "L. 41/1986 art. 31 c. 5, Tabella G (Industria): contributo malattia 2,22 % per gli operai del settore industria aventi diritto alle indennità economiche di malattia (INPS circolare 88/2023)"),
   (c7, .sscEmployer, "D.M. 21.2.1996 (2,48 %), L. 388/2000 art. 120 (-0,80 %), L. 266/2005 art. 1 c. 361-362 (-1,00 %): contributo ex CUAF 0,68 % (INPS circolare 88/2023)"),
   (c8, .sscEmployer, "L. 297/1982 art. 2, D.Lgs. 80/1992 art. 4, INPS circolare 88/2023, Ministero del Lavoro DD 103/2025 & DD 94/2026: contributo Fondo di garanzia TFR 0,20 %")]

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
  if c.isContrib c1 then
    let scope := (g.raw.getObjValAs? String "itCigsScope").toOption.getD ""
    let mean := (g.raw.getObjValAs? Int "itCigsPriorSixMonthMeanMilliEmployees").toOption.getD (-1)
    if scope == "article20_3ter" then some 60
    else if scope == "solidarityFund" then some 0
    else if scope == "ordinary" && mean >= 0 then some (if mean > 15000 then 60 else 0)
    else none
  else if c.isContrib c2 then
    let cls := (g.raw.getObjValAs? String "itCigoWorkerClass").toOption.getD ""
    let mean := (g.raw.getObjValAs? Int "itCigoPriorYearMeanMilliEmployees").toOption.getD (-1)
    if cls == "constructionManual" then some 470
    else if cls == "stoneManual" then some 330
    else if ["industrial", "constructionOffice", "stoneOffice"].contains cls && mean >= 0 then
      some (if mean > 50000 then 200 else 170)
    else none
  else none

def tfrTransferBp? (facts : Lean.Json) (field : String) : Option Int := do
  let proportion ← (facts.getObjValD field).getInt?.toOption
  guard (0 ≤ proportion && proportion ≤ BP)
  return proportion

def tfrDue (component : Contribution) (earnings : Int) (fraction : Option Int) : Int :=
  match fraction with
  | some transferred => divR component.round.mode (component.ticks earnings * (BP - transferred))
      (BP * BP * component.round.step) * component.round.step -- D.Lgs. 252/2005 art. 10(2): «nella stessa percentuale di TFR maturando conferito».
  | none => component.amount earnings

def tfrStatute (ordinary : String) (fraction : Option Int) : String :=
  if fraction.getD 0 > 0 then ordinary ++ "; D.Lgs. 252/2005 art. 10 c. 2: esonero nella stessa percentuale di TFR maturando conferito" else ordinary

def adultTfrFraction (g : CanonGlobal) (index : Nat) : Option Int :=
  let adults := TaxKernel.K.«adults».arr g.household.raw
  tfrTransferBp? ((adults[index]?).getD .null) "itQualifyingTfrTransferBp"

def wageComponent (g : CanonGlobal) (index : Nat) (wages : Int) (component : Contribution) (heading : Oecd) (statute : String) : Charge :=
  let fraction := if (g.year == 2025 || g.year == 2026) && component.isContrib c8 then adultTfrFraction g index else none
  charge heading component.name wages id (fun earnings => tfrDue component earnings fraction)
    (event := s!"adult {index + 1}") (level := .social) (bearer := .employer) (statute := tfrStatute statute fraction)

def payrollComponent (g : CanonGlobal) (employees average : Int) (component : Contribution) (heading : Oecd) (statute : String) : Charge :=
  let fraction := if (g.year == 2025 || g.year == 2026) && component.isContrib c8 then
    tfrTransferBp? (g.raw.getObjValD TaxKernel.K.«company».name) "itUniformQualifyingTfrTransferBp" else none
  charge heading component.name g.company.payroll id (fun _ => employees * tfrDue component average fraction)
    (event := "payroll") (level := .social) (statute := tfrStatute statute fraction)

def tfrTransferNotes (g : CanonGlobal) : List String :=
  if (g.year == 2025 || g.year == 2026) && (if g.entity == .company then g.company.payroll > 0 else g.household.adults.any (fun adult => 0 < adult.wages)) then
    ["2200 TFR guarantee fund: adult.itQualifyingTfrTransferBp, or company.itUniformQualifyingTfrTransferBp for a common fraction across the assessed payroll, denotes actual accrued TFR conferred by the liable employer to a qualifying complementary pension or statutory Treasury fund for the same assessment. No transfer inferred; absent or invalid fractions keep ordinary liability. Separate art. 10(3) relief is not computed."]
  else []

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      match declaredSchemeRate2025 g c with
      | some rate => charge o (if c.isContrib c2 then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) a.wages pos (fun x => divR .down (rate * x) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := "D.Lgs.148/2015 arts10,13,20(3-bis,3-ter),23(1-bis);declared finalscheme/workerclass and applicable prior-period meanheadcount;2025 employer share")
      | none => wageComponent g i a.wages c o st

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  contribs.map fun (c, o, st) =>
    match declaredSchemeRate2025 g c with
    | some rate => charge o (if c.isContrib c2 then "Contributo ordinario CIGO (categoria dichiarata)" else c.name) g.company.payroll pos (fun x => divR .down (rate * x) BP)
        (event := "payroll") (level := .social)
        (statute := "D.Lgs.148/2015 arts10,13,20(3-bis,3-ter),23(1-bis);uniform finalscheme/workerclass and applicable prior-period meanheadcount;2025 employer share on assessable payroll")
    | none => if g.year == 2025 && c.isContrib c2 then
      charge o (if n > 50 then "Contributo ordinario CIGO (imprese industriali oltre 50 dipendenti)" else "Contributo ordinario CIGO (imprese industriali fino a 50 dipendenti)")
        g.company.payroll pos (fun bill => divR .down (bill * (if n > 50 then 200 else 170)) BP)
        (event := "payroll") (level := .social)
        (statute := "D.Lgs. 148/2015 art.13(1)(a),(b): industrial CIGO 1.70% up to50, 2.00% above50; art.13(2): prior-year mean headcount, assumed equal to company.employees; https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:2015-09-14;148~art13!vig=2025-07-01")
    else payrollComponent g n (g.company.payroll / n) c o st

def useEmployerComparison (args : List String) (g : CanonGlobal) : Bool :=
  args.contains "--euromod" && g.year == 2025 && g.entity == .household && !explicitSchemeFacts2025 g

/-- EUROMOD CR Italy 2022–25 §2.6, Tables 2.17–18: 2025 monthly «Min 1047.55», «Max 10050.58»;
industrial blue-collar «IVS 23.81», «Unemployment 1.91», «T.F.R. 0.2», «Family allowances 0.68»,
«Redundancy Fund 2.80», «Sickness and Maternity 2.68». §4.2.2 annualizes the base.
This comparison is distinct from L. 335/1995 art. 2(18) and D.Lgs. 148/2015 arts. 13, 23. -/
def comparisonEmployerDue (wages : Int) : Int :=
  if wages ≤ 0 then 0 else
    let assessableCents := max (12 * 104755) (min (12 * 1005058) (100 * wages))
    divR .halfUp (assessableCents * (2381 + 191 + 20 + 68 + 280 + 268)) (100 * BP)

def comparisonEmployerCharges (g : CanonGlobal) : List Charge :=
  (g.household.adults.zipIdx.filter (fun (adult, _) => 0 < adult.wages)).flatMap fun (adult, idx) =>
    if (adultTfrFraction g idx).getD 0 > 0 then -- D.Lgs. 252/2005 art. 10(2): only this worker's qualifying accrual.
      contribs.map fun (component, heading, statute) => wageComponent g idx adult.wages component heading statute
    else [charge .sscEmployer "INPS datore: profilo industriale EUROMOD" adult.wages id comparisonEmployerDue
      (event := s!"adult {idx + 1}") (level := .social) (bearer := .employer)
      (statute := "EUROMOD CR Italy 2022–25 section 2.6, Tables 2.17–18; 2025 blue-collar comparison, not statutory payroll")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       if useEmployerComparison args g then comparisonEmployerCharges g else householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["IT 2200/3000: INPS page updated 2024-09-27; circolari 88/2023 and 26/2025; D.Lgs. 148/2015 artt. 13, 23; L. 92/2012 art. 2 c. 25, 71; D.Lgs. 151/2001 art. 79; L. 41/1986 art. 31 c. 5 Tabella G; L. 388/2000 art. 120; L. 266/2005 art. 1 c. 361-362; L. 297/1982 art. 2; Ministero del Lavoro DD 103/2025 & DD 94/2026"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if useEmployerComparison args g then
    ["EUROMOD IT_2025 employer comparison: industrial blue-collar rates and annualized common contribution base; no employer hiring incentives. Company payroll and explicitly declared scheme facts retain statutory treatment."]
    ++ (if g.household.adults.zipIdx.any (fun (adult, index) => 0 < adult.wages && (adultTfrFraction g index).getD 0 > 0) then
      ["A wage earner with a declared positive qualifying TFR transfer uses statutory employer components; other wage earners retain the requested comparison."] ++ tfrTransferNotes g else [])
  else
  tfrTransferNotes g ++ (if g.household.adults.any (fun a => 0 < a.wages) then ["2200 INPS employer profile convention: industrial employer > 50 employees, permanent blue-collar worker (operaio), total 31,58 % (IVS 23,81 % capped at massimale + CIGS 0,60 % + CIGO 2,00 % + NASpI 1,31 % + 0,30 % + maternità 0,46 % + malattia 2,22 % + ex CUAF 0,68 % + Fondo garanzia TFR 0,20 %). Not modelled: white-collar impiegati exemption from 2,22 % malattia, fixed-term +1,40 % NASpI surcharge (L. 92/2012 art. 2 c. 28), further TFR compensation (D.Lgs. 252/2005 art. 10 c. 3), INAIL occupational-injury premium, employer hiring incentives/exemptions, and pre-1996 workers without massimale"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.year == 2025 && g.entity == .company && g.company.payroll > 0 && !explicitSchemeFacts2025 g then ["industrial CIGO: company.employees is treated as the previous-year average headcount under D.Lgs.148/2015 art.13(2); unknown headcount retains the small-employer convention. Construction and stone-industry worker rates need a separate classification and are not represented."] else [])
  ++ (if explicitSchemeFacts2025 g then ["2025 CIGO/CIGS: declared final covered industry and worker grade; uniform annual status. CIGO mean headcount uses previous year, CIGS preceding six months, both in thousandths. CIGS ordinary excludes solidarity funds; article20_3ter requires final airline/airport or registered-political-body eligibility, solidarityFund means fund coverage without that exception. No automatic eligibility or transition inference. Employee CIGS uses the same declared scope on household input; other contribution components retain existing treatment. Whole-EUR result convention retained; cents and varying monthly assessment are outside this profile."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 11905
#guard c0.amount 200000 == 28716
#guard c1.amount 50000 == 300
#guard c1.amount 200000 == 1200
#guard c2.amount 50000 == 1000
#guard c2.amount 200000 == 4000
#guard c3.amount 50000 == 655
#guard c4.amount 50000 == 150
#guard c5.amount 50000 == 230
#guard c6.amount 50000 == 1110
#guard c7.amount 50000 == 340
#guard c8.amount 50000 == 100

end ItGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/dlgs148_2015_art13_vig20250701.txt: "i: a) 1,70 per cento della retribuzione imponibile ai fini previdenziali per i dipendenti delle imprese industriali che occupano fino a 50 dipendenti; b) 2,00 per cento della retribuzione imponibile a", quoted; 2,00 %): earnings 10,000 and 50,000, below any ceiling, bear 200 and 1,000
#guard ItGlobal.Social.c2.amount 10000 == 200
#guard ItGlobal.Social.c2.amount 50000 == 1000
-- provenance: statute (law/inps_circ88_2023.txt: "voratori sportivi assunti con contratto di lavoro subordinato Assicurazione Aliquota IVS 33% (di cui 9,19% a carico lavoratore) NASpI (contribuzione ordinaria) 1,31% NASpI (contribuzione Articolo 25,", quoted; NASpI 1,31 %): earnings 10,000 and 50,000, below any ceiling, bear 131 and 655
#guard ItGlobal.Social.c3.amount 10000 == 131
#guard ItGlobal.Social.c3.amount 50000 == 655
-- provenance: statute (law/dlgs151_2001_art79_vig20250701.txt: "i oneri di cui all'articolo 78, è dovuto dai datori di lavoro un contributo sulle retribuzioni di tutti i lavoratori dipendenti nelle seguenti misure: a) dello 0,46 per cento sulla retribuzione per il", quoted; maternità 0,46 %): earnings 10,000 and 50,000, below any ceiling, bear 46 and 230
#guard ItGlobal.Social.c5.amount 10000 == 46
#guard ItGlobal.Social.c5.amount 50000 == 230
-- provenance: statute (law/inps_circ88_2023.txt: "utive relative alle assicurazioni di malattia e maternità sono determinate nella medesima misura applicata per i lavoratori dello spettacolo e segnatamente: il 2,22 per cento per la malattia e lo 0,46", quoted; malattia 2,22 %): earnings 10,000 and 50,000, below any ceiling, bear 222 and 1,110
#guard ItGlobal.Social.c6.amount 10000 == 222
#guard ItGlobal.Social.c6.amount 50000 == 1110
-- provenance: statute (law/inps_circ88_2023.txt: "nucleo familiare pari all’1 per cento. Pertanto, in via generale, la misura del contributo ex CUAF in relazione ai lavoratori sportivi subordinati è pari allo 0,68 per cento (2,48 per cento meno 1,80", quoted; CUAF 0,68 %): earnings 10,000 and 50,000, below any ceiling, bear 68 and 340
#guard ItGlobal.Social.c7.amount 10000 == 68
#guard ItGlobal.Social.c7.amount 50000 == 340
-- B3 social statute tests: end

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/inps_circ26_2025.txt: "Anno 2025 Euro Massimale annuo della base contributiva 120.607,00" (L. 335/1995 art. 2 c. 18) and law/inps_circ88_2023.txt: "23,81 per cento a carico del datore di lavoro", quoted): ceiling 120,607, rate 23.81 %: ticks (rate bp x earnings) at 120,606 / 120,607 / 120,608 = 287,162,886 / 287,165,267 / 287,165,267; earnings above 120,607 add nothing, 120,606 counts less
#guard ItGlobal.Social.c0.ticks 120606 == 287162886
#guard ItGlobal.Social.c0.ticks 120607 == 287165267
#guard ItGlobal.Social.c0.ticks 120608 == 287165267
#guard ItGlobal.Social.c0.ticks 120608 == ItGlobal.Social.c0.ticks 120607 && ItGlobal.Social.c0.ticks 241214 == ItGlobal.Social.c0.ticks 120607
#guard decide (ItGlobal.Social.c0.ticks 120606 < ItGlobal.Social.c0.ticks 120607)
-- B4 contribution ceiling statute tests: end

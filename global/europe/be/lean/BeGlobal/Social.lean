import BeGlobal.Pit

/-!
# BE 2025: employer social contributions (2200) and payroll taxes (3000)

Source: ONSS (Office national de sécurité sociale), instructions administratives DmfA 2025/1, "Les cotisations ordinaires" (official administrative instructions, socialsecurity.be).
* "Le pourcentage de cotisation applicable est diminué pour ces travailleurs de 22,65 % à 19,88 % à partir du 1 er trimestre 2018." (catégories 1 et 3 de la réduction structurelle)
* "La cotisation de modération salariale ... s'élève à 5,67 % de la rémunération du travailleur, augmentée de 5,67 % des cotisations patronales dues."; "Le pourcentage de modération salariale applicable pour ces travailleurs est diminué de 5,67 % à 4,27 % à partir du 1 er trimestre 2018."
-/

namespace BeGlobal.Social
open TaxKernel TaxKernel.Global

/-- ONSS, private sector, structural-reduction category 1 (employés, 100 % pay): basic employer contribution 19,88 %
of the gross pay; wage moderation "5,67 % de la rémunération du travailleur, augmentée de 5,67 % des cotisations
patronales dues", lowered to 4,27 % for categories 1 and 3 from 2018: 4,27 % × (pay + 19,88 % of pay). -/
def onssBase (w : Int) : Int := w * 1988 / 10000
def onssModeration (w : Int) : Int := w * 11988 * 427 / 100000000

def contribs : List (String × (Int → Int) × Oecd × String) :=
  [("Cotisation patronale de base (secteur privé, catégorie 1)", onssBase, .sscEmployer, "ONSS instructions 2025/1: cotisation patronale de base 19,88 % (catégories 1 et 3 de la réduction structurelle, from 2018: loi 26.12.2015, loi 16.5.2016)"),
   ("Cotisation de modération salariale", onssModeration, .sscEmployer, "ONSS instructions 2025/1: 4,27 % de la rémunération augmentée de 4,27 % des cotisations patronales dues (catégorie 1)")]

/-- Loi-programme(I)24December2002 arts326,329-332; RD16May2003 arts2/3,
as amended by RD2July2025 art1, effective2025Q2/Q3; ONSS2025/3 indexedS0.
https://www.ejustice.just.fgov.be/eli/loi/2002/12/24/2002021488/justel
https://www.ejustice.just.fgov.be/eli/arrete/2003/05/16/2003012302/justel
https://www.socialsecurity.be/employer/instructions/dmfa/fr/2025-3/instructions/deductions/structuralreduction_targetgroupreductions/structuralreduction.html
Annualised2025Q3 full-quarter category1 profile: S=W=annualordinarypay/4,
mu=beta=1; alpha0.14,S0=11233.89,gamma0.15,S2=9360; each complement rounds
to cents before summing. The reduction cannot exceed base+moderation dues.
beStructuralEligibleFullTime declares full-quarter category1 entitlement
(defaulttrue); false declares no structural entitlement. Partial-quarter and
part-time calculations need additional facts and are outside this profile. -/
def structuralReductionCents2025 (w : Int) : Int :=
  let qCents := pos w * 25
  4 * (divR .halfUp (14 * pos (1123389 - qCents)) 100 +
       divR .halfUp (15 * pos (936000 - qCents)) 100)

def contributionAmounts2025 (g : CanonGlobal) (w : Int) : List (String × Int × String) :=
  let gross := onssBase w + onssModeration w
  let eligible := (g.raw.getObjValAs? Bool "beStructuralEligibleFullTime").toOption.getD true
  let reduction := if eligible then structuralReductionCents2025 w else 0
  let core := [("Cotisation patronale de base et moderation apres reduction structurelle",
    divR .down (pos (100 * gross - reduction)) 100,
    "Loi-programme24December2002arts326/329-332;RD16May2003arts2/3,as amendedRD2July2025art1;ONSS2025/3:S011233.89,S29360,alpha0.14,gamma0.15;annualisedQ3fulltimecategory1;reductioncappedbycoredues")]
  -- Loi29June1981art38(3)(9),(3bis): additional1.60%, plus5.67% on that
  -- contribution. The4.27% category1 reduction does not apply to this addition.
  -- Eligibility includes the statutory prior-reference-period average>=10 and
  -- absence of the enumerated worker exemptions; currentheadcount alone is not used.
  let additional := (g.raw.getObjValAs? Bool "beAdditionalEmploymentEligible").toOption.getD false
  if additional then core ++ [("Cotisation supplementaire emploi et moderation",
    divR .down (pos w * 160 * 10567) 100000000,
    "Loi29June1981art38(3)(9),(3bis):1.60%additionalemployment plus5.67%moderationonthaticontribution;finalstatutoryeligibilitydeclared;notreducedbystructuralcredit")]
  else core

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    if g.year == 2025 then
      (contributionAmounts2025 g a.wages).map fun (nm, due, st) =>
        charge .sscEmployer nm a.wages id (fun _ => due) (event := s!"adult {i + 1}")
          (level := .social) (bearer := .employer) (statute := st)
    else
      contribs.map fun (nm, f, o, st) =>
        charge o nm a.wages id (fun x => f x) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  if g.year == 2025 then
    (contributionAmounts2025 g avg).map fun (nm, due, st) =>
      charge .sscEmployer nm g.company.payroll id (fun _ => n * due) (event := "payroll")
        (level := .social) (statute := st)
  else
    contribs.map fun (nm, f, o, st) =>
      charge o nm g.company.payroll id (fun _ => n * f avg) (event := "payroll") (level := .social)
        (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["BE 2200/3000: ONSS instructions, quarter 2025/1"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if g.year == 2025 then
    ["2025 profile annualises Q3 ordinarycategory1 full-quarter wages at100%; beStructuralEligibleFullTime(defaulttrue) declares full-time full-quarter entitlement, beAdditionalEmploymentEligible(defaultfalse) declares allart38(3)(9)conditions includinghistoricalaverage>=10 andworkerexemptions. Companyworkers have equalpay andstatus. Calendarquarterchanges, part-time/partialquarterwork, categories2/3, manualworker108%base, FFE/asbestos/accidentextras, andtheJuly2025high-basic-salaryexemption remainunrepresented. ExistinggrosscorewholeEURrounding retained; statutoryreduction rounds eachcomplement to cents. NoPITdeductionchange."]
  else
  (if g.household.adults.any (fun a => 0 < a.wages) then ["employés (pay at 100 %) taken: manual workers' 108 % base and holiday-pay contributions (5,57 % + 10,27 %), the réduction structurelle on low pay, the fonds amiante (0,01 %), accidents du travail (0,02 %), Fonds de fermeture and the 1,60 % sector contributions not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees"] else [])

#guard onssBase 50000 == 9940
#guard onssBase 200000 == 39760
#guard onssModeration 50000 == 2559
#guard onssModeration 200000 == 10237

end BeGlobal.Social

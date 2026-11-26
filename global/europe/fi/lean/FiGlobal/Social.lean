import FiGlobal.Pit

/-!
# FI 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Eläketurvakeskus (Finnish Centre for Pensions, statutory body), "Lakisääteiset sosiaalivakuutusmaksut Suomessa 2025" (`baltic/fi/refs/etk_sosiaalivakuutusmaksut_2025.pdf`, text `etk_2025.txt`, kept by the 1.x model).
* "Työeläkevakuutusmaksu kokonaisuudessaan on keskimäärin 24,85 % työntekijän palkasta. ... Työnantajan osuudeksi työeläkevakuutusmaksusta jää keskimäärin 17,38 %."
* "Vuonna 2025 työnantajan osuus on 0,20 % tai 0,80 % riippuen työantajan koko palkkasummasta."
* "Työnantajan sosiaaliturvamaksu (= sairausvakuutusmaksu) on 1,87 % palkasta."
-/

namespace FiGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Työeläkevakuutusmaksu (työnantajan osuus, keskimäärin)", sched := Schedule.flat 1738, ceiling := -1 }
def c1 : Contribution := { name := "Työnantajan sairausvakuutusmaksu", sched := Schedule.flat 187, ceiling := -1 }
def c2 : Contribution := { name := "Työttömyysvakuutusmaksu (työnantaja)", sched := Schedule.flat 20, ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "TyEL; Eläketurvakeskus 2025: työnantajan osuus keskimäärin 17,38 %"),
   (c1, .sscEmployer, "Sairausvakuutuslaki 18 luku; Eläketurvakeskus 2025: 1,87 % palkasta"),
   (c2, .sscEmployer, "Laki työttömyysetuuksien rahoituksesta; Eläketurvakeskus 2025: 0,20 % (pienempi palkkasumma)")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- Law751/2024, effective1January2025, amending555/1998section18(1)-(4).
https://www.finlex.fi/fi/lainsaadanto/saadoskokoelma/2024/751
Ordinary employer0.20% to2455500EUR,0.80%above. Stateenterprises0.43%
and universities0.49%above; qualifyingpart-owner wages remain0.20%.
Company payroll is the entire insurable employer wage bill, not divided by
headcount. This profile requires covered workers and wages; mixedpart-owner
pay, small-employer exemption, age/foreign-insurance exceptions need facts. -/
def unemploymentCompany2025 (g : CanonGlobal) : Int :=
  let wages := pos g.company.payroll
  let kind := (g.raw.getObjValAs? String "fiUnemploymentEmployerKind").toOption.getD "ordinary"
  let upperRate := if kind == "stateEnterprise" then 43
    else if kind == "university" then 49 else if kind == "partOwners" then 20 else 80
  divR .down (20 * min wages 2455500 + upperRate * pos (wages - 2455500)) BP

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id
      (fun _ => if g.year == 2025 && c.name == c2.name then unemploymentCompany2025 g else n * c.amount avg)
      (event := "payroll") (level := .social)
      (statute := if g.year == 2025 && c.name == c2.name then
        "Law555/1998section18as amended751/2024:2025employer0.20%to2455500EUR,then0.80%;stateenterprise0.43%,university0.49%,part-owner0.20%flat" else st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["FI 2200/3000: ETK leaflet for 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["TyEL employer share taken at the 2025 average (it varies by employer size, insurer and the employee's age band); accident and group life insurance (insurer tariffs) not modelled"] else [])
  ++ (if g.year != 2025 && g.entity == .company && g.company.payroll > 2000000 then ["unemployment insurance 0,80 % on the payroll above the threshold (the threshold is not in the leaflet) not modelled: 0,20 % on the whole payroll"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.year == 2025 && g.entity == .company then ["2025unemploymentcontribution uses total employer insurable payroll, with2455500EURthreshold. fiUnemploymentEmployerKind may be ordinary(default),stateEnterprise,university,partOwners(allpayqualifying). Mixedownership, small-employer exemption, age and foreign-insurance exclusions require further facts; company.payroll must already be insurable wages. Pension/health calculations and household employer profile remain as before."] else [])

#guard c0.amount 50000 == 8690
#guard c0.amount 200000 == 34760
#guard c1.amount 50000 == 935
#guard c1.amount 200000 == 3740
#guard c2.amount 50000 == 100
#guard c2.amount 200000 == 400

end FiGlobal.Social

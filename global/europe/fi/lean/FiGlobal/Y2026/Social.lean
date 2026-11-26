import FiGlobal.Social

/-!
# FI 2026: employer contributions (2200) (fi 11 from the ETK page)

* TyEL: Eläketurvakeskus page "Työeläkemaksut" (captured 19.11.2026),
  "Vahvistetut ... työeläkevakuutusmaksuprosentit ... vuodelle 2026": TyEL kokonaismaksukertymä 24,4 % työtulosta,
  työntekijän maksuosuus 7,3 % (2025: 24,85 %; 7,15 % / 8,65 %). Employer average 2026 taken as 24,4 - 7,3 = 17,10 %
  (derived from an estimated total; the 2025 model used ETK's stated 17,38 %).
* Sairausvakuutusmaksu: VNa 1026/2025 3 §: 1,91 % of wages paid in 2026 (2025: 1,87 %) (A).
* Työttömyysvakuutusmaksu: laki 1111/2025 (555/1998 18 §, from 1.1.2026): 0,31 % to a payroll of 2 509 500 EUR,
  1,23 % above (2025: 0,20 % / 2 455 500 / 0,80 %) (A); applied as 0,31 % on the whole payroll, as the 2025 model.
-/

namespace FiGlobal.Y2026.Social
open TaxKernel TaxKernel.Global FiGlobal.Social

def c0_26 : Contribution := { c0 with sched := Schedule.flat 1710 }
def c1_26 : Contribution := { c1 with sched := Schedule.flat 191 }
def c2_26 : Contribution := { c2 with sched := Schedule.flat 31 }

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "TyEL; ETK 2026: kokonaismaksu 24,4 %, työntekijän osuus 7,3 %: työnantajan osuus keskimäärin 17,10 % (derived)"),
   (c1_26, .sscEmployer, "Sairausvakuutuslaki 18 luku 23 §; VNa 1026/2025 3 §: 1,91 % palkasta (2026)"),
   (c2_26, .sscEmployer, "Laki työttömyysetuuksien rahoituksesta 18 § (laki 1111/2025): 0,31 % (palkkasumma enintään 2 509 500 euroa)")]

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs26.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs26.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["TyEL employer share 2026 taken as ETK's total 24,4 % less the employee's 7,3 % (it varies by employer size and insurer); accident and group life insurance (insurer tariffs) not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 2509500 then ["unemployment insurance 1,23 % on the payroll above 2 509 500 EUR (laki 1111/2025) not applied: 0,31 % on the whole payroll"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- 50 000 of wages: TyEL 8 550 (2025: 8 690), health 955 (935), unemployment 155 (100)
#guard c0_26.amount 50000 == 8550
#guard c0.amount 50000 == 8690
#guard c1_26.amount 50000 == 955
#guard c1.amount 50000 == 935
#guard c2_26.amount 50000 == 155
#guard c2.amount 50000 == 100

end FiGlobal.Y2026.Social

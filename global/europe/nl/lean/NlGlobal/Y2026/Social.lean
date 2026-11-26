import NlGlobal.Social

/-! # Netherlands 2026: employer contributions (2200/3000), rewritten from `NlGlobal.Social` (2025)

Belastingdienst, tabellen 2026 (RESEARCH_ERRATA nl 14, 15, A; RESUME 9):
* Zvw art. 42-43 werkgeversheffing 2026: 6,10 % (2025: 6,51 %), maximum bijdrage-inkomen € 79.409 (2025: € 75.864);
* Wfsv art. 27 AWf laag 2,74 % (unchanged), maximum premieloon € 79.409 (Wfsv art. 17 (1));
* Wfsv art. 36 (1) Aof hoog 7,63 % (2025: 7,64 %);
* Wet kinderopvang art. 1.10 (1) opslag 0,50 % (unchanged). Ufo 0,68 % and Whk not modelled (as 2025). -/

namespace NlGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { NlGlobal.Social.c0 with sched := Schedule.flat 610, ceiling := 79409 }
def c1 : Contribution := { NlGlobal.Social.c1 with ceiling := 79409 }
def c2 : Contribution := { NlGlobal.Social.c2 with sched := Schedule.flat 763, ceiling := 79409 }
def c3 : Contribution := { NlGlobal.Social.c3 with ceiling := 79409 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Zvw art. 42-43; 2026: 6,10 %, maximum bijdrage-inkomen € 79.409 (Belastingdienst tabellen 2026)"),
   (c1, .sscEmployer, "Wfsv art. 27 (1), (3), art. 17 (1); 2026: 2,74 %, maximum premieloon € 79.409 (Belastingdienst tabellen 2026)"),
   (c2, .sscEmployer, "Wfsv art. 36 (1); 2026: 7,63 % (Belastingdienst tabellen 2026)"),
   (c3, .sscEmployer, "Wet kinderopvang art. 1.10 (1); 2026: 0,50 % (Belastingdienst tabellen 2026)")]

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

-- 50 000: 6,10 % = 3 050 (2025: 6,51 % = 3 255); 200 000: 6,10 % x 79 409 = 4 843,95, rounded down as the 2025 family (2025: 4 938)
#guard c0.amount 50000 == 3050 && NlGlobal.Social.c0.amount 50000 == 3255
#guard c0.amount 200000 == 4843 && NlGlobal.Social.c0.amount 200000 == 4938
-- 77 000: between the two maxima (capped at 75 864 in 2025, not in 2026): AWf 2,74 % x 77 000 = 2 109,80 -> 2 109
#guard c1.amount 77000 == 2109 && NlGlobal.Social.c1.amount 77000 == 2078
#guard c2.amount 100000 == 6058 && NlGlobal.Social.c2.amount 100000 == 5796
#guard c3.amount 50000 == NlGlobal.Social.c3.amount 50000

end NlGlobal.Y2026.Social

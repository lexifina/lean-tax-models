import ItGlobal.Social

/-! # Italy 2026: 2200/3000 employer contributions

* IVS FPLD employer share 23,81 % (IVS 33 %, employee 9,19 %: INPS page, no amending act; RESEARCH_ERRATA 2026-11-22,
) on pay up to the massimale 122.295 € for 2026 (L. 335/1995 art. 2 c. 18; INPS circolare n. 6 del 30.1.2026
  § 6; errata). 2025: 120.607 €.
* CIGS 0,60 % and CIGO 1,70 % (D.Lgs. 148/2015 artt. 13, 23): unchanged (entries 16-17, B: L. 199/2025
  read in full by keyword, no amendment). -/

namespace ItGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { ItGlobal.Social.c0 with ceiling := 122295 }

def ev26 : String := "; 2026: massimale 122.295 (INPS circ. 6/2026 § 6), rates unchanged (L. 199/2025 read; B)"

def contribs : List (Contribution × Oecd × String) :=
  ItGlobal.Social.contribs.map fun (c, o, st) =>
    ((if c.name == ItGlobal.Social.c0.name then c0 else c), o, st ++ ev26)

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
    if c.name == ItGlobal.Social.c2.name then
      charge o (if n > 50 then "Contributo ordinario CIGO (imprese industriali oltre 50 dipendenti)" else c.name)
        g.company.payroll pos (fun bill => divR .down (bill * (if n > 50 then 200 else 170)) BP)
        (event := "payroll") (level := .social)
        (statute := "D.Lgs148/2015 art13(1)(a),(b), current2026 text: 1,70% fino a50 dipendenti; 2,00% oltre50; art13(2): company.employees supplies declared prior-year mean. Official Normattiva vig2026-11-26 fetched26Nov2026")
    else charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev => householdCharges g ++ companyCharges g }]

-- the massimale: 23,81 % x 122.295 = 29.118,44 (2025: x 120.607 = 28.716,53)
#guard c0.amount 200000 == ItGlobal.Social.c0.amount 200000 + (2381 * (122295 - 120607) + 5000) / 10000
#guard c0.amount 100000 == ItGlobal.Social.c0.amount 100000

end ItGlobal.Y2026.Social

import SeGlobal.Social

/-!
# SE 2026: arbetsgivaravgifter (2200) and allmän löneavgift (3000) (y2026 S3)

Source: research entries 13-14 (sweden-law HEAD and övergångsbestämmelser) and
RESEARCH_ERRATA 2026-11-22: Socialavgiftslagen 2 kap. 26 § 18,80 % (Lag 2025:1362; 2025: 19,80 %) and lag (1994:1920)
om allmän löneavgift 3 § 12,62 % (Lag 2025:1360; 2025: 11,62 %), both from 2026-01-01. The total (31,42 %) is
unchanged; only the split between 2200 and 3000 moves. The young-person reductions stay unmodelled (flagged).
-/

namespace SeGlobal.Y2026.Social
open TaxKernel TaxKernel.Global SeGlobal.Social

def c0_26 : Contribution := { c0 with sched := Schedule.flat 1880 }
def c1_26 : Contribution := { c1 with sched := Schedule.flat 1262 }

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "Socialavgiftslagen (2000:980) 2 kap. 26 §: 18,80 procent (Lag 2025:1362, from 2026-01-01)"),
   (c1_26, .payroll, "Lag (1994:1920) om allmän löneavgift 3 §: 12,62 procent (Lag 2025:1360, from 2026-01-01)")]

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
  [{ name := "2200/3000 employer contributions", covers := [.payroll, .sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g }]

#guard c0_26.amount 50000 == 9400
#guard c0.amount 50000 == 9900
#guard c1_26.amount 50000 == 6310
#guard c1.amount 50000 == 5810
#guard c0_26.amount 200000 + c1_26.amount 200000 == c0.amount 200000 + c1.amount 200000

end SeGlobal.Y2026.Social

import BaGlobal.Social
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Bosnia and Herzegovina (FBiH) 2026: employer contributions at 5 % all year (2200; builder X1)

Research `y2026/research/ba.json` entry 11 (reviewer C3, B): Zakon o izmjenama Zakona o doprinosima FBiH (Sl. novine FBiH 33/25) art. 4 sets the employer
contributions at 2,5 % PIO + 2 % health + 0,5 % unemployment = 5 % from 1.7.2025, so for all of 2026 (the 2025 model takes the average 7,75 % of 10,5 %
to 30.6.2025 and 5 % after). No 2026 amending act was found; the repository does not hold the act, so the absence of one is not proven (B). -/

namespace BaGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c26 : Contribution := { name := "Doprinosi na plaću (poslodavac, FBiH)", sched := Schedule.flat 500 }

-- provenance: property (well-formedness of the parameter record)
theorem c26_valid : TaxKernel.Contribution.wf c26 = true := by decide

def st26 : String := "Zakon o doprinosima FBiH čl. 10 t. 2 as amended by Sl. novine FBiH 33/25 čl. 4 (from 1.7.2025): 2,5 % PIO + 2 % zdravstvo + 0,5 % nezaposlenost = 5 % for all of 2026"

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    -- Zakon o doprinosima član 7 (1)-(2): the base is at least the lowest wage where the adult states full-time work or hours
    charge .sscEmployer c26.name a.wages id (fun x => c26.amount (BaTax.contribBase 2026 ((TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null) x)) (event := s!"adult {i + 1}") (level := .social)
      (bearer := .employer) (statute := st26)

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  [charge .sscEmployer c26.name g.company.payroll id (fun _ => n * c26.amount avg) (event := "payroll") (level := .social) (statute := st26)]

def family26 : Family :=
  { name := "2200 employer contributions (gap pass)", covers := [.sscEmployer],
    run := fun _ g _ => householdCharges26 g ++ companyCharges26 g }

def notes26 (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then ["2200 (gap pass): company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c26.amount 100000 == 5000
#guard c26.amount 24000 == 1200
#guard BaGlobal.Social.gxc0.amount 100000 == 7750

end BaGlobal.Y2026.Social

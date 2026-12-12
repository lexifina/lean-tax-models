import LaGlobal.Pit

/-!
# Lao PDR 2025: employer social security (2200)

(B.) Law on Social Security No. 54/NA (2018) arts. 74, 77: employer 6 % of the wage up to LAK 4,500,000 a month (PwC 2026; LA 2025-FIX-B17: before it, no ceiling was applied).
-/

namespace LaGlobal.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Social security (employer 6 %)" a.wages (fun w => min (pos w) (12 * 4500000)) (fun b => divR .down (600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Law on Social Security 54/NA arts. 74, 77; base capped at LAK 4,500,000 a month (art. 77; PwC Worldwide Tax Summaries Lao PDR, reviewed 7.8.2026; LA 2025-FIX-B17)")) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [60000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 120000000 }] } } []).map (·.due) == [3240000]

end LaGlobal.Social

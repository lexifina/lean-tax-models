import PkGlobal.Social

/-! # Pakistan, key 2026 (FY 2026-27): employer EOBI contribution (2200) (builder B3, reviewer R3 pk 12)

Employees' Old-Age Benefits Act 1976 s. 9: employer 5 % of the minimum wage (EOBI home page via IA 27.3.2026). Federal
minimum wage Rs 40,700 a month from 1.7.2026 (Budget 2026-27, news; the Finance Division O.M. of 21.8.2026 not readable):
Rs 2,035 a month, Rs 24,420 a year. B, flagged: no EOBI notice applying Rs 40,700 was found and Dawn (1.7.2026) reports
contributions disputed in court on a prevailing Rs 40,000 (Rs 24,000 a year). -/

namespace PkGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def eobiYear26 : Int := 12 * divR .halfUp (500 * 40700) BP

def eobiF26 : Family :=
  { PkGlobal.Social.eobiF with
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
        charge .sscEmployer "EOBI (5 % of the minimum wage)" a.wages id (fun _ => eobiYear26) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := "EOBI Act 1976 s. 9 (minimum wage Rs 37,000); 2026: FY 2026-27 minimum wage Rs 40,700 a month (Budget 2026-27, secondary; no EOBI notice applying it found, contributions disputed on a prevailing Rs 40,000: B flagged; reviewer R3 pk 12)") }

-- Rs 2,035 a month in FY 2026-27 (24 420 a year) against Rs 1,850 (22 200) in FY 2025-26
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eobiYear26 == 24420
#guard (eobiF26.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }, { wages := 0 }] } } []).map (·.due) == [24420]
#guard (PkGlobal.Social.eobiF.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [22200]
#guard (eobiF26.run [] { id := "t", entity := .company, household := { id := "t", adults := [{ wages := 1000000 }] } } []).length == 0
#guard eobiF26.name == PkGlobal.Social.eobiF.name

end PkGlobal.Y2026.Social

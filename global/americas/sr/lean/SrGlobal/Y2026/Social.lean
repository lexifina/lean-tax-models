import SrGlobal.Social
import TaxKernel.WellFormed

/-!
# Suriname 2026: employer pension estimate

Wet Algemeen Pensioen 2014 arts. 8(1)-(8), 10(1)-(2); S.B. 2023 no. 118 arts. I-II revised the commencement base. 2026: legacy estimate, not a verified assessment; current monthly base and allocation not established.
-/

namespace SrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def ap26 : Contribution := Contribution.flatCapped "Algemeen Pensioen premie (werkgeversaandeel)" 425 SrGlobal.Social.maxGrondslag

-- provenance: property (well-formedness of the parameter record)
theorem ap26_valid : TaxKernel.Contribution.wf ap26 = true := by decide
def fam26 : Family := employerFamily "2200 Algemeen Pensioen (werkgever)" [ap26] "Wet Algemeen Pensioen 2014 arts. 8(1)-(8), 10(1)-(2); S.B. 2023 no. 118 arts. I-II revised the commencement base. 2026: legacy estimate, not a verified assessment; current monthly base and allocation not established." (inBp := 10000) (oecd := .sscEmployer) (level := .social)

def families : List Family := [fam26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "Algemeen Pensioen employer: Legacy estimate uses the superseded 2014 maximum, not a verified 2026 assessment. Current monthly limits, minimum, applicable plan and actual employee/employer allocation are not established. Health insurance (Wet Nationale Basiszorgverzekering) premium not modelled."

-- the changed rate, 2026 and 2025: 4.25 % vs 4 % of 50,000; at the ceiling SRD 60,000: 2,550 vs 2,400
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ap26.amount 50000 == 2125
#guard SrGlobal.Social.ap.amount 50000 == 2000
#guard ap26.amount 1000000 == 2550
#guard SrGlobal.Social.ap.amount 1000000 == 2400

end SrGlobal.Y2026.Social

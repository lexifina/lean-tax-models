import SrGlobal.Pit
import SrGlobal.Assessment
import TaxKernel.WellFormed

/-!
# Suriname 2025: employer contributions (2200)

Wet Algemeen Pensioen 2014 arts. 8(1)-(8), 10(1)-(2); S.B. 2023 no. 118 arts. I-II revised the commencement base. Legacy estimate uses the superseded 2014 maximum, not a verified 2025 assessment. Current monthly limits, minimum, applicable plan and actual employee/employer allocation are not established.
-/

namespace SrGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def maxGrondslag : Int := 60000
def ap : Contribution := Contribution.flatCapped "Algemeen Pensioen premie (werkgeversaandeel)" 400 maxGrondslag

-- provenance: property (well-formedness of the parameter record)
theorem ap_valid : TaxKernel.Contribution.wf ap = true := by decide
def fam1 : Family := employerFamily "2200 Algemeen Pensioen (werkgever)" [ap] "Wet Algemeen Pensioen 2014 arts. 8(1)-(8), 10(1)-(2); S.B. 2023 no. 118 arts. I-II revised the commencement base. 2025: legacy estimate, not a verified assessment; current monthly base and allocation not established." (inBp := 10000) (oecd := .sscEmployer) (level := .social)

def families : List Family := [fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "Algemeen Pensioen employer: Legacy estimate uses the superseded 2014 maximum, not a verified 2025 assessment. Current monthly limits, minimum, applicable plan and actual employee/employer allocation are not established. Health insurance (Wet Nationale Basiszorgverzekering) premium not modelled."

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ap.amount 50000 == 2000
#guard ap.amount 1000000 == ap.amount maxGrondslag

end SrGlobal.Social

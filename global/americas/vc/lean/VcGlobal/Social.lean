import VcGlobal.Pit
import TaxKernel.WellFormed

/-!
# Saint Vincent and the Grenadines 2025: employer National Insurance (2200)

Source: National Insurance Services, "Employers' Guide" (nissvg.org), an archived copy of 21 April 2025
(`vc/law/nis_employers_guide_wb2025.html`, ARCHIVE_INDEX.tsv), an official secondary source for the National Insurance
Act Cap. 296 regulations (facts paraphrased): contributions total 13 % of insurable earnings, 6 % from the employee and
7 % from the employer; earnings are insurable up to $62,400 a year ($5,200 a month, $1,200 a week). (The live page, fetched 2026-11-21, reads 14 %, employee 6.5 %, employer
7.5 %: a later change.) Grade B.
-/

namespace VcGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

def nis : Contribution := Contribution.flatCapped "National Insurance (employer)" 700 62400

-- provenance: property (well-formedness of the parameter record)
theorem nis_valid : TaxKernel.Contribution.wf nis = true := by decide
def sscF : Family := employerFamily "2200 National Insurance employer" [nis] "NIS Employers' Guide (capture 21 April 2025): employer 7 % of insurable earnings up to $62,400 a year"

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer NIS 7 % to $62,400 a year (rate of the April 2025 guide; a change later in 2025 would not be seen); the employment-injury-only 0.5 % for employees outside the pension branch not distinguished"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nis.amount 50000 == 3500
#guard nis.amount 100000 == 4368

end VcGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/nis_employers_guide_wb2025.txt (NIS employers guide, 21 Apr 2025 copy): "the employer pays 7%. Insurable earnings will correspond to all earnings up to $62, 400.00 per year", quoted): ceiling 62,400, rate 7 %: ticks (rate bp x earnings) at 62,399 / 62,400 / 62,401 = 43,679,300 / 43,680,000 / 43,680,000; earnings above 62,400 add nothing, 62,399 counts less
#guard VcGlobal.Social.nis.ticks 62399 == 43679300
#guard VcGlobal.Social.nis.ticks 62400 == 43680000
#guard VcGlobal.Social.nis.ticks 62401 == 43680000
#guard VcGlobal.Social.nis.ticks 62401 == VcGlobal.Social.nis.ticks 62400 && VcGlobal.Social.nis.ticks 124800 == VcGlobal.Social.nis.ticks 62400
#guard decide (VcGlobal.Social.nis.ticks 62399 < VcGlobal.Social.nis.ticks 62400)
-- B4 contribution ceiling statute tests: end

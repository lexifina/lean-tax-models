import DmGlobal.Pit
import TaxKernel.WellFormed

/-!
# Dominica 2025: employer Social Security contributions (2200)

Sources: Social Security (Collection of Contributions) (Amendments) Regulations 2008, S.R.O. 8 of 2008 (in force 1 March
2008; the 1.x builder's copy `world/B13-caribbean/dm/law/acts/..._2008_SRO_8_o.pdf`, re-OCR at 400 dpi): Schedule
"Rates of Contributions as a percentage of Insurable Earnings ... (1) Employees excluding those at 2 below 4% 7%; (2)
Categories of employees exempted from the provisions of the Protection of Employment Act ... 4% 6.75%"; S.R.O. 22 of
2019 (in force 1 March 2019; dominica.gov.dm PDF via an archived copy, `dm/law/ss_coll_amend_sro22_2019.pdf`) reg. 3: insurable
earnings "$1617" weekly and "$7000" monthly. Grade B: the Schedule is headed "for period commencing on the appointed
date to 31st December, 2008" and no later rate schedule is in the government list of Social Security S.R.O.s (the 2018
and 2019 S.R.O.s change the surcharge and the ceiling only), so the 2008 rates are read as continuing; the 1.x model
reads the employee's 4 % the same way.
-/

namespace DmGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon DmGlobal

def ss : Contribution := Contribution.flatCapped "Social Security (employer)" 775 (7000 * 12)

-- provenance: property (well-formedness of the parameter record)
theorem ss_valid : TaxKernel.Contribution.wf ss = true := by decide
def sscF : Family := employerFamily "2200 Social Security employer" [ss] "DSS Employees page (captures 3.10.2024, 6.12.2024, 12.6.2025, 16.10.2025): employer 7.75 % for employees with redundancy cover (7.50 % for the others, not distinguished); insurable earnings $7,000 a month (S.R.O. 22 of 2019); DM 2025-FIX-B17 (the 7 % of S.R.O. 8 of 2008 is stale)"

/-- Self-employed income ceiling a year: DSS Self-employed Payment of Contributions page (13.12.2026): "subject to a
maximum income of $84,000.00". -/
def selfCeiling : Int := 84000

/-- Self-employed ages: DSS home page (13.12.2026): "If you are between the ages of 16 and 65, gainfully employed, and
you are your own boss you are Self-Employed" (read as 16 or over and under 65). -/
def selfAgeFrom : Nat := 16
def selfAgeTo : Nat := 65

/-- Self-employed Social Security: the share of income up to the annual ceiling (DSS Self-employed page: 13.50 % in 2025,
13.75 % from 1.1.2026, on the preceding year's income up to 84,000 a year; the model takes the year's own self-employment
income, listed). -/
def selfFee (rateBp inc : Int) : Int := divR .down (rateBp * min (pos inc) selfCeiling) BP

def selfFamily (rateBp : Int) (statute : String) : Family :=
  { name := "2300 Social Security self-employed", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0 && a.age ≥ selfAgeFrom && a.age < selfAgeTo).map fun (a, i) =>
        charge .sscSelf "Social Security (self-employed)" a.selfEmployment (fun w => min (pos w) selfCeiling) (fun b => divR .down (rateBp * b) BP)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity) (statute := statute) }

def selfF : Family := selfFamily 1350 "DSS Self-employed page (captures 19.5.2025): 13.50 % of income up to 84,000 a year; DM 2025-FIX-B17"

def families : List Family := [sscF, selfF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "employer Social Security 7.75 % to $7,000 a month (DSS pages, 2025); the 7.50 % rate for employees outside the Protection of Employment Act is not distinguished; the self-employed contribution is on the preceding year's income, taken here on the year's own self-employment income"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ss.amount 60000 == 4650
#guard ss.amount 100000 == 6510
#guard selfFee 1350 100000 == 11340
#guard selfFee 1350 50000 == 6750

end DmGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/ss_coll_amend_sro22_2019.txt, S.R.O. 22 of 2019 amending the definition of insurable earnings: "in paragraph (ii) by deleting the figure $6000 and substituting the figure $7000" (a month): 12 x 7,000 = 84,000, quoted): ceiling 84,000; earnings above 84,000 add nothing, 83,999 counts less
#guard DmGlobal.Social.ss.ticks 84001 == DmGlobal.Social.ss.ticks 84000 && DmGlobal.Social.ss.ticks 168000 == DmGlobal.Social.ss.ticks 84000
#guard decide (DmGlobal.Social.ss.ticks 83999 < DmGlobal.Social.ss.ticks 84000)
-- B4 contribution ceiling statute tests: end

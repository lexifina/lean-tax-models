import TtGlobal.Social
import TtGlobal.Y2026.PitLine

/-! # Trinidad and Tobago 2026: employer National Insurance (2200) at the 16.2 % schedule (y2026 S3)
NIB "Earnings Classes and Contributions from 05 January 2026 (Based on a contribution rate of 16.2%)"
(research/src/tt/NISContributions_20260105.pdf, official): employer's weekly contribution = 2 x the employee's
(class XVI: 339.00 = 2 x 169.50). The 2025 family with the 2026 copy's employee contribution (`TtTax26.person`). -/

namespace TtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon TtGlobal

def employerNis (a : Adult) : Int := divR .down (2 * (TtTax26.person a).nis) 100

def statute : String := "NIA Chap. 32:01 Sched. 2; NIB schedule from 5.1.2026 (16.2 %): employer = 2 x employee"

def sscF : Family :=
  { name := "2200 NIS employer (Table A9)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "NIS (employer)" g.company.payroll id (fun _ => payrollAmount (fun w => employerNis { age := 40, wages := w }) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := statute)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => employerNis a > 0).map fun (a, i) =>
          flatCharge .sscEmployer "NIS (employer)" (employerNis a) (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := statute) }

def families : List Family := [sscF]

-- class XVI all year: 52 x 339.00 = 17 628 (2025: 52 x 276.20 = 14 362); class I: 52 x 29.20 = 1 518 (2025: 1 237)
#guard employerNis { age := 40, wages := 200000 } == 17628 && TtGlobal.Social.employerNis { age := 40, wages := 200000 } == 14362
#guard employerNis { age := 40, wages := 14040 } == 1518 && TtGlobal.Social.employerNis { age := 40, wages := 14040 } == 1237
-- uninsurable below 200 a week, and from age 65: nothing in both years
#guard employerNis { age := 40, wages := 10000 } == 0 && employerNis { age := 65, wages := 50000 } == 0

end TtGlobal.Y2026.Social

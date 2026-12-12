import TtGlobal.Social
import TtGlobal.Y2026.PitLine

/-! # Trinidad and Tobago 2026: employer National Insurance (2200) at the 16.2 % schedule (builder 2, y2026 S3)
NIB "Earnings Classes and Contributions from 05 January 2026 (Based on a contribution rate of 16.2%)"
(research/src/tt/NISContributions_20260105.pdf, official, A): employer's weekly contribution = 2 x the employee's
(class XVI: 339.00 = 2 x 169.50). The 2025 family with the 2026 copy's employee contribution (`TtTax26.person`). -/

namespace TtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon TtGlobal

def classZ26 : List Int :=
  [220, 320, 430, 556, 684, 832, 980, 1130, 1296, 1466, 1642, 1830, 2030, 2249, 2455, 2543]

def employerNis (adult : Adult) : Int :=
  if TtGlobal.Social.injuryOnlyAge adult then
    TtGlobal.Social.injuryEmployerNis TtTax26.nisA9 classZ26 TtTax26.weeks adult
  else divR .down (2 * (TtTax26.person adult).nis) 100

def statute : String := "NIA Chap. 32:01 Sched. 2; NIB schedule from 5.1.2026 (16.2 %): employer = 2 x employee"

def injuryStatute : String := "NIA Chap. 32:01 ss. 36(2), 37(2), Second Schedule Table A10 Class Z (Finance Act 14/2025 s. 8): employer-only injury coverage from 5 January 2026"

def sscF : Family :=
  { name := "2200 NIS employer (Table A9)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "NIS (employer)" g.company.payroll id (fun _ => payrollAmount (fun w => employerNis { age := 40, wages := w }) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := statute)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => employerNis a > 0).map fun (a, i) =>
          flatCharge .sscEmployer "NIS (employer)" (employerNis a) (event := s!"adult {i + 1}") (level := .social)
            (bearer := .employer) (statute := if TtGlobal.Social.injuryOnlyAge a then injuryStatute else statute) }

def families : List Family := [sscF]

-- class XVI all year: 52 x 339.00 = 17 628 (2025: 52 x 276.20 = 14 362); class I: 52 x 29.20 = 1 518 (2025: 1 237)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerNis { age := 40, wages := 200000 } == 17628 && TtGlobal.Social.employerNis { age := 40, wages := 200000 } == 14362
#guard employerNis { age := 40, wages := 14040 } == 1518 && TtGlobal.Social.employerNis { age := 40, wages := 14040 } == 1237
#guard employerNis { age := 40, wages := 10000 } == 0
#guard employerNis { age := 65, wages := 10400 } == 114
#guard employerNis { age := 15, wages := 10399 } == 0
#guard classZ26.length == TtTax26.nisA9.length

end TtGlobal.Y2026.Social

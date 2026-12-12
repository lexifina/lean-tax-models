import CaGlobal.Social
import CaGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Canada 2026: employer CPP and EI (2200)

* **EI Act s. 68** (unchanged): "an employer shall pay a premium equal to 1.4 times the employees' premiums". The 2026
  employee premium is the 2026 PIT line's (`pitLine26`): 1.63 % up to the maximum insurable earnings $68,900 (ESDC note
  on open.canada.ca, RESEARCH_ERRATA ca pit, A); so the employer pays 2.282 % to $68,900, at most $1,572.30
  (RESEARCH_ERRATA ca 16, reviewer C3, A).
* **CPP s. 9 (1), (1.1), (1.2)** (rates unchanged since 2024-12-17): the employer pays the employee's contribution; the
  2026 employee contribution is the 2026 PIT line's: YMPE $74,600, exemption $3,500, 5.95 % (max $4,230.45); YAMPE
  $85,000, 4 % (max $416) (CRA, RESEARCH_ERRATA ca pit reviewer E, A; RESUME 9, build/b2/ca_patch26_cpp.py).
* Ontario EHT stays in its own 2025 family (2026 unknown). -/

namespace CaGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon CaGlobal

/-- Employer EI per adult from the 2026 line's per-person `eiCents` (cents to dollars, down; as the 2025 family). -/
def eiEmployerOf (p : Lean.Json) : Int := divR .down (14 * TaxKernel.K.«eiCents».int p) 1000

def statuteEI : String :=
  "Employment Insurance Act s. 68: 1.4 x the employee's premium; 2026 employee rate 1.63 % to MIE $68,900 (ESDC 2026 note; RESEARCH_ERRATA ca 16, A): 2.282 %"

def statuteCPP : String :=
  "Canada Pension Plan s. 9 (1), (1.1), (1.2): equal to the employee's; 2026 YMPE $74,600, exemption $3,500, 5.95 %; YAMPE $85,000, 4 % (CRA 2026, RESEARCH_ERRATA ca pit reviewer E, A)"

set_option linter.unusedVariables false in
def sscF : Family :=
  { name := "2200 employer CPP and EI", covers := [.sscEmployer],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let ps := CaGlobal.Social.personsOf (pitLine26 args g.household.raw)
      (ps.zipIdx.filter fun (p, _) => (CaGlobal.Social.employerOf p).1 + eiEmployerOf p > 0).flatMap fun (p, i) =>
        [flatCharge .sscEmployer "CPP employer contribution" (CaGlobal.Social.employerOf p).1 (event := s!"adult {i + 1}")
           (level := .social) (bearer := .employer) (statute := statuteCPP),
         flatCharge .sscEmployer "EI employer premium" (eiEmployerOf p) (event := s!"adult {i + 1}") (level := .social)
          (bearer := .employer) (statute := statuteEI)] }

def families : List Family := [sscF]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.household.adults.any (·.wages > 0) && TaxKernel.K.«employerOntarioPayroll».int g.household.raw ≤ 0 then
    ["3000 Ontario Employer Health Tax on a household's wages: 1.95 % of Ontario remuneration, with an exemption of $1,000,000 only for an employer whose total Ontario remuneration is at most $5,000,000 (EHT Act s. 2 (2), s. 2.1); the employer's total payroll is not known: not charged (state household.employerOntarioPayroll)"]
   else []) ++
  CaGlobal.Social.wsibNote "2026" args g

/-- 2026 (builder 5, research I c2025/ca.json entry 18): WSIB 2026 premium rates (secondary, grade B): average "$1.23
per $100 of insurable payroll"; maximum insurable earnings "$121,700" (2025: $117,000). -/
def wsibF26 : Family := CaGlobal.Social.wsibFor 123 121700 "WSIA 1997 s. 81; WSIB 2026 premium rates: average $1.23 per $100 of insurable earnings to $121,700 (secondary)"

/-! Guards: employer EI on wages through the 2026 line and the 2025 family. -/
def eiEmp26 (w : Nat) : Int :=
  ((CaGlobal.Social.personsOf (pitLine26 [] (hh w))).map eiEmployerOf).foldl (. + .) 0
def eiEmp25 (w : Nat) : Int :=
  ((CaGlobal.Social.personsOf (origLine [] (hh w))).map (fun p => (CaGlobal.Social.employerOf p).2)).foldl (. + .) 0
-- 50 000: 1.4 x 815.00 = 1 141 (2025: 1.4 x 820.00 = 1 148)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eiEmp26 50000 == 1141 && eiEmp25 50000 == 1148
-- above the MIE: 1.4 x 1 123.07 = 1 572.30 -> 1 572 (2025: 1.4 x 1 077.48 = 1 508.47 -> 1 508)
#guard eiEmp26 100000 == 1572 && eiEmp25 100000 == 1508
-- between the two MIEs: 67 000 is above 65 700 (2025 capped) and below 68 900 (2026 not capped): 1.4 x 1 092.10
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eiEmp26 67000 == 1528 && eiEmp25 67000 == 1508
#guard eiEmp26 0 == 0
def cppEmp26 (w : Nat) : Int :=
  ((CaGlobal.Social.personsOf (pitLine26 [] (hh w))).map (fun p => (CaGlobal.Social.employerOf p).1)).foldl (. + .) 0
def cppEmp25 (w : Nat) : Int :=
  ((CaGlobal.Social.personsOf (origLine [] (hh w))).map (fun p => (CaGlobal.Social.employerOf p).1)).foldl (. + .) 0
-- above the YAMPE: 5.95 % x 71 100 = 4 230.45 + 4 % x 10 400 = 416 -> 4 646 (2025: 4 034.10 + 396 -> 4 430)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cppEmp26 100000 == 4646 && cppEmp25 100000 == 4430
-- between the YMPEs: 73 000 is below 2026's 74 600 (no CPP2) and above 2025's 71 300 (CPP2 4 % x 1 700 = 68)
#guard cppEmp26 73000 == 4135 && cppEmp25 73000 == 4034 + 68

-- builder 5: WSIB 2026 (1.23 % to $121,700) against 2025 (1.25 % to $117,000): 60,000 -> 738 (750); 121,700 -> 1,496
-- (1,462); the ceiling moved: 120,000 -> 1,476 in 2026, 1,462 in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CaGlobal.Social.wsib 123 121700 60000 == 738
#guard CaGlobal.Social.wsib 123 121700 121700 == 1496
#guard CaGlobal.Social.wsib 123 121700 120000 == 1476 && CaGlobal.Social.wsib 125 117000 120000 == 1462
#guard CaGlobal.Social.wsib 123 121700 200000 == 1496

end CaGlobal.Y2026.Social

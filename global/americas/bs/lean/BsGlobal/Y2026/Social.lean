import BsGlobal.Social

/-! # The Bahamas 2026: National Insurance with the July 2026 ceiling (2100 in the PIT line, 2200)

Research pit and entry 16: rates unchanged (employee 4.65 %, employer 6.65 %:
Fifth Schedule (S.I. 37/2024) + reg. 23 (1A); Deloitte Bahamas Highlights 2026, January 2026); the biennial adjustment of
1.7.2026 (2010 amendments to the NI Regulations, reg. 52) raises the ceiling on insurable wages from $3,510 to $3,597 a
month ($810 -> $830 a week; Tribune 4.6.2026 and Nassau Guardian 8.6.2026, read through search extracts). 2026 = January-June
at $3,510 a month and July-December at $3,597, wages spread evenly (half the annual wage in each half-year). The 2025
model uses $3,510 all year (BS 2025-FIX-1, BsGlobal/Pit.lean). -/

namespace BsGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

/-- Annual contribution at `bp` with the two half-year ceilings of 2026. -/
def ni26 (nm : String) (bp : Int) (w : Int) : Int :=
  (Contribution.flatCapped nm bp (3510 * 6)).amount (half1 (pos w)) + (Contribution.flatCapped nm bp (3597 * 6)).amount (half2 (pos w))

def ceiling26 : Int := 3510 * 6 + 3597 * 6

def note26 : String :=
  "NI ceiling $3,510 a month to June 2026 and $3,597 from July 2026 (biennial adjustment of 1.7.2026 under reg. 52; press reports): contributions capped there, wages spread evenly over the year"
def law26 : String :=
  "no income tax act in force; NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %; ceiling $3,510 a month to June 2026, $3,597 from July 2026 (reg. 52 biennial adjustment)"

def out26 (c : Canon) : Out := outWith (ni26 "nationalInsurance" BsTax.rate) (· > ceiling26) note26 law26 c

def k26 : Country := { country25 with compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence26 : String :=
  "Employee NI 4.65 % unchanged (Fifth Schedule, reg. 23 (1A); Deloitte Bahamas Highlights 2026); ceiling $3,510 a month to 30.6.2026 and $3,597 from 1.7.2026 (biennial adjustment under reg. 52, Tribune 4.6.2026, Nassau Guardian 8.6.2026); no income tax (pit, B)"

def st26 : String :=
  "NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 5.9 % + reg. 23 (1A) 0.75 % = 6.65 %; ceiling $3,510 a month to June 2026, $3,597 from July 2026 (reg. 52 biennial adjustment of 1.7.2026)"

/-- The employer's contribution as `employerFamily` books it, with the 2026 half-year ceilings. -/
def sscF26 : Family :=
  { name := "2200 National Insurance employer", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        [charge .sscEmployer "National Insurance (employer)" g.company.payroll id
          (fun _ => payrollAmount (ni26 "National Insurance (employer)" 665) g.company)
          (event := "payroll") (level := .social) (bearer := .entity) (statute := st26)]
      else
        (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
          charge .sscEmployer "National Insurance (employer)" a.wages id (ni26 "National Insurance (employer)" 665)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := st26) }

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0)) "employer NI 6.65 % to the ceiling of $3,510 a month (January-June 2026) and $3,597 (July-December 2026); the 65+ rate (5.4 %) not modelled"

-- the changed ceiling: wages 100,000 a year (above both ceilings): employer 6.65 % of 21,060 + 21,582 = 1,400 + 1,435 = 2,835
-- (2025: 6.65 % of 42,120 = 2,800); employee 4.65 %: 979 + 1,003 = 1,982 (2025: 1,958); below the ceilings both years agree
#guard ni26 "x" 665 100000 == 2835 && BsGlobal.Social.ni.amount 100000 == 2800
#guard ni26 "x" BsTax.rate 100000 == 1982 && ni25.amount 100000 == 1958
#guard ni26 "x" 665 20000 == BsGlobal.Social.ni.amount 20000
#guard (out26 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 1982
#guard (out25 { id := "t", adults := [{ wages := 100000 }] }).employeeSocial == 1958
#guard (sscF26.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [2835]

end BsGlobal.Y2026

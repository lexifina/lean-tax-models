import NaGlobal.Social
import NaGlobal.FamilyIds

/-! # Namibia 2026: MSD Fund employer contribution (2200)

Reviewer R6 na 2 (changed, A): GN 236 of 2026 (Government Gazette 8975 of 15.7.2026, signed 2.7.2026, with effect from
1.3.2026) substitutes the basic-wage proviso of the Regulations GN 198 of 1995 reg. 1: maximum basic wage N$12 500 a
month from 1.3.2026 (N$14 000 from 1.3.2027, outside this key); the rate (reg. 8: 0,9 % a side) is unchanged. The
heading's 2026 period is the calendar year (NaGlobal/Periods.lean), so the annual ceiling per employee is
2 x 11 000 (January, February) + 10 x 12 500 = 147 000. The family keeps its 2025 name. Builder B7. -/

namespace NaGlobal.Y2026
open TaxKernel TaxKernel.Global

def msdStatute26 : String :=
  "Social Security Act 34 of 1994 s. 21; Regulations GN 198 of 1995 reg. 8 (0,9 %); maximum basic wage N$11 000 a month to 28.2.2026 and N$12 500 from 1.3.2026 (reg. 1 proviso as substituted by GN 236 of 2026, Government Gazette 8975 of 15.7.2026, with effect from 1.3.2026): annual ceiling 2 x 11 000 + 10 x 12 500 = N$147 000 per employee (reviewer R6 na 2, A)"

def msd26Base : Family :=
  R4.payrollCapFamily .sscEmployer "Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$11 000 a month to February 2026, N$12 500 from March 2026)" 90 (2 * 11000 + 10 * 12500) msdStatute26

def msd26 : Family := Family.withFamilyId ( { msd26Base with name := NaGlobal.msd.name }) NaGlobal.FamilyIds.fam2200MaternityLeaveSickLeaveAndDeathBe

/- Guards. Payroll 264 000 for one employee (22 000 a month, above both ceilings): 0,9 % x 147 000 = 1 323 in 2026,
0,9 % x 132 000 = 1 188 through the 2025 family. Payroll 120 000 (10 000 a month, below both): 1 080 in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((msd26.run [] NaGlobal.msdT []).map (·.due)) == [1323]
#guard ((NaGlobal.msd.run [] NaGlobal.msdT []).map (·.due)) == [1188]
def msdL : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 120000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((msd26.run [] msdL []).map (·.due)) == [1080]
#guard ((msd26.run [] msdL []).map (·.due)) == ((NaGlobal.msd.run [] msdL []).map (·.due))
#guard msd26.name == NaGlobal.msd.name

end NaGlobal.Y2026

-- B2 payroll tests: begin (expected values: arithmetic on the rate and ceiling quoted in this module, checked by the build tools; not the model's output)
-- provenance: statute (Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$1; rate 0,9 %, ceiling 147 000 a year = 147,000 a year, quoted): 10,000 employees paid the ceiling - 1, the ceiling, the ceiling + 1 each; due = rate x min(wage, ceiling) x 10,000
#guard ((NaGlobal.Y2026.msd26Base.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1469990000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13229910]
#guard ((NaGlobal.Y2026.msd26Base.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1470000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13230000]
#guard ((NaGlobal.Y2026.msd26Base.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1470010000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [13230000]
-- B2 payroll tests: end

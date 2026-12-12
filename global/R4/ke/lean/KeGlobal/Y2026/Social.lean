import KeGlobal.Social

/-! # Kenya 2026: NSSF employer contribution (2200)

NSSF Act 2013 (Cap. 258) s. 20 and Third Schedule, year 4 from February 2026 (NSSF notice to employers, A; research
ke.json entry 9, reviewer D): UEL 108,000 a month (January 2026 still year 3, 72,000). The 2025 family's annual cap per
employee on the same pattern: 72,000 + 11 x 108,000 = 1,260,000 (2025: 828,000). Rate6% unchanged. The annual limit alone does not price the monthly transition; cap each month for12equalpay months. -/

namespace KeGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- Ordinary coveredworker with12equal full-month wages, no contracted-out
TierII scheme. Cap each monthly payment before summing: s2 pensionableearnings,
s20(1)/(2), ThirdSchedule and officialYear4notice (February2026).
January72000 retains the existingYear3 limit; ThirdSchedule2xNAE and current
Year4notice3xNAE108000 imply it at the same36000NAE, but a datedYear3notice
has not been read. Januarylimit carried forward,2026unverified.
Each monthly charge is rounded down to the model's wholecurrency unit. -/
def nssfAmount26 (w : Int) : Int :=
  divR .down (600 * min (pos w) (12 * 72000)) (12 * BP)
  + 11 * divR .down (600 * min (pos w) (12 * 108000)) (12 * BP)

def nssf26 : Family :=
  { name := "2200 NSSF employer contribution", covers := [.sscEmployer],
    run := fun _ g _ =>
      let st := "NSSF ActCap258 s2(monthlypensionableearnings),s20(1)/(2),ThirdSchedule; officialYear4notice:108000UEL fromFebruary2026,6% employer;12equal fullmonths, monthly wholeunitfloor; January72000 carried forward,2026unverified; no contracted-outTierII"
      if g.entity == .company then
        if g.company.payroll <= 0 then [] else
        let n : Int := max 1 (g.company.employees : Int)
        [charge .sscEmployer "NSSF Tier I + Tier II employer contribution (6 % monthly limits)" g.company.payroll id
          (fun _ => n * nssfAmount26 (g.company.payroll / n))
          (event := "payroll") (level := .social) (statute := st)]
      else
        (g.household.adults.zipIdx.filter (fun (a, _) => a.wages > 0)).map fun (a, i) =>
          charge .sscEmployer "NSSF Tier I + Tier II employer contribution (6 % monthly limits)" a.wages id nssfAmount26
            (event := s!"adult {i+1}") (level := .social) (bearer := .employer) (statute := st) }

def socialFamilies26 : List Family := [nssf26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((nssf26.run [] KeGlobal.nssfT []).map (·.due)) == [75600]
#guard ((KeGlobal.nssf.run [] KeGlobal.nssfT []).map (·.due)) == [49680]
def lowT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 600000, employees := 1 } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((nssf26.run [] lowT []).map (·.due)) == [36000]
#guard ((KeGlobal.nssf.run [] lowT []).map (·.due)) == [36000]

end KeGlobal.Y2026

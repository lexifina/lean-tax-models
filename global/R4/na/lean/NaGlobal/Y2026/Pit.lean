import NaGlobal.Model

/-! # Namibia 2026: the PIT line (year of assessment 1.3.2026-28.2.2027) with the 2026 MSD ceiling

Income tax unchanged for the year of assessment ending 28.2.2027 (reviewer R6 na pit, B: the Legal Assistance Centre lists
of every Government Gazette of 2025 and 2026 show no Income Tax amendment Act, so Schedule 4, s. 34A and the retirement
cap stand). The employee MSD share in the 1.x line (`NaTax.msdEmployeeMonthly`, 0,9 % of monthly remuneration up to
N$11 000) takes the ceiling N$12 500 a month for the whole key (from 1.3.2026 to 28.2.2027; GN 236 of 2026, reviewer R6
na 2, A; N$14 000 applies from 1.3.2027, the next key). Only `employeeSocial` and the two MSD details change. The
vendored 1.x (NaTax) is not edited. Builder B7. -/

namespace NaGlobal.Y2026.Pit
open TaxKernel

/-- GN 198/1995 reg. 8 (a), reg. 1 proviso as substituted by GN 236 of 2026: 0,9 % of monthly remuneration in the band
N$500-12 500. -/
def msdEmployeeMonthly26 (m : Int) : Int :=
  if m < 500 then 0 else divR .halfUp (90 * min m 12500) BP

/-- Employer and employee together (1,8 %), the 1.x detail at the 2026 ceiling. -/
def msdCombinedMonthly26 (m : Int) : Int :=
  if m < 500 then 0 else divR .halfUp (180 * min m 12500) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard msdEmployeeMonthly26 12500 = 113 ∧ msdEmployeeMonthly26 20000 = 113 ∧ msdEmployeeMonthly26 11000 = 99 ∧
  msdEmployeeMonthly26 499 = 0

def out26 (c : HouseholdLine) : Out :=
  let o := NaTax.out c
  let msd := sumInts (c.adults.map fun a => 12 * msdCombinedMonthly26 (divR .down a.wages 12))
  let w5 := (c.bool? "w5Contrib").getD true
  let msdEe := if w5 then sumInts (c.adults.map fun a => 12 * msdEmployeeMonthly26 (divR .down a.wages 12)) else 0
  { o with
    employeeSocial := msdEe
    detail := o.detail.map fun (k, v) =>
      if k == "msdEmployee" then (k, Lean.toJson msdEe)
      else if k == "msdCombinedEmployerEmployee" then (k, Lean.toJson msd) else (k, v)
    unsupported := o.unsupported ++
      ["2026: MSD maximum basic wage N$12 500 a month from 1.3.2026 (GN 236 of 2026, Government Gazette 8975 of 15.7.2026, with effect from 1.3.2026)"] }

def k26 : Country :=
  { NaTax.country with
    name := "Namibia (year of assessment ending 28 Feb 2027)"
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

/- Guards: 240 000 of wages (20 000 a month): employee MSD 12 x 113 = 1 356 in 2026, 12 x 99 = 1 188 in 2025; income
tax equal. 120 000 (10 000 a month, below both ceilings): equal. -/
def hM : HouseholdLine := { id := "m", adults := [{ age := 40, wages := 240000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hM).employeeSocial == 1356 ∧ (NaTax.country.computeWith [] hM).employeeSocial == 1188
#guard (k26.computeWith [] hM).incomeTax == (NaTax.country.computeWith [] hM).incomeTax
def hL : HouseholdLine := { id := "l", adults := [{ age := 40, wages := 120000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hL).employeeSocial == (NaTax.country.computeWith [] hL).employeeSocial
#guard (k26.computeWith [] hL).incomeTax == (NaTax.country.computeWith [] hL).incomeTax

end NaGlobal.Y2026.Pit

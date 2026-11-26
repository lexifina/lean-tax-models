import MtGlobal.Social

/-! # Malta 2026: 2200 Class 1 employer contribution (2026-11-23)

Research mt 12 (/ RW1): employer 10 % of the basic weekly wage, a fixed EUR 55.93 a week from a basic weekly wage of EUR 559.31 (born from 1.1.1962), 2025: EUR 54.43 from 544.29.
Same reading as the 2025 family (`MtGlobal.Social`): 10 % of the annual wages up to 52 x 559.30 = 29 084 EUR (at most 2 908 EUR a year; 2025: 28 303 / 2 830). The weekly minimum
(EUR 22.94 per side from a basic weekly wage of 229.45, 2025: 22.18) and the lower ceiling of persons born before 1.1.1962 are not modelled in either year. -/

namespace MtGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def c26 : Contribution := { MtGlobal.Social.gxc0 with ceiling := 29084 }

def st26 : String := "Social Security Act (Cap. 318) Class 1: employer 10 % of the basic weekly wage, at most 55.93 EUR a week from 1.1.2026 (band ceiling 559.30 EUR a week; born from 1.1.1962): 2 908 EUR a year (Social Security Department 2026 table)"

def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    charge .sscEmployer c26.name a.wages id (fun x => c26.amount x) (event := s!"adult {i + 1}") (level := .social)
      (bearer := .employer) (statute := st26)

def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  [charge .sscEmployer c26.name g.company.payroll id (fun _ => n * c26.amount avg) (event := "payroll") (level := .social) (statute := st26)]

def family26 : Family :=
  { name := "2200 employer contributions (gap)", covers := [.sscEmployer], run := fun _ g _ => householdCharges g ++ companyCharges g }

def notes26 (g : CanonGlobal) : List String :=
  if (g.entity == .company && g.company.payroll > 0) || g.household.adults.any (fun a => 0 < a.wages) then
    ["MT 2200 (2026): Class 1 employer 10 % to 559.30 EUR a week read as 52 weeks of the annual wages; the weekly minimum contribution and the lower ceiling of persons born before 1.1.1962 are not applied; company payroll spread over its employees"]
  else []

#guard c26.amount 20000 == 2000
#guard c26.amount 29084 == 2908
#guard c26.amount 60000 == 2908
#guard c26.amount 60000 > MtGlobal.Social.gxc0.amount 60000

end MtGlobal.Y2026.Social

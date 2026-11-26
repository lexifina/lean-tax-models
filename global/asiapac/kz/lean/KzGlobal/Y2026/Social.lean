import KzGlobal.Social

/-!
# Kazakhstan 2026: employer social contributions, pension contribution, OSMS (2200)

. Source: Social Code of 20.04.2023 No. 224-VII as consolidated (old.adilet.zan.kz
K2300000224, read on 2026-11-22); Law on OSMS (Z1500000405) art. 27;
МЗП 2026 = 85 000 (budget law No. 239-VIII), as in 2025.
* **art. 251 п. 1**: ОПВР "с 1 января 2026 года – в размере 3,5 процента" (2025: 2,5 %). **п. 2**: the monthly base
  "не должен превышать 50-кратный минимальный размер заработной платы": on the year's wages at most
  50 × 85 000 × 12 = 51 000 000 (the floor of one МЗП a month is not applied).
* art. 244 п. 1 social contributions 5 % (base cap 7 МЗП, art. 245: 7 140 000 a year) and the OSMS employer 3 % (cap
  40 МЗП: 40 800 000): unchanged, as in the 2025 family.
-/

namespace KzGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- art. 251 п. 2: 50 МЗП a month (85 000), on the year's wages. -/
def opvrCap26 : Int := 50 * 85000 * 12

def fam26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "Социальные отчисления (5 %)" a.wages (fun w => min (pos w) 7140000) (fun b => divR .down (500 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) art. 244 п. 1, art. 245 (base cap 7 МЗП); 2026: unchanged"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "ОПВР (employer 3.5 %)" a.wages (fun w => min (pos w) opvrCap26) (fun b => divR .down (350 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Code (2023) art. 251 п. 1 (3,5 % from 1.1.2026), п. 2 (base at most 50 МЗП a month)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "ОСМС (employer 3 %)" a.wages (fun w => min (pos w) 40800000) (fun b => divR .down (300 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Law on OSMS (2015) art. 27; 2026: unchanged")) }

def families26 : List Family := [fam26]

private def hh (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }

-- ОПВР 3.5 % in 2026, 2.5 % in 2025; the other two unchanged
#guard (fam26.run [] (hh 1000000) []).map (·.due) == [50000, 35000, 30000]
#guard (KzGlobal.Social.fam0.run [] (hh 1000000) []).map (·.due) == [50000, 25000, 30000]
-- art. 251 п. 2 cap: 51 000 000 a year (both sides)
#guard opvrCap26 == 51000000
#guard (fam26.run [] (hh 51000000) []).map (·.due) == [357000, 1785000, 1224000]
#guard (fam26.run [] (hh 60000000) []).map (·.due) == [357000, 1785000, 1224000]
#guard (fam26.run [] (hh 50000000) []).map (·.due) == [357000, 1750000, 1224000]

/-! ## 3000 social tax
Tax Code 2025 art. 557 п. 1: 6 % of the employer's payroll from 1.1.2026 (9.5 % in 2025), no longer reduced by the social contributions;
minimum monthly base 14 МРП (МРП 2026 = 4 325: 60 550 a month), no ceiling. Read on the year's wages: base at least 12 × 60 550 = 726 600
(the exception for the month of hire or dismissal is not modelled). The 1.8 % rate for agricultural producers is not applied (no input). -/

/-- Minimum yearly base: 12 months of 14 × МРП 4 325. -/
def socTaxFloor26 : Int := 12 * 14 * 4325

def socTaxF26 : Family :=
  { name := "3000 social tax", covers := [.payroll],
    run := fun _ g _ => if g.entity == .company then [] else (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
      charge .payroll "Социальный налог (6 %)" a.wages (fun w => max w socTaxFloor26) (fun b => divR .down (600 * b) BP) (event := s!"adult {i + 1}") (bearer := .employer) (statute := "Tax Code 2025 (No. 214-VIII) art. 557 п. 1: 6 % from 1.1.2026, not reduced by social contributions; minimum base 14 МРП a month (МРП 4 325)") }

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (fun a => a.wages > 0) then
    ["3000 social tax: the 1.8 % rate for agricultural producers and processors is not applied (no input); the minimum base of 14 МРП a month is read on the year's wages (12 months), without the exception for the month of hire or dismissal"]
  else []

-- 6 % of the wages, floor 726 600 a year (60 550 a month), no reduction by the social contributions (2025: 9.5 % of 90 % less 5 %)
#guard socTaxFloor26 == 726600
#guard (socTaxF26.run [] (hh 1000000) []).map (·.due) == [60000]
#guard (socTaxF26.run [] (hh 500000) []).map (·.due) == [43596]
#guard (socTaxF26.run [] (hh 726600) []).map (·.due) == [43596]
#guard (socTaxF26.run [] (hh 0) []).length == 0
#guard (KzGlobal.Social.socTaxF.run [] (hh 1000000) []).map (·.due) == [35500]
#guard (notes26 (hh 1000000)).length == 1

end KzGlobal.Y2026.Social

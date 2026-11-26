import VnGlobal.Model

/-! # Viet Nam 2026: employer social, health and unemployment insurance (2200). sixth session.
Research D2 (entry 10): BHXH + BHYT (employer 17.5 % + 3 %) on wages capped at 20 x lương cơ
sở: 2,340,000 to 30.6.2026 and 2,530,000 from 1.7.2026 (Nghị định 161/2026 art. 3 (2)), i.e. 46.8 m then 50.6 m a month;
BHTN (employer 1 %) capped at 20 x the region I minimum wage, 5,310,000 from 1.1.2026 (106.2 m a month; the 2025 model
took the BHXH cap for BHTN). Annual wages are spread evenly: six months under each BHXH cap. -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def siBase26 (w : Int) : Int :=
  perPeriod 6 (fun m => min (pos m) 46800000) (half1 w) + perPeriod 6 (fun m => min (pos m) 50600000) (half2 w)
def uiBase26 (w : Int) : Int := perPeriod 12 (fun m => min (pos m) 106200000) w

def socialF26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
     run := fun _ g _ => if g.entity == .company then [] else
       ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
         [charge .sscEmployer "BHXH + BHYT (employer 20.5 %)" a.wages siBase26 (fun b => divR .down (2050 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Luật BHXH 41/2024 art. 33-34 (17.5 %), Luật BHYT (3 %): wages up to 20 x lương cơ sở, 2,340,000 to 30.6.2026 and 2,530,000 from 1.7.2026 (Nghị định 161/2026 art. 3 (2)); B"),
          charge .sscEmployer "BHTN (employer 1 %)" a.wages uiBase26 (fun b => divR .down (100 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Luật Việc làm: 1 % on wages up to 20 x the region I minimum wage, 5,310,000 from 1.1.2026; B")]) }

def socialFamilies26 : List Family := [socialF26]

def hh (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }
-- below every cap: 20.5 % + 1 % of 100 m, as the 2025 family's 21.5 %
#guard (socialF26.run [] (hh 100000000) []).map (·.due) == [20500000, 1000000]
#guard ((VnGlobal.Social.fam0).run [] (hh 100000000) []).map (·.due) == [21500000]
-- 1 200 m (100 m a month): BHXH base 6 x 46.8 m + 6 x 50.6 m = 584.4 m -> 119,802,000; BHTN 12 x 100 m -> 12 m;
-- 2025: 21.5 % x 561.6 m = 120,744,000
#guard (socialF26.run [] (hh 1200000000) []).map (·.due) == [119802000, 12000000]
#guard ((VnGlobal.Social.fam0).run [] (hh 1200000000) []).map (·.due) == [120744000]
-- BHTN cap: 1 500 m (125 m a month) -> 12 x 106.2 m x 1 % = 12,744,000
#guard (socialF26.run [] (hh 1500000000) []).map (·.due) == [119802000, 12744000]

end VnGlobal.Y2026

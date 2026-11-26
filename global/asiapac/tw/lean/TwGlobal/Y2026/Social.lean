import TwGlobal.Model

/-!
# Taiwan 2026: employer social insurance (2200)
PwC Taiwan corporate other taxes (20.8.2026): labour insurance 11.5 % + employment insurance 1 %, employer 70 % (8.75 %), top grade 45,800
a month, unchanged; National Health Insurance 5.17 % x 60 % x 1.56 = 4.839 % of the insured salary, rate and dependants unchanged, the
monthly cap raised from TWD 219,500 to 313,000 (3,756,000 a year) from 1.1.2026; labour pension 6 % up to 150,000 a month, unchanged.
Occupational accident insurance is still not modelled (as in 2025). The 2025 family with the one cap changed.
-/

namespace TwGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "勞工保險 + 就業保險 (employer 8.75 %)" a.wages (fun w => min (pos w) 549600) (fun b => divR .down (875 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "勞工保險條例 arts. 13, 15; 就業保險法 art. 40; 2026: unchanged (11.5 % + 1 %, employer 70 %, top grade 45,800 a month; PwC Taiwan corporate other taxes 20.8.2026)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "全民健康保險 (employer 4.839 %)" a.wages (fun w => min (pos w) 3756000) (fun b => divR .down (4839 * b) 100000) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "全民健康保險法 arts. 18, 27; 2026: 5.17 % x 60 % x 1.56 = 4.839 % unchanged, the insured salary cap raised from TWD 219,500 to 313,000 a month (3,756,000 a year) from 1.1.2026 (PwC Taiwan corporate other taxes 20.8.2026, B; the cap date as stated by PwC for 2026)"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "勞工退休金 (employer 6 %)" a.wages (fun w => min (pos w) 1800000) (fun b => divR .down (600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "勞工退休金條例 art. 14; 2026: 6 % up to 150,000 a month unchanged (PwC Taiwan corporate other taxes 20.8.2026)")) }

def families : List Family := [fam0]

private def one (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }

#guard (fam0.run [] (one 600000) []).map (·.due) == [48090, 29034, 36000]
#guard (fam0.run [] (one 3756000) []).map (·.due) == [48090, 181752, 108000]
#guard (fam0.run [] (one 5000000) []).map (·.due) == [48090, 181752, 108000]
#guard (fam0.run [] (one 2634000) []).map (·.due) == [48090, 127459, 108000]

end TwGlobal.Y2026.Social

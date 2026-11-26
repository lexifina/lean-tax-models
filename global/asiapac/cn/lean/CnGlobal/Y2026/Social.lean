import CnGlobal.Social

/-!
# China 2026 (Beijing): employer social insurance (2200)
京人社发〔2026〕7号 一 (Beijing 人社局, 21.8.2026): from July 2026 the monthly contribution
base for pension, unemployment, work injury and medical insurance is capped at 36,348 yuan (floor 7,270); to June 2026
the 2025-26 limits apply (cap 35,811, floor 7,162). An annual wage is taken as paid evenly: half in each part of the
year, each half capped at 6 months of its cap (214,866 + 218,088 = 432,954 a year). Employer rates 16 % and 0.5 % as in
2025 (implied by the notice's unemployment amount). The floor is not applied, as in 2025.
-/

namespace CnGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- Annual contribution base 2026: January-June at the 35,811 cap, July-December at the 36,348 cap. -/
def base26 (w : Int) : Int := min (pos w / 2) (6 * 35811) + min (pos w - pos w / 2) (6 * 36348)

def fam26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "基本养老保险 (employer 16 %)" a.wages base26 (fun b => divR .down (1600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "社会保险法 art. 12; 国办发〔2019〕13号; 2026: 京人社发〔2026〕7号 一 (21.8.2026): monthly base cap 35,811 to June 2026, 36,348 from July 2026; rates as in 2025"))
      ++ ((g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, k) =>
        charge .sscEmployer "失业保险 (employer 0.5 %, Beijing)" a.wages base26 (fun b => divR .down (50 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "社会保险法 art. 44; 北京市 rule; 2026: 京人社发〔2026〕7号 一 (21.8.2026): monthly base cap 35,811 to June 2026, 36,348 from July 2026; rates as in 2025")) }

def families : List Family := [fam26]

-- below the cap: as in 2025 (100 000: 16 000 + 500)
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [16000, 500]
-- above the cap: base 432 954 (2025 model: 423 396): 16 % = 69 272, 0.5 % = 2 164
#guard base26 1000000 == 432954
#guard (fam26.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [69272, 2164]
#guard (CnGlobal.Social.fam0.run [] { id := "t", household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [67743, 2116]
-- each half capped on its own: 430 000 (215 000 a half) exceeds only the first half's cap
#guard base26 430000 == 214866 + 215000

end CnGlobal.Y2026.Social

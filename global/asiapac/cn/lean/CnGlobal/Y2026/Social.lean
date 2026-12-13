import CnGlobal.Social
import CnGlobal.ChargeIds

/-!
# China 2026 (Beijing): employer social insurance (2200)

The official Beijing notices say: 京人社发〔2025〕11号 一 “自2025年7月起…月缴费基数上限确定为35811元，月缴费基数下限为7162元”; 京人社发〔2026〕7号 一 “自2026年7月起…月缴费基数上限确定为36348元，月缴费基数下限为7270元”. Thus Jan-Jun use the 2025 limits and Jul-Dec use the 2026 limits. The employer pension and unemployment rates are retained and sourced to the official Beijing HRSS table: 养老缴费比例；2019.05-2019.06（单位缴纳）16%；失业缴费比例；2021.05-2021.06（单位缴纳）0.5%。 Its merged rate cells extend through the 2026.07-2027.06 row. https://rsj.beijing.gov.cn/bm/ywml/202611/t20261106_4935571.html (published 2026-11-06; SHA-256 a68520f93208a11f6c7a432d1b8b66153a0761336f32890a2cecb389cb279c01). Employer pension first uses a positive declared prior-year monthly assessment (Beijing decree183 arts.12–13). Otherwise annual regular wages plus annual employment bonuses (NBS Order1 arts.3,4(3),7) proxy steady assessed remuneration and are assumed evenly paid and split into two six-month periods; the cited floor/cap is applied in each period. Medical, work injury, and housing-fund amounts remain outside this family as recorded in `CnGlobal.Social.unsupported`.

Source URLs, dates, hashes, and original-language phrases are in `othertax/wo7/FIXES.md`; the 2026 HRSS notice was published 2026-08-20 and applies from 2026-07-01.
-/

namespace CnGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- Six-month periods: Jan-Jun cap/floor 35,811/7,162; Jul-Dec 36,348/7,270. -/
def base26 (w : Int) : Int :=
  if w ≤ 0 then 0 else
    let first := pos w / 2
    let second := pos w - first
    max (6 * 7162) (min first (6 * 35811)) + max (6 * 7270) (min second (6 * 36348))

def fam26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company || !CnGlobal.Social.inBeijing g then [] else
      ((g.household.adults.zipIdx.filter fun (a, k) => CnGlobal.Social.pensionRemuneration g.household a.wages k > 0).map fun (a, k) =>
        charge .sscEmployer "基本养老保险 (employer 16 %)" (CnGlobal.Social.pensionRemuneration g.household a.wages k) base26 (fun b => divR .down (1600 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Beijing decree183 arts.12–13 (prior-year assessment); Social Insurance Law art.12; Beijing HRSS historical rates table 2026-11-06; 2026 base-limit notice item1"))
      ++ ((g.household.adults.zipIdx.filter fun (a, k) => CnGlobal.Social.employmentRemuneration g.household a.wages k > 0).map fun (a, k) =>
        charge .sscEmployer "失业保险 (employer 0.5 %, Beijing)" (chargeId := some CnGlobal.ChargeIds.employer05Beijing) (CnGlobal.Social.employmentRemuneration g.household a.wages k) base26 (fun b => divR .down (50 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Social Insurance Law art. 44; Beijing HRSS historical rates table 2026-11-06; 2026 base-limit notice item 1")) }

def families : List Family := [fam26]

-- below the cap: as in 2025 (100 000: 16 000 + 500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] { id := "t", raw := Lean.Json.mkObj [("region", Lean.Json.str "CN-BJ")], household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due) == [16000, 500]
-- above the cap: base 432 954 (2025 model: 423 396): 16 % = 69 272, 0.5 % = 2 164
#guard base26 60000 == 86592
#guard base26 1000000 == 432954
#guard (fam26.run [] { id := "t", raw := Lean.Json.mkObj [("region", Lean.Json.str "CN-BJ")], household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [69272, 2164]
#guard (CnGlobal.Social.fam0.run [] { id := "t", raw := Lean.Json.mkObj [("region", Lean.Json.str "CN-BJ")], household := { id := "t", adults := [{ wages := 1000000 }] } } []).map (·.due) == [68250, 2132]
-- each half capped on its own: 430 000 (215 000 a half) exceeds only the first half's cap
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard base26 430000 == 214866 + 215000

end CnGlobal.Y2026.Social

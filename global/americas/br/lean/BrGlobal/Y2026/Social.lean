import BrGlobal.Social

/-!
# BR 2026: contribuinte individual (2300) (builder 5, errata reviewer H4 br 20)

INSS official table, Portaria Interministerial MPS/MF 13/2026: from 1.1.2026 teto R$ 8.475,55 (2025: 8.157,41), salário
mínimo R$ 1.621,00 (2025: 1.518,00); Lei 8.212/1991 art. 21: 20 % unchanged (A).
-/

namespace BrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global BrGlobal.Social

def teto26 : Int := 847555
def salMin26 : Int := 162100
-- Lei 8.212/1991 art. 28 III, §§ 3º e 5º & Decreto 3.048/1999 art. 216 § 27-A (Decreto 10.410/2020):
-- both floor (salMin26, Portaria Interministerial MPS/MF 13/2026) and ceiling (teto26) apply to the monthly sum.
def ciBase26 (se w : Int) : Int :=
  let wMonth := divR .down (pos w * 100) 12
  min (pos (teto26 - wMonth)) (max (divR .down (pos se * 100) 12) (pos (salMin26 - wMonth)))
def ciAnnual26 (se w : Int) : Int := if se ≤ 0 then 0 else divR .down (12 * 2000 * ciBase26 se w) (BP * 100)

def ciF26 : Family :=
  { ciF with
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, i) =>
        charge .sscSelf "Contribuição do contribuinte individual (20 %)" a.selfEmployment id (fun se => ciAnnual26 se a.wages)
          (event := s!"adult {i + 1}") (level := .social)
          (statute := "Lei 8.212/1991 art. 21 (20 %), art. 28 III, § 3 (salário mínimo R$ 1.621,00), § 5 (teto R$ 8.475,55 less the wage month); 2026: Portaria Interministerial MPS/MF 13/2026 (errata reviewer H4 br 20, A)") }

-- teto: 12 × 20 % × 8.475,55 = 20.341,32 -> 20.341 (2025: 19.577); floor: 12 × 20 % × 1.621 = 3.890,40 -> 3.890 (2025: 3.643)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ciAnnual26 200000 0 == 20341
#guard ciAnnual 200000 0 == 19577
#guard ciAnnual26 10000 0 == 3890
#guard ciAnnual 10000 0 == 3643
#guard ciAnnual26 60000 0 == 12000
#guard ciAnnual26 60000 120000 == 0
#guard ciAnnual26 6000 30000 == 1200
#guard ciAnnual26 6000 6000 == 2690

end BrGlobal.Y2026.Social

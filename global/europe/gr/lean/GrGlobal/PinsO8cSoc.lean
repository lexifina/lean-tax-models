import GrGlobal.Social
import GrGlobal.Y2026.Social
/-! Exact-value pins (agent O8C, ltm-o8c) for literal sites of `GrGlobal/Social.lean` lines 53-54 and
`GrGlobal/Y2026/Social.lean` line 30 (`the build tools`). Expected values by hand.
Texts: ν.4583/2018 art. 86 par. 1 (law-text mirror greece-law laws/2018/4583/text-layer.txt, blob b7a472d9, commit
6b4df9aa) «μισθωτών του ιδιωτικού τομέα ηλικίας έως είκοσι πέντε (25) ετών ... για κύρια σύνταξη σε ποσοστό 6,66%»;
employer rate 21,79 % as in the model (Social.lean c0, anchored elsewhere). Year in force: 2026 (and 2025 key).
In-kind remuneration is given in cents (`gr_insurableBenefitInKindCents1`), wages in euros. -/
namespace GrGlobal.PinsO8cSoc
open Lean TaxKernel TaxKernel.Global

def hh (age : Nat) (wages ik : Int) : CanonGlobal :=
  let g : CanonGlobal := default
  let a : Adult := { age := age, wages := wages }
  let h : HouseholdLine := { g.household with adults := [a], raw := Json.mkObj [("gr_insurableBenefitInKindCents1", toJson ik)] }
  { g with household := h }

-- provenance: statute (ν.4583/2018 art.86(1) «έως είκοσι πέντε (25) ετών», «6,66%»: age 24, wages 23456 €, in kind 6789 cents; base (2345600 + 6789)/100 = 23523 €; due 2352389 × (21,79 − 6,66 = 15,13 %) / 10^6 = 3559.16 → 3559)
#guard (GrGlobal.Social.householdCharges (hh 24 23456 6789)).map (fun c => (c.base, c.due)) == [(23523, 3559)]
-- provenance: statute (ν.4583/2018 art.86(1) «έως είκοσι πέντε (25) ετών»: age 25 is outside the subsidy; full 21,79 %: 2352389 × 2179 / 10^6 = 5125.85 → 5125; base 23523)
#guard (GrGlobal.Social.householdCharges (hh 25 23456 6789)).map (fun c => (c.base, c.due)) == [(23523, 5125)]
-- provenance: statute (2026 key; employer 21,79 %, ceiling not reached: wages 12345 €, in kind 6789 cents; base (1234500 + 6789)/100 = 12412 €; due 1241289 × 2179 / 10^6 = 2704.77 → 2704)
#guard (GrGlobal.Y2026.Social.householdCharges26 (hh 40 12345 6789)).map (fun c => (c.base, c.due)) == [(12412, 2704)]

end GrGlobal.PinsO8cSoc

import UyGlobal.Capital
import UyGlobal.Y2026.PitLine

/-! # Uruguay 2026: capital income stacked on the 2026 PIT (builder B3, reviewer R3 uy 0)

The 2025 family stacks on the 1.x income tax, so it is rebuilt on the 2026 PIT line (PATTERN: a stacked family is never
reused), with the 2025 family's name. T.O. DGI Titulo 7 art. 37 lit. B as amended by Ley 20.446 (in force 1.1.2026):
local interest table, dividends 7 % and restantes rentas 12 % unchanged; art. 6 num. 2 widened to all capital income
from non-resident entities and gains on those assets, and a 7 % line for new residents under art. 24 lit. b) (reviewer R3
uy 0; source and residence are not inputs: noted, not applied). -/

namespace UyGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon UyGlobal UyGlobal.Capital Lean

/-- The 2026 PIT line's income tax of a household: for stacking (`stackedTax`). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (UyGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (1.x copy at BPC 6.864, UyGlobal/Y2026/Pit) on household interest, dividends, rentalIncome, capitalGains (stackedTax); T.O. Titulo 7 art. 37 lit. B rates unchanged by Ley 20.446 (reviewer R3 uy 0)" with name := capF.name }

def hj (w : Nat) : HouseholdLine := match parseCanon (UyGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 1000000 }, { kind := .dividend, amount := 2000000 }, { kind := .rent, amount := 4000000 }] }

-- 1 000 000 interest (12 %) + 2 000 000 dividends (7 %) + 4 000 000 rent (12 %) = 740 000 on the 2026 PIT and on the
-- 2025 one, with and without 1 200 000 of wages (Categoria I rates are proportional, apart from the labour scale)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [740000]
#guard (capF.run [] (gi 0) []).map (·.due) == [740000]
#guard (capF26.run [] (gi 1200000) []).map (·.due) == [740000]
#guard (capF.run [] (gi 1200000) []).map (·.due) == [740000]
#guard capF26.name == capF.name

end UyGlobal.Y2026.Capital

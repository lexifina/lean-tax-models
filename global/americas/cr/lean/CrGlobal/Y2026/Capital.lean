import CrGlobal.Capital
import CrGlobal.Y2026.PitLine

/-! # Costa Rica 2026: capital income stacked on the 2026 PIT (builder B2, reviewer R2 cr 0)

Ley 7092 SINALEVI v83 (latest): the Título II capital-income articles carry no reform after Ley 10600 (2024); tarifa
15 % (reviewer R2 cr 0, A). The 2025 family stacks on the 1.x income tax, so it is rebuilt on the 2026 PIT line (PATTERN:
a stacked family is never reused), with the 2025 family's name. -/

namespace CrGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon CrGlobal CrGlobal.Capital Lean

/-- The 2026 PIT line's income tax of a household: for stacking (`stackedTax`). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (CrGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (Ley 7092 art. 33 scale of Decreto 45333-H) on household interest, dividends, rentalIncome, capitalGains (stackedTax); Ley 7092 Título II rates unchanged (SINALEVI v83, reviewer R2 cr 0, A)" with name := capF.name }

def hj (w : Nat) : HouseholdLine := match parseCanon (CrGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 1000000 }, { kind := .dividend, amount := 2000000 }, { kind := .rent, amount := 4000000 }] }

-- 1 000 000 interest + 2 000 000 dividends + 4 000 000 rent: 960 000 on the 2026 PIT, the same on the 2025 one
-- (15 %; rent on 85 %), with and without 30 000 000 of wages (the capital-income rate does not follow the wage scale)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [960000]
#guard (capF.run [] (gi 0) []).map (·.due) == [960000]
#guard (capF26.run [] (gi 30000000) []).map (·.due) == [960000]
#guard (capF.run [] (gi 30000000) []).map (·.due) == [960000]
#guard capF26.name == capF.name

end CrGlobal.Y2026.Capital

import PeGlobal.Capital
import PeGlobal.Y2026.PitLine

/-!
# PE 2026: capital income stacked on the 2026 PIT (builder 5, errata reviewer L2 pe 0)

PATTERN.md § 2: a family stacked on the PIT is rebuilt on the 2026 PIT (`pitLine26`: the 1.x copy `PeTax26` with the
UIT 2026 S/ 5,500, D.S. 301-2025-EF), never reused. The rates on interest, dividends and rent are the 1.x model's
schedular rates (not UIT-based), so the guard cases give the 2025 figures again; statutory rates not re-read in a 2026
text (research pe 0: B).
-/

namespace PeGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon PeGlobal PeGlobal.Capital Lean

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (PeGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (PeTax26: UIT 2026 S/ 5,500, D.S. 301-2025-EF; LIR rates as read for 2025, B) on household interest, dividends, rentalIncome, capitalGains (stackedTax)" with name := capF.name }

/-- Guard household parsed from JSON (the 2026 PIT reads the line's JSON): one adult aged 40, wages `w`. -/
def hj (w : Nat) : HouseholdLine := match parseCanon (PeGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 300000 }, { kind := .rent, amount := 100000 }] }

-- 300 000 interest + 100 000 rent: 5 000 in both years, without wages and over 100 000 of wages
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [5000]
#guard (capF.run [] (gi 0) []).map (·.due) == [5000]
#guard (capF26.run [] (gi 100000) []).map (·.due) == [5000]
#guard (capF.run [] (gi 100000) []).map (·.due) == [5000]
#guard (capF26.run [] { id := "g", household := hj 0 } []).length == 0
#guard capF26.name == capF.name

end PeGlobal.Y2026.Capital

import BoGlobal.Capital
import BoGlobal.Y2026.PitLine

/-! # Bolivia 2026: capital income stacked on the 2026 PIT (builder B5, reviewer R4 bo 0)

The 2025 family stacks on the 2025 global PIT, so it is rebuilt on the 2026 PIT line (PATTERN: a stacked family is never
reused), with the 2025 family's name. Reviewer R4 bo 0 (A): SIN Ley 843 Texto Ordenado al 31.10.2026: art. 19 (objeto: rent
a), interest c) without dividends and term deposits, independent professions g)) and art. 30 (13 %) unchanged. -/

namespace BoGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon BoGlobal BoGlobal.Capital Lean

/-- The 2026 PIT line's income tax of a household: for stacking (`stackedTax`). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (BoGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { brokerCapFamily pitOf26 "2026 PIT (1.x copy at SMN Bs 3 300, credit 1 SMN, BoGlobal/Y2026/Pit) on household interest, dividends, rentalIncome, capitalGains (stackedTax); Ley 843 arts. 19, 30 unchanged in the SIN Texto Ordenado al 31.10.2026 (reviewer R4 bo 0, A)" with
    name := capF.name }

def hj (w : Nat) : HouseholdLine := match parseCanon (BoGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 50000 }, { kind := .rent, amount := 100000 }] }

-- Ley843 arts19(c),30: ordinary interest is included; "13% (trece por ciento)".
-- D.S.21531 art9(c)(2): "dos (2) Salarios Mínimos Nacionales, por cada mes".
-- Specified RC-IVA income150000, before19500; independent VAT/contribution/invoice inputs zero.
-- Declarer credit10296 in2026 and8580 in2025; wage credits remain separate.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [9204]
#guard (capF.run [] (gi 0) []).map (·.due) == [10920]
#guard (capF26.run [] (gi 240000) []).map (·.due) == [9204]
#guard (capF.run [] (gi 240000) []).map (·.due) == [10920]
#guard capF26.name == capF.name

end BoGlobal.Y2026.Capital

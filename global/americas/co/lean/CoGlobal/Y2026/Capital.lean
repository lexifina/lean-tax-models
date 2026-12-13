import CoGlobal.Capital
import CoGlobal.Y2026.PitLine

/-!
# CO 2026: capital income stacked on the 2026 PIT and ganancias ocasionales (1100), builder 5, errata reviewer L2 co 0, 1

* UVT 2026 = $52.374 (ET art. 868; Res. DIAN 000238 de 2025: "el valor de la Unidad de Valor Tributario -UVT que regirá
  durante el año 2026"; 2025: $49.799). Only the UVT changed (research co 0, 1, A).
* The stacked family is rebuilt on the 2026 PIT (`pitLine26`, PATTERN.md § 2), never reused.
* ET art. 311-1: the first 5.000 UVT of the gain on the sale of the home are exempt: $261.870.000 in 2026
  ($248.995.000 in 2025); art. 300 (two years), art. 314 (15 %) unchanged.
-/

namespace CoGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon CoGlobal CoGlobal.Capital Lean

/-- UVT 2026 (Res. DIAN 000238 de 2025). -/
def uvt26 : Int := 52374

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := (CoGlobal.EmployeeContributions.out args { c with year := 2026 }).incomeTax

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (CoTax26: UVT 2026 $52.374, Res. DIAN 000238 de 2025) on household interest, dividends, rentalIncome, capitalGains (stackedTax)" with name := capF.name }

def goGain26 (d : Disposal) : Int := if d.mainHome && d.kind == .home then pos (d.gain - 5000 * uvt26) else pos d.gain

def goF26 : Family :=
  { name := goF.name, id := goF.id, covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => isGo d).map fun (d, i) =>
        charge .pit "Impuesto de ganancias ocasionales" d.gain (fun _ => goGain26 d) (fun b => divR .down (1500 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true)
          (statute := "ET art. 300 (held 2 years or more), art. 311-1 (5,000 UVT home), art. 314 (15 %, Ley 2277 de 2022); 2026: UVT $52.374 (Res. DIAN 000238 de 2025; articles unchanged in the DIAN compilation 2026-11, errata reviewer L2 co 1, A)") }

/-- Guard household parsed from JSON (the 2026 PIT reads the line's JSON). -/
def hj (w : Nat) : HouseholdLine := match parseCanon (CoGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 100000000 }, { kind := .rent, amount := 60000000 }] }
def home (gain : Int) : Disposal := { kind := .home, mainHome := true, proceeds := 300000000 + gain, cost := 300000000, heldMonths := 60 }

-- 100 000 000 interest + 60 000 000 rent stacked on the 2026 PIT: 25 945 360 (2025: 26 872 360); over 100 000 000 of wages 43 610 345 (2025: 44 531 938)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF26.run [] (gi 0) []).map (·.due) == [25945360]
#guard (capF.run [] (gi 0) []).map (·.due) == [26872360]
#guard (capF26.run [] (gi 100000000) []).map (·.due) == [43610345]
#guard (capF.run [] (gi 100000000) []).map (·.due) == [44531938]
-- home gain 300 000 000: 15 % of (300 000 000 - 5 000 UVT): 5 719 500 in 2026 (2025: 7 650 750)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (goF26.run [] { id := "g", household := hj 0, disposals := [home 300000000] } []).map (·.due) == [5719500]
#guard (goF.run [] { id := "g", household := hj 0, disposals := [home 300000000] } []).map (·.due) == [7650750]
#guard capF26.name == capF.name && goF26.name == goF.name

end CoGlobal.Y2026.Capital

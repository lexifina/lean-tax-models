import EcGlobal.Capital
import EcGlobal.Y2026.PitLine

/-! # Ecuador 2026: capital income stacked on the 2026 PIT (builder B3, reviewer R3 ec 0)

The 2025 family stacks on the 1.x income tax, so it is rebuilt on the 2026 PIT line (PATTERN: a stacked family is never
reused), with the 2025 family's name. Reviewer R3 ec 0 (A): the stacked tax runs on the LRTI art. 36 a) table indexed for
2026 (SRI table, the 2026 PIT); the 26 laws of 2026 amend the LRTI only by R.O. 3S 256 (IR rebate for social-housing
donations) and R.O. 9S 392 (art. 55 num. 11 wording). Listed-share gains (art. 9 num. 24: exempt to 50 fracciones
basicas, 610 400 USD in 2026) stay listed, not charged, as in 2025. -/

namespace EcGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon EcGlobal EcGlobal.Capital Lean

/-- The 2026 PIT line's income tax of a household: for stacking (`stackedTax`). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (EcGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { stackFamily pitOf26 "2026 PIT (LRTI art. 36 a) Tabla 2026, 1.x copy EcGlobal/Y2026/Pit) on household interest, dividends, rentalIncome, capitalGains (stackedTax); LRTI 2026 amendments screened (reviewer R3 ec 0, A)" with name := capF.name }

/-- The 2025 notes with the listed-share note restated for 2026. -/
def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  (EcGlobal.Capital.unsupported args g).map fun s =>
    if s.startsWith "listed shares:" then "listed shares: exempt to 50 fracciones basicas a year (art. 9 num. 24; 2026: 610 400 USD = 50 x 12 208), excess 5 %: not charged (grade C)" else s

def hj (w : Nat) : HouseholdLine := match parseCanon (EcGlobal.Y2026.hh w) with | .ok c => c | .error _ => default
def gi (w : Nat) : CanonGlobal :=
  { id := "g", household := hj w, incomes := [{ kind := .interest, amount := 10000 }, { kind := .dividend, amount := 20000 }, { kind := .rent, amount := 30000 }] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capF26.name == capF.name
-- 10 000 interest + 20 000 dividends + 30 000 rent stacked on the household's wages: the 2026 table (fracciones from
-- 12 208) charges less than the 2025 one (from 12 081): 3 651 vs 3 696 without wages, 7 427 vs 7 482 on 20 000,
-- 12 198 vs 12 275 on 60 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [0, 20000, 60000].map (fun w => (capF26.run [] (gi w) []).map (·.due)) == [[3651], [7427], [12198]]
#guard [0, 20000, 60000].map (fun w => (capF.run [] (gi w) []).map (·.due)) == [[3696], [7482], [12275]]
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

/-- LRTI art. 39.2 as replaced by the Ley Orgánica de Transparencia Social (Registro Oficial Tercer Suplemento 112,
28 August 2025, disposición reformatoria cuarta b): «Los dividendos o utilidades que distribuyan las sociedades
residentes ... estarán sujetos, en el ejercicio fiscal en que se produzca dicha distribución, al impuesto a la renta
único del 12% sobre el importe del monto distribuido»; num. 7: «Cuando el perceptor sea una persona natural residente
en el Ecuador, este tendrá derecho a una franja exenta de tres salarios unificados del trabajador en general, respecto
de cada sociedad que distribuya el dividendo». The household's `dividends` and its dividend income items not marked
foreign are read as distributions of one resident company; 3 x USD 482 (salario básico unificado 2026) = 1,446 exempt.
Dividends from abroad (num. 8: global income, with credit) are not charged here. -/
def dividendExempt26 : Int := 3 * 482

/-- LRTI art. 39.2 inc. 1: «impuesto a la renta único del 12% sobre el importe del monto distribuido» (percent). -/
def dividendRatePct26 : Int := 12

def dividendFamily26 : Family :=
  { name := "1100 Impuesto a la renta único sobre dividendos (LRTI art. 39.2)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let d := pos g.household.dividends +
        ((g.incomes.filter fun i => i.kind == .dividend && !i.foreign).foldl (fun acc i => acc + pos i.amount) 0)
      if d ≤ dividendExempt26 then [] else
      [charge .pit "Impuesto a la renta único sobre dividendos (12 %)" d (fun b => pos (b - dividendExempt26))
        (fun t => t * dividendRatePct26 / 100) (event := "dividends")
        (statute := "LRTI art. 39.2 (R.O. 3S 112, 28.8.2025): 12 % on the amount distributed; num. 7: three salarios básicos unificados exempt per distributing company (3 x 482 in 2026)")] }

/- 37 519 USD of resident-company dividends, no other income: taxed part 37 519 - 3 x 482 = 36 073;
12 % = 4 328.76, truncated to 4 328. At 1 446 exactly nothing is due (exempt band). -/
-- provenance: statute (LRTI art. 39.2 inc. 1 and num. 7, law/ltso2025_disp_ref04.md; SBU 482, law/mdt2025_195_art_unico.md)
#guard (dividendFamily26.run [] { id := "g", household := { id := "g", dividends := 37519 } } []).map (·.due) == [4328]
-- provenance: statute (LRTI art. 39.2 num. 7: three SBU exempt)
#guard (dividendFamily26.run [] { id := "g", household := { id := "g", dividends := 1446 } } []).length == 0

end EcGlobal.Y2026.Capital

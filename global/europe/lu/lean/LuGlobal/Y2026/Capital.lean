import LuGlobal.Capital
import LuGlobal.Y2026.PitLine

/-! # Luxembourg 2026: 1100 gains stacked on the 2026 income tax (builder B3; research lu 0, 1, reviewer L2, A)

The 2025 family stacks the gains on the 1.x line (`LuGlobal.base`); PATTERN 2: a stacked family is rebuilt on the 2026
PIT (`pitLine26`), never reused. Reviewer L2 read every L.I.R.-amending law of 1.7.2025-22.11.2026 (Legilux SPARQL + JO):
the loi du 3.2.2026 rewrites only art. 99bis al. 1a (carried interest, not an input) and art. 132 (3); the budget law
2026 art. 3 replaces the art. 102 (6) coefficients (the model takes the disposal's index); the quarter rate of the loi du
22.5.2024 art. 14 ended on 30.9.2025 (L. 27.06.2025 art. 7, no later law). So a 2026 sale falls under the rules the 2025
model applies from 1.10.2025: speculative real estate within five years and movables within six months at the tariff
(art. 99bis), art. 99ter and art. 100 at half the global rate (art. 131 (1) c). Those rules are used without their date
window (all of 2026 is under them), so an undated disposal is priced as of 2026. -/

namespace LuGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global Lean LuGlobal.Capital

def base26 : GlobalModel := GlobalModel.ofLine "LU" "Luxembourg" "EUR" 2026 LuGlobal.Y2026.pitLine26

def ev : String :=
  "; 2026: L.I.R. arts. 99bis (1) 1., 99ter, 100, 130, 131 (1) c untouched by the laws of 1.7.2025-22.11.2026 (reviewer L2 lu 0, 1, A: loi du 3.2.2026 only art. 99bis al. 1a and 132 (3)); quarter rate (loi 22.5.2024 art. 14) ended 30.9.2025; art. 102 (6) coefficient = the disposal's index; on the 2026 income tax"

def undated (r : StackRule) : StackRule := { r with dateFrom := none, dateTo := none, statute := r.statute ++ ev }

def stack26 (married : Bool) : List StackRule :=
  [undated p10luMov, undated p17luRe5, undated (p17luReH married), undated (p14luSub married)]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 gains stacked on the 1.x income tax (pass 10; art. 99ter / 100, pass 14; dated by the sale, one global rate, pass 17, kernel 2.7.0)", covers := [.pit],
     run := fun args g prev =>
       if crossCategoryLoss (stack26 g.household.married) 2 g then [] else
       let (input, rules) := annualSpeculationPrepare (stack26 g.household.married) 2 g
       stackCharges base26.pit base26.route rules args input }]

def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  let (input, rules) := annualSpeculationPrepare (stack26 g.household.married) 2 g
  (if !(stackUnknown base26.pit base26.route rules args input).isEmpty then ["1100 gains: a stacked rule could not be priced on the 2026 line (grade C)"] else [])
  ++ crossCategoryLossNotes (stack26 g.household.married) 2 g
  ++ ((LuGlobal.Capital.unsupported args g).filter fun s => !(s.startsWith "1100 gains: a stacked rule") && !(s.startsWith "1100 gains: cross-category losses") && (s.splitOn "2025").length == 1)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard families.map (·.name) == LuGlobal.Capital.families.map (·.name)

def gl (w : Nat) (ds : List Json) : CanonGlobal :=
  match parseGlobal (Json.mkObj [("id", "c"), ("schema", "global/2.0"),
      ("household", Json.mkObj [("id", "c"), ("adults", Json.arr #[Json.mkObj [("age", (45 : Nat)), ("wages", w)]])]),
      ("disposals", Json.arr ds.toArray)]) with
  | .ok g => g
  | .error _ => default
def re (held : Nat) (date : String) : Json :=
  Json.mkObj ([("kind", Json.str "realEstate"), ("proceeds", toJson (500000 : Nat)), ("cost", toJson (300000 : Nat)), ("heldMonths", toJson held)] ++ (if date == "" then [] else [("date", Json.str date)]))
def due26 (g : CanonGlobal) : List Int := (stackCharges base26.pit base26.route (stack26 g.household.married) [] g).map (·.due)
def due25 (g : CanonGlobal) : List Int := (stackCharges LuGlobal.base.pit LuGlobal.base.route (p10luStackFor g.household.married) [] g).map (·.due)

-- wages 60 000, real estate gain 200 000 (500 000 - 300 000). Held 72 months: art. 99ter at half the global rate after
-- the 50 000 abattement: 26 881 on the 2026 line (sale 1.3.2026), 26 895 on the 2025 line (sale 1.11.2025: the
-- 1.x pension rate 8 %); held 36 months: speculative at the tariff, 86 709 vs 86 725
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (due26 (gl 60000 [re 72 "2026-03-01"]), due25 (gl 60000 [re 72 "2025-11-01"])) == ([0, 26881], [0, 26895])
#guard (due26 (gl 60000 [re 36 "2026-03-01"]), due25 (gl 60000 [re 36 "2025-11-01"])) == ([86709, 0], [86725, 0])
-- undated: priced as of 2026 (no window in 2026); not priced in 2025 (the sale date decides; grade C there)
#guard (due26 (gl 60000 [re 72 ""]), due25 (gl 60000 [re 72 ""])) == ([0, 26881], [])
#guard (unsupported26 [] (gl 60000 [re 72 ""])).length == 1
-- held 60 months: speculative (five years) in 2026; 61: art. 99ter
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (due26 (gl 60000 [re 60 "2026-03-01"])).getD 0 0 > 0 && (due26 (gl 60000 [re 61 "2026-03-01"])).getD 0 0 == 0

end LuGlobal.Y2026.Capital

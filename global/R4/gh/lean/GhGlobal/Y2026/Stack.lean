import GhGlobal.Model
import GhGlobal.Y2026.Pit

/-!
# Ghana 2026: gains from the realisation of investment assets (1100) stacked on the 2026 PIT, builder B14

The 2025 family is `withStack [ghGains]` on the 1.x model (PATTERN 2: a withStack family captured the 2025 PIT, so it is
rebuilt, never `.same`). Research gh 7 (reviewer R13, B): PwC Ghana individual other taxes (reviewed 27.10.2026): an
individual may elect that the gain be taxed at 25 %; the 2025-26 Acts PwC lists (Income Tax (Amendment) Act 2025,
Act 1134: lottery and unprocessed-gold WHT abolished) do not touch the gains rate. The same rule is stacked on the 2026
PIT (`Pit.k26`), so the scale side of "the lower of the two" follows the 2026 bands.
-/

namespace GhGlobal.Y2026.Stack
open Lean TaxKernel TaxKernel.Global

def ev26 : String :=
  "; 2026: PwC Ghana individual other taxes (reviewed 27.10.2026): 25 % election on the gain from an investment asset unchanged; Act 1134 (2025) does not touch the gains rate; stacked on the 2026 PIT (Y2026.Pit.k26) (research gh 7, reviewer R13, B; builder B14)"

def ghGains26 : StackRule := { ghGains with statute := ghGains.statute ++ ev26 }

def stackBase26 : GlobalModel := GlobalModel.ofCountry GhGlobal.Y2026.Pit.k26
def stackProbe26 : GlobalModel := stackBase26.withStack [ghGains26]

def famName : String := "1100 income stacked on the 1.x income tax"

def families : List Family := stackProbe26.families.filter (·.name == famName)

def stackDue26 (g : CanonGlobal) : List Int :=
  ((stackProbe26.computeGlobal [] g).charges.filter (·.tax == ghGains.name)).map (·.due)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard families.length == 1
-- 50 000 listed-share gain on 300 000 self-employment: the 25 % election (12 500) is the lower in both years
#guard stackDue26 gs1 == [12500] && stackDue gs1 == [12500]
-- 20 000 land gain, no other income: the 2026 scale gives 2 144 (2025: 2 189), below 25 % x 20 000 = 5 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stackDue26 gs2 == [2144] && stackDue gs2 == [2189]
-- the primary private residence: a computed 0 in both years
#guard stackDue26 gs3 == [0] && stackDue gs3 == [0]

end GhGlobal.Y2026.Stack

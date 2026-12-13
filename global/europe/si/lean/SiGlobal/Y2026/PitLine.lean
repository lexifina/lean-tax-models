import SiGlobal.Model
import SiGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/si/lean/SiGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Slovenia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/b2/si_patch26.py from the FURS "Obvestilo o lestvici za odmero dohodnine in olajšave za leto 2026")

`origLine` is the 1.x line (`SiTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace SiGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SiTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SiTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): one employee aged 40 by annual wages, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- 2026: brackets and the general allowance indexed (FURS Lestvica 2026), employee 23,10 % all year (2025: 22,60 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [10000, 30000, 60000, 100000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 3461, 10266, 21239]
#guard [10000, 30000, 60000, 100000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 3634, 10626, 21894]
-- FURS 2026 fixed amounts at the bracket edges: "1.555,43", "6.461,89", "15.897,40", "25.710,33" (the kernel rounds
-- the total once, half up: 25 710,32 at the top edge, FURS adds rounded band amounts: 1 cent)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [972143, 2859244, 5718488, 8234623].map (SiTax26.yp2026.sched.tax Rule.unitHalfUp) == [155543, 646189, 1589740, 2571032]
-- 100 000: social 23 100 + OZP (2 x 37,17 + 10 x 39,36 = 467,94) = 23 567,94
#guard ((pitLine26 [] (hh 100000)).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«socialCents».name == toJson (2356794 : Int)
#guard (SiTax26.yp 2025).edges == SiTax.yp2025.edges
-- 2025 lines through the copy are the 1.x lines
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 60000) == origLine [] (hh 60000)

end SiGlobal.Y2026

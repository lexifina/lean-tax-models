import LvGlobal.Model
import LvGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/lv/lean/LvGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Latvia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/b2/lv_patch26.py from IIN pārejas noteikumi 197. punkts (likumi.lv current text))

`origLine` is the 1.x line (`LvTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace LvGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LvTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LvTax26.country.computeWith args c).toJson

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

/-! Guards: employee aged 40; the 2026 minimum 12 x 550 lowers the base by 480 at 25,5 % = 122,40. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [12000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1056, 5164, 12011, 37043]
#guard [12000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [1178, 5286, 12133, 37166]
#guard LvTax26.ntmFor 2026 0 == 660000 && LvTax26.ntmFor 2025 0 == LvTax.ntmYear
-- 2025 lines through the copy are the 1.x lines
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 30000) == origLine [] (hh 30000)

end LvGlobal.Y2026

import CyGlobal.Model
import CyGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Cyprus 2026: the 1.x line on the copy `CYTax26` (`pit_copy.py`), patched for tax year 2026 by
`build/b3/cy_patch26.py` (Law 244(I)/2025 Second Schedule para 1 (γ) scale; SDC on dividends 5 %, Law 245(I)/2025).
Builder 3. -/

namespace CyGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .ok c => CYTax26R.outJson (CYTax26.country.computeWith args c)
  | .error e => Json.mkObj [("id", Json.str ((j.getObjValAs? String "id").toOption.getD "")), ("error", Json.str e)]

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Nat))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end CyGlobal.Y2026

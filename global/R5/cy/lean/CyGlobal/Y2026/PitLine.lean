import CyGlobal.Model
import CyGlobal.Y2026.Pit.Legacy

/-! # Cyprus 2026: the 1.x line on the copy `CYTax26` (`pit_copy.py`), patched for tax year 2026 by
(Law 244(I)/2025 Second Schedule para 1 (γ) scale; SDC on dividends 5 %, Law 245(I)/2025).
-/

namespace CyGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .ok c => CYTax26R.outJson (CYTax26.country.computeWith args c)
  | .error e => Json.mkObj [("id", Json.str ((j.getObjValAs? String "id").toOption.getD "")), ("error", Json.str e)]

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Nat))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end CyGlobal.Y2026

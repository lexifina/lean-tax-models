import EcGlobal.Pit
import EcGlobal.Y2026.Pit.Basic

/-! # Ecuador 2026: the PIT line. The 1.x amounts are year-less constants with no year in scope, so the copy
(namespace `EcTax26`) is a 2026-only module patched by
`copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

namespace EcGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (EcTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (EcTax26.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-! Guards (PATTERN.md § 7): Tabla 2026 (fracción básica 12 208) against the 2025 table. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard EcTax26.fraccionBasica == 12208 && EcTax.fraccionBasica == 12081
-- 30 000 less IESS 9,45 % = 27 165: 1 412 + 15 % x 465 = 1 481,75 -> 1 482 (2025: 1 398 + 15 % x 743 = 1 509)
#guard [13000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 1482, 6905, 34144]
#guard [13000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 1509, 6974, 34312]
#guard copyLine [] (hh 30000) == origLine [] (hh 30000)

end EcGlobal.Y2026

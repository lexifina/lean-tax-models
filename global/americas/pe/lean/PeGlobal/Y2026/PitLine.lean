import PeGlobal.Pit
import PeGlobal.Y2026.Pit.Basic

/-! # Peru 2026: the PIT line. The 1.x amounts are year-less constants with no year in scope, so the copy
(namespace `PeTax26`) is a 2026-only module patched by
`copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

namespace PeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (PeTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (PeTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): UIT 2026 S/ 5 500 in the art. 53 scale and the 7 UIT deduction. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard PeTax26.uit == 5500 && PeTax.uit == 5350
-- 60 000: (60 000 - 7 x 5 500) x 8 % = 1 720 (2025: (60 000 - 37 450) x 8 % = 1 804)
#guard [30000, 60000, 150000, 400000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 1720, 14005, 72975]
#guard [30000, 60000, 150000, 400000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 1804, 14319, 74258]
#guard copyLine [] (hh 60000) == origLine [] (hh 60000)

end PeGlobal.Y2026

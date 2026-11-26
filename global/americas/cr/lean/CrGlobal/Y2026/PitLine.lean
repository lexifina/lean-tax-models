import CrGlobal.Model
import CrGlobal.Y2026.Pit.Legacy

/-! # Costa Rica 2026: the PIT line (the 1.x model; 2026 patched
from Decreto 45333-H (La Gaceta 229))

`origLine` is the 1.x line (`CrTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace CrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CrTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CrTax26.country.computeWith args c).toJson

/-- The copy is a 2026-only module (year-less constants in the 1.x): 2026 lines to it, every other year to the 1.x. -/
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

/-! Guards: employee aged 40 by annual pay (13 monthly salaries, the 13th exempt). 24 000 000: monthly 1 846 154:
2026 (1 347 000 - 918 000) x 10 % + (1 846 154 - 1 347 000) x 15 % = 117 773 a month (2025: 117 123). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard [12000000, 24000000, 60000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [6096, 1413276, 7748724]
#guard [12000000, 24000000, 60000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [1296, 1405476, 7735524]
#guard CrTax26.profitScale.tax Rule.unitHalfUp 6244000 == 0 && CrTax.profitScale.tax Rule.unitHalfUp 6244000 > 0
#guard copyLine [] (hh 24000000) == origLine [] (hh 24000000)

end CrGlobal.Y2026

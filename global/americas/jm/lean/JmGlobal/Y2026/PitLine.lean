import JmGlobal.Model
import JmGlobal.Y2026.Pit.Legacy

/-! # Jamaica 2026: the PIT line (the 1.x model; 2026 patched
from the JIS notice of the 1.4.2026 threshold)

`origLine` is the 1.x line (`JmTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace JmGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (JmTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (JmTax26.country.computeWith args c).toJson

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

/-! Guards: employee aged 40; the YA 2026 threshold 1 876 614 (2025: 1 774 554) is worth 102 060 x 25 % = 25 515. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard [2000000, 5000000, 12000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [59496, 852471, 3052471]
#guard [2000000, 5000000, 12000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [85011, 877986, 3077986]
#guard copyLine [] (hh 5000000) == origLine [] (hh 5000000)

end JmGlobal.Y2026

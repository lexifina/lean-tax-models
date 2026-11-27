import UaGlobal.Model
import UaGlobal.Y2026.Pit.Legacy

/-! # Ukraine 2026: the PIT line (the 1.x model; 2026 patched
from the 2026 budget law (ПМ 3 328))

`origLine` is the 1.x line (`UaTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace UaGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (UaTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (UaTax26.country.computeWith args c).toJson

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

/-! Guards: employee by annual wages. 50 892 (4 241 a month): above the 2025 ПСП limit 4 240, under the 2026 limit
4 660: 18 % x (4 241 - 1 664) x 12 = 5 566 + military levy 5 % 2 545 = 8 111 (2025: 9 161 + 2 545). 120 000: no ПСП. -/
-- ПКУ 169.2.2: these benefit guards declare employer receipt of the application and documents.
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("uaPsp", Json.bool true), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard [48000, 50892, 120000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [7446, 8111, 27600]
#guard [48000, 50892, 120000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [7770, 11706, 27600]
#guard copyLine [] (hh 50892) == origLine [] (hh 50892)

end UaGlobal.Y2026

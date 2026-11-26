import BbGlobal.Model
import BbGlobal.Y2026.Pit.Legacy

/-! # Barbados 2026: the PIT line (the 1.x model; 2026 patched
from the BRA policy note on the income year 2026 rates)

`origLine` is the 1.x line (`BbTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace BbGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BbTax.country.computeWith args c).toJson

/-- The patched copy (2026 amounts, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (BbTax26.country.computeWith args c).toJson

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

/-! Guards: employee aged 40 (allowance 25 000). 75 000: 50 000 x 11,5 % = 5 750 (2025: 12,5 %, 6 250);
150 000: 5 750 + 75 000 x 27,5 % = 26 375 (2025: 27 625). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard [40000, 75000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1725, 5750, 26375]
#guard [40000, 75000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [1875, 6250, 27625]
#guard copyLine [] (hh 75000) == origLine [] (hh 75000)

end BbGlobal.Y2026

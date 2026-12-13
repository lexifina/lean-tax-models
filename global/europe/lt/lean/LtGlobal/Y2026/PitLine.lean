import LtGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys

/-! # Lithuania 2026: the PIT line. The 1.x model already holds tax year 2026 (`LtTax.y2026`: GPMĮ 6 str. three
rates 20 / 25 / 32 % at 36 and 60 VDU, VDU 2 312,14, MMA 1 153, NPD 747 - 0,49 x (... - MMA) from PwC/KPMG 2026,
secondary, B; research lt.json pit (TEDB PIT 2026: 83 237,40 / 138 729 EUR) agrees): `pitLine26` is the 1.x line with
the year forced to 2026 (no copy). Child benefits and the 2026 individual-activity regime are not modelled (the 1.x
says so in `unsupported`). -/

namespace LtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => LtGlobal.base.pit args c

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

def pitLine26 (args : List String) (j : Json) : Json := origLine args (at2026 j)

/-! Guards: employee aged 40. 100 000: 20 % x 83 237,40 + 25 % x 16 762,60 = 20 838,13 (2025: 20 % to 126 532,80);
150 000: + 25 % x 55 491,60 + 32 % x 11 271 = 34 127,10. 60 000: 12 000 in both years (NPD 0 at this income). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [20000, 60000, 100000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [2811, 12000, 20838, 34127]
#guard [20000, 60000, 100000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [2947, 12000, 20000, 32816]

end LtGlobal.Y2026

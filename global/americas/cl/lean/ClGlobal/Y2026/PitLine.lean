import ClGlobal.Pit
import ClGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Chile 2026: the PIT line. The 1.x amounts are year-less constants with no year in scope, so the copy
(`Y2026/Pit/Basic.lean`, namespace `ClTax26`, by y2026/tools/pit_copy.py) is a 2026-only module patched by
build/b2/cl_patch26.py; `copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

namespace ClGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ClTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ClTax26.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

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

/-! Guards (PATTERN.md § 7): UTM 2026 by month (the art. 43 scale's unit) and one employee by annual wages. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ClTax26.utm.head! == 69751 && ClTax26.utm.getLast! == 72802 && ClTax26.utaDec == 873624
#guard ClTax.utm.head! == 67429 && ClTax.utaDec == 834504
-- higher UTM: every band wider, so less segunda categoría tax at the same pesos; 12 m stays exempt in both years
#guard [12000000, 30000000, 60000000, 120000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 527831, 3214621, 19352248]
#guard [12000000, 30000000, 60000000, 120000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 548383, 3407706, 20210878]
#guard copyLine [] (hh 30000000) == origLine [] (hh 30000000)

end ClGlobal.Y2026

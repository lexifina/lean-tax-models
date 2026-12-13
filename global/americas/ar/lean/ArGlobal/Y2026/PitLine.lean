import ArGlobal.Pit
import ArGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Argentina 2026: the PIT line. The 1.x amounts are year-less constants with no year in scope, so the copy
(`Y2026/Pit/Basic.lean`, namespace `ArTax26`, by y2026/tools/pit_copy.py) is a 2026-only module patched by
build/b2/ar_patch26.py; `copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

namespace ArGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ArTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ArTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): art. 30 amounts 2026 and the derived art. 94 scale; one employee by annual wages. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [ArTax26.mni, ArTax26.conyuge, ArTax26.hijo, ArTax26.especial2] == [601967136, 566932306, 285906031, 2889442256]
#guard [ArTax.mni, ArTax.especial2] == [450750552, 2163602650]
-- Published first annual2026 band limit is2336953.69ARS; derived coefficient was2336953.68ARS.
#guard ArTax26.annualLimits26[1]? == some 233695369 && ArTax.adj 1200000 != 233695369
-- 40 m: taxed in 2025, below the 2026 deductions; 100 m: less tax in 2026
-- ANSES monthly maxima apply to the full 17 % employee contribution (Decreto 1448/2008).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [20000000, 40000000, 100000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 0, 11622216]
#guard [20000000, 40000000, 100000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [0, 437644, 16944624]
#guard copyLine [] (hh 40000000) == origLine [] (hh 40000000)

end ArGlobal.Y2026

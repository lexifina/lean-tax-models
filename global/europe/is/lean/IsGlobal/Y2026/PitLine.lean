import IsGlobal.Pit
import IsGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/is/lean/IsGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Iceland 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/b2/is_patch26.py from Stjórnarráðið "Skattabreytingar á árinu 2026" (23.12.2025) and lagasafn 158a)

`origLine` is the 1.x line (`IsTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace IsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (IsTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (IsTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): employees aged 40 by annual wages (4 % pension deducted), 2026 against 2025. -/
def ad (w : Nat) : Json := Json.mkObj [("age", (40 : Nat)), ("wages", w)]
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[ad w])]
def cpl (a b : Nat) : Json := Json.mkObj [("id", "c"), ("married", true), ("adults", Json.arr #[ad a, ad b])]
def rentHH (w r : Nat) : Json := Json.mkObj [("id", "r"), ("rentalIncome", r), ("adults", Json.arr #[ad w])]
def det (j : Json) (k : String) : Json := (j.getObjValD TaxKernel.K.«detail».name).getObjValD k
-- thresholds 5.977.470 / 16.781.397 and persónuafsláttur 869.898 (2025: 5.664.062 / 15.901.523, 824.288); income tax
-- + útsvar 14,97 % + útvarpsgjald 22.200. 6 000 000: taxable 5 760 000 below the 2026 T1 (2025: 95 938 kr. at 23,05 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [3000000, 6000000, 12000000, 20000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [60078, 967854, 3143670, 6264350]
#guard [3000000, 6000000, 12000000, 20000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [105688, 1019700, 3209652, 6403362]
#guard IsTax26.yp2026.sched.tax Rule.unitHalfUp 5977470 == 989271
-- the spouses' band transfer (66. gr. 1. mgr. 4. tölul.) is repealed for 2026: no shift
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (cpl 20000000 2000000)) "bandShift" == toJson (0 : Int)
#guard det (origLine [] (cpl 20000000 2000000)) "bandShift" == toJson (3298477 : Int)
-- rent: 25 % exempt in 2026 (50 % in 2025); the unused credit no longer pays capital income tax (67. gr. A 2. mgr.)
#guard (det (pitLine26 [] (rentHH 1000000 1000000)) "capitalBase", det (pitLine26 [] (rentHH 1000000 1000000)) "creditToCapitalTax") == (toJson (750000 : Int), toJson (0 : Int))
#guard (det (origLine [] (rentHH 1000000 1000000)) "capitalBase", det (origLine [] (rentHH 1000000 1000000)) "creditToCapitalTax") == (toJson (500000 : Int), toJson (110000 : Int))
#guard (jsonIncomeTax (pitLine26 [] (rentHH 1000000 1000000)), jsonIncomeTax (origLine [] (rentHH 1000000 1000000))) == (165000, 0)
-- unchanged: útvarpsgjald (2025 amount kept, C)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 6000000)) "utvarpsgjald" == det (origLine [] (hh 6000000)) "utvarpsgjald"
-- 2025 lines through the copy are the 1.x lines
#guard copyLine [] (cpl 20000000 2000000) == origLine [] (cpl 20000000 2000000)

end IsGlobal.Y2026

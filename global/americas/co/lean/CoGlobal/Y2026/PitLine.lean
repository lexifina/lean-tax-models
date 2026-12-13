import CoGlobal.Model
import CoGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/americas/co/lean/CoGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Colombia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; the line's year threaded through every
UVT conversion in `Y2026/Pit/` by build/b2/co_patch26.py: UVT 2026 = $52.374, Res. DIAN 000238 de 2025)

`origLine` is the 1.x line (`CoTax.country`); `copyLine` the copy with the year the line gives (for every year but 2026
byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace CoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CoTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CoTax26.country.computeWith args c).toJson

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

def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def det (j : Json) (k : String) : Int := (((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).getInt?).toOption.getD 0

/-! Guards (PATTERN.md section 7): an employee aged 40 by annual wages, 2026 (UVT 52.374) against 2025 (49.799).
120 000 000: renta liquida 81 900 000 = 1 563,75 UVT in 2026: (1 563,75 - 1 090) x 19 % x 52 374 = 4 714 345 (2025: 5 247 627). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 120000000)) "uvt" == 52374 && det (origLine [] (hh 120000000)) "uvt" == 49799
#guard [120000000, 400000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [4714345, 75554790]
#guard [120000000, 400000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [5247627, 77680967]
-- below the first bracket in both years: equal
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 30000000)) == 0 && jsonIncomeTax (origLine [] (hh 30000000)) == 0
-- every year but 2026 through the copy: the 1.x line
#guard (copyLine [] ((hh 120000000).setObjVal! TaxKernel.K.«year».name (toJson (2024 : Int)))).compress == (origLine [] ((hh 120000000).setObjVal! TaxKernel.K.«year».name (toJson (2024 : Int)))).compress

end CoGlobal.Y2026

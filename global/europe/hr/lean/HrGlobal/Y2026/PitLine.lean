import HrGlobal.Pit
import HrGlobal.Y2026.Pit.Household
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/hr/lean/HrGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Croatia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`; 2026 patched there
by build/b2/hr_patch26.py)

`origLine` is the 1.x line (`HrTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace HrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (HrTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (HrTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): one employee aged 40 by annual wages, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard HrTax26.yp2026.maxMonthly == 1195800 && (HrTax26.ypFor 2025).maxMonthly == 1078800
#guard HrTax26.yp2026.seBase == 129545 && HrTax26.yp2026.pausalBase == 79720 && (HrTax26.ypFor 2025).seBase == 116870
-- 150 000 (12 500 a month, above both caps): pension 20 % x (11 958 - 10 788) x 12 = 2 808 more, tax 33 % of it less
#guard [150000, 200000].map (fun w => ((pitLine26 [] (hh w)).getObjValD TaxKernel.K.«employeeSocial».name)) == [toJson (28699 : Int), toJson (28699 : Int)]
#guard [150000, 200000].map (fun w => ((origLine [] (hh w)).getObjValD TaxKernel.K.«employeeSocial».name)) == [toJson (25891 : Int), toJson (25891 : Int)]
#guard [20000, 60000, 150000, 200000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [2024, 9384, 31653, 48153]
#guard [20000, 60000, 150000, 200000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [2024, 9384, 32580, 49080]

end HrGlobal.Y2026

import CzGlobal.Pit
import CzGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/cz/lean/CzGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Czechia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py into `Y2026/Pit/`; 2026 patched there
by build/b2/cz_patch26.py)

`origLine` is the 1.x line (`CzGlobal.pitLine`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace CzGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := CzGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  let h := { CzTax26R.parseHousehold j with oecd := args.contains "--oecd", june30 := args.contains "--june30", noSkolkovne := args.contains "--no-skolkovne" }
  CzTax26R.resultJson h (CzTax26.compute h)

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
-- 23 % threshold 36 x 48 967 = 1 762 812 (2025: 36 x 46 557 = 1 676 052); social ceiling 48 x 48 967 = 2 350 416
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard CzTax26.YearP.threshold23 (CzTax26.yearP 2026) == 1762812 && CzTax26.YearP.threshold23 (CzTax26.yearP 2025) == 1676052
#guard CzTax26.YearP.socialCeiling (CzTax26.yearP 2026) == 2350416 && CzTax26.YearP.socialCeiling (CzTax26.yearP 2025) == 2234736
-- 1 700 000: between the two thresholds (15 % in 2026, 23 % on 23 948 in 2025: + 1 916); above both: 8 % x 86 760 = 6 940
#guard [500000, 1700000, 2000000, 3000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [44160, 224160, 288136, 518136]
#guard [500000, 1700000, 2000000, 3000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [44160, 226076, 295076, 525076]
-- below both thresholds nothing changes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 500000) == origLine [] (hh 500000)

end CzGlobal.Y2026
